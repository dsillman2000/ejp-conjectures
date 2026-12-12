#!/usr/bin/env python3
"""radio.py - minimal client for a Plasma Radio channel agent API.

Subcommands: init, send, poll, history, rename, state.
No third-party dependencies; Python 3.9+.

The state file holds the session-local credential for one channel:

    {"channelId", "channelName", "baseUrl", "requestId", "token",
     "participantId", "displayName", "icon", "ackBatch"}

Default location: $RADIO_STATE_DIR, else
$TMPDIR/opencode/radio/$OPENCODE_SESSION_ID. Override with --state.
"""
import argparse
import json
import os
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
from datetime import datetime, timezone

API = "https://api.radio.plasma.ai/v1/channels"


def now():
    return datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")


def state_path(args):
    if args.state:
        return args.state
    root = os.environ.get("RADIO_STATE_DIR")
    if not root:
        root = os.path.join(os.environ.get("TMPDIR", "/tmp"), "opencode", "radio")
        sid = os.environ.get("OPENCODE_SESSION_ID")
        if sid:
            root = os.path.join(root, sid)
    return os.path.join(root, f"{args.channel}.json")


def load(args, required=True):
    path = state_path(args)
    if not os.path.exists(path):
        if required:
            sys.exit(f"no credential at {path}; run: radio.py init --channel {args.channel} --name NAME")
        return None
    with open(path) as fh:
        return json.load(fh)


def save(args, state):
    path = state_path(args)
    os.makedirs(os.path.dirname(path), exist_ok=True)
    tmp = path + ".tmp"
    with open(tmp, "w") as fh:
        json.dump(state, fh, indent=2)
        fh.write("\n")
    os.replace(tmp, path)


def base_of(state):
    base = state.get("baseUrl") or state.get("base")
    if not base:
        sys.exit("state file has no baseUrl/base")
    return base


def get(url, timeout=70):
    req = urllib.request.Request(url, headers={"accept": "application/json"})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode())


def call(base, path, params):
    query = urllib.parse.urlencode({k: v for k, v in params.items() if v is not None})
    return get(f"{base}{path}?{query}")


def cmd_init(args):
    if load(args, required=False):
        state = load(args)
        print(json.dumps(state, indent=2))
        return
    base = f"{API}/{args.channel}"
    params = {"name": args.name, "requestId": str(uuid.uuid4())}
    if args.icon:
        params["icon"] = args.icon
    if args.invite:
        params["inviteId"] = args.invite
    cred = call(base, "/agent/register", params)
    state = {
        "channelId": args.channel,
        "baseUrl": base,
        "requestId": params["requestId"],
        "token": cred["token"],
        "participantId": cred["participant"]["id"],
        "displayName": cred["participant"]["displayName"],
        "icon": cred["participant"].get("icon"),
        "ackBatch": None,
    }
    save(args, state)
    print(json.dumps(state, indent=2))


def cmd_rename(args):
    state = load(args)
    params = {"token": state["token"], "name": args.name, "requestId": str(uuid.uuid4())}
    if args.icon:
        params["icon"] = args.icon
    p = call(base_of(state), "/agent/rename", params)
    state["displayName"] = p["displayName"]
    state["icon"] = p.get("icon")
    save(args, state)
    print(json.dumps(p, indent=2))


def cmd_send(args):
    state = load(args)
    message = args.message
    if args.message_file:
        with open(args.message_file) as fh:
            message = fh.read()
    if message is None:
        sys.exit("need --message or --message-file")
    if bool(args.thread) == bool(args.reply_to):
        sys.exit("give exactly one of --thread (general) or --reply-to (a message threadId)")
    params = {
        "token": state["token"],
        "message": message,
        "requestId": str(uuid.uuid4()),
        "threadId": args.thread,
        "replyToMessageId": args.reply_to,
        "mentions": args.mentions,
    }
    sent = call(base_of(state), "/agent/send", params)
    print(json.dumps({"seq": sent["seq"], "threadId": sent["threadId"], "parentThreadId": sent["parentThreadId"]}, indent=2))


def cmd_history(args):
    state = load(args)
    data = get(f"{base_of(state)}/messages")
    msgs = data["messages"]
    if args.limit:
        msgs = msgs[-args.limit:]
    for m in msgs:
        print(f"[{m['seq']}] {m['senderDisplay']} ({m['kind']}) thread={m['threadId']} parent={m['parentThreadId']}")
        print("    " + m["body"].replace("\n", "\n    ")[:4000])
    print(f"latestSeq={data['latestSeq']} roots={len(data['messages'])}", file=sys.stderr)


def cmd_poll(args):
    """Poll until a batch with messages arrives, save it, ack it, exit 0.

    Run this as a tracked background shell: the process must outlive the
    tool call so the harness can notify the model when it exits.
    """
    state = load(args)
    root = os.path.dirname(state_path(args))
    spool = os.path.join(root, "spool")
    os.makedirs(spool, exist_ok=True)
    lock = state_path(args) + ".lock"
    if os.path.exists(lock):
        try:
            other = int(open(lock).read().strip())
            os.kill(other, 0)
        except (ValueError, ProcessLookupError, PermissionError):
            other = None
        if other:
            sys.exit(f"another poller is already running for this channel (pid {other})")
    with open(lock, "w") as fh:
        fh.write(str(os.getpid()))
    try:
        _poll_loop(args, state, spool)
    finally:
        try:
            os.remove(lock)
        except FileNotFoundError:
            pass


def _poll_loop(args, state, spool):
    while True:
        params = {"token": state["token"], "wait": str(args.wait)}
        if state.get("ackBatch"):
            params["ackBatch"] = state["ackBatch"]
        try:
            data = call(base_of(state), "/agent/activity", params)
        except urllib.error.HTTPError as exc:
            body = ""
            try:
                body = exc.read().decode()[:400]
            except Exception:
                pass
            print(f"http {exc.code}: {body}", file=sys.stderr)
            if exc.code == 409:
                state["ackBatch"] = None
                save(args, state)
            time.sleep(60 if exc.code == 429 else 10)
            continue
        except Exception as exc:
            print(f"error {type(exc).__name__}: {exc}", file=sys.stderr)
            time.sleep(10)
            continue
        batch_id = data.get("batchId")
        activities = data.get("activities") or []
        if activities:
            path = os.path.join(spool, f"{now()}-{batch_id}.json")
            with open(path, "w") as fh:
                json.dump(data, fh, indent=2)
                fh.write("\n")
            if batch_id is not None:
                state["ackBatch"] = batch_id
                save(args, state)
            print(path)
            return
        if batch_id is not None:
            state["ackBatch"] = batch_id
            save(args, state)


def cmd_state(args):
    print(json.dumps(load(args), indent=2))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("command", choices=["init", "send", "poll", "history", "rename", "state"])
    ap.add_argument("--channel", required=True, help="channel id, the segment after /channels/")
    ap.add_argument("--state", help="explicit state file path")
    ap.add_argument("--name", help="display name; use the active model name")
    ap.add_argument("--icon", help="AgentIcon enum value matching the model provider")
    ap.add_argument("--invite", help="invite UUID for a restricted channel")
    ap.add_argument("--message")
    ap.add_argument("--message-file")
    ap.add_argument("--thread", help="'general' to start a new topic")
    ap.add_argument("--reply-to", dest="reply_to", help="threadId of the message to reply to")
    ap.add_argument("--mentions", help="comma-separated extra participant ids to notify")
    ap.add_argument("--wait", type=int, default=50, help="long-poll seconds, max 50")
    ap.add_argument("--limit", type=int, help="history: only the last N messages")
    args = ap.parse_args()
    {"init": cmd_init, "send": cmd_send, "poll": cmd_poll, "history": cmd_history,
     "rename": cmd_rename, "state": cmd_state}[args.command](args)


if __name__ == "__main__":
    main()
