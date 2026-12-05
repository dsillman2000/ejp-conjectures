# EJP

Partial Lean 4 formalization of the finite, combinatorial layer of Eichhorn–Hermann–Seiler, "The offended voter model", Electron. J. Probab. 31 (2026), paper 4 ([arXiv:2502.18619](https://arxiv.org/abs/2502.18619)). It covers states, discordant edges, absorption, `Z_n`/`Z^{min}_n`, and the events `A_N`, `B_N`, `C_N` with their partition/disjointness lemmas. The stochastic dynamics and the paper's conjectures are **not** formalized or proved.

## Local development

Prerequisites: [`elan`](https://github.com/leanprover/elan) (provides `lake`; the toolchain is pinned in `lean-toolchain`), `make`, `python3` (only for serving the blueprint), and network access the first time to fetch Mathlib and the Verso Blueprint dependencies. Everything is local; no CI or hosting is set up.

```bash
make build            # lake build EJP
make smoke            # lake exe smoke_P25_EJP1465 (expects (2,0,0,2,true) ... (216,88,52,76,true))
make blueprint        # generate the Verso Blueprint site (blueprint/_out/site/html-multi/)
make blueprint-serve  # serve on all interfaces; prints the LAN URL (PORT=9000 to change; Ctrl-C to stop)
make blueprint-url    # print the LAN URL to open from another machine on the same network
make docs             # build + blueprint
make clean            # remove generated artifacts
```

If the browser is on a different machine (e.g. a Windows client), do **not** use `localhost` — that points at the browser's machine. Use the LAN URL printed by `make blueprint-url` (for example `http://10.0.0.38:8765/States-and-absorption/`) and ensure the two machines are on the same network.

The blueprint lives in the separate `blueprint/` Lake project (Verso Blueprint, pinned to the `v4.36.0` branch), which depends on this package by path. Equivalent direct commands: `cd blueprint && lake exe vbp build` (add `--serve` to preview).
