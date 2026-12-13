# Third-party components

This repository vendors no third-party source. Everything it builds against is pulled
by Lake and pinned in `lake-manifest.json`, and each dependency keeps its own licence:

- `mathlib` and `lean4` — Apache-2.0.

Papers by other authors are **not** redistributed in the tracked tree. Local copies
under `david/` are excluded by `.gitignore` (`*.pdf`) and remain the copyright of their
authors; cite them rather than re-hosting them.

The technical notes and letters under `david/` are written by the repository author and
are covered by the repository's Apache-2.0 licence unless a file says otherwise.
