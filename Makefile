# Local developer shortcuts for the multi-paper EJP formalization.
# Prerequisites: elan/lake on PATH, network access for the first dependency fetch.

.DEFAULT_GOAL := all
.PHONY: all help build smoke clean

# Default: build the Lean library and run the smoke test.
all: build smoke

help:
	@echo "Targets: build smoke clean"
	@echo "  build   lake build EJP (warning- and sorry-free)"
	@echo "  smoke   lake exe smoke_P25_EJP1465"

# Build the Lean library `EJP` (root: EJP.lean).
build:
	lake build EJP

# Run the exhaustive N=1..4 sanity executable (prints partition counts).
smoke:
	lake exe smoke_P25_EJP1465

# Remove Lean build artifacts.
clean:
	lake clean
