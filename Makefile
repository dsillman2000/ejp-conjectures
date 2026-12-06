# Local developer shortcuts for the EJP formalization. No CI/deployment is configured.
# Prerequisites: elan/lake on PATH, network access for first-time dependency fetch.

PAPERS        := $(patsubst blueprints/%/lakefile.lean,%,$(wildcard blueprints/*/lakefile.lean))
PAPER_ARGS    := $(filter $(PAPERS),$(MAKECMDGOALS))
PAPER         ?=
PORT          ?= 8765

.DEFAULT_GOAL := all
.PHONY: all help build smoke blueprint blueprint-serve blueprint-url docs clean clean-blueprint $(PAPERS)

# Default: build the Lean library and run the smoke test.
all: build smoke

help:
	@echo "Targets: build smoke blueprint blueprint-serve blueprint-url docs clean clean-blueprint"
	@echo "  make blueprint \"<Paper>\"        build one paper's blueprint (default: the only paper)"
	@echo "  make blueprint-serve \"<Paper>\"  serve it on all interfaces (Ctrl-C to stop)"
	@echo "  make blueprint-url \"<Paper>\"    print the LAN URL"
	@echo "  Available papers: $(PAPERS)"
	@echo "  PORT=<n> overrides the blueprint port (default $(PORT))"

# Build the Lean library `EJP` (root: EJP.lean).
build:
	lake build EJP

# Run the exhaustive N=1..4 sanity executable (prints partition counts).
smoke:
	lake exe smoke_P25_EJP1465

# Build one paper's Verso Blueprint site into blueprints/<Paper>/_out/site/html-multi/.
# Pass the paper name as an argument, e.g. make blueprint "offended-voter-model".
# scripts/blueprint.sh also normalizes source links and the dark DOT palette.
blueprint:
	@bash scripts/blueprint.sh build $(PAPER_ARGS)

# Serve the generated site on all interfaces; build first if missing.
blueprint-serve:
	@bash scripts/blueprint.sh serve $(PAPER_ARGS)

# Print the URL to use from another machine on the same network.
blueprint-url:
	@bash scripts/blueprint.sh url $(PAPER_ARGS)

# The paper name may also appear as a command-line goal; make it a no-op target.
$(PAPERS):
	@:

# Combined doc target: library build, then the blueprint of the default paper.
docs: build blueprint

# Remove generated blueprint output only.
clean-blueprint:
	rm -rf $(addprefix blueprints/,$(addsuffix /_out,$(PAPERS)))

# Remove generated blueprint output and Lean build artifacts for all projects.
clean: clean-blueprint
	lake clean
	@for p in $(PAPERS); do (cd blueprints/$$p && lake clean); done
