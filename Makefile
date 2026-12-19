# Local developer shortcuts for the multi-paper EJP formalization.
# Paper directories are discovered from EJP/P25_EJP<id>/.
# Prerequisites: elan/lake on PATH, network access for the first dependency fetch.

PAPERS       := $(patsubst EJP/P25_EJP%,%,$(patsubst %/,%,$(wildcard EJP/P25_EJP*/)))

module_names  = $(subst /,.,$(patsubst %.lean,%,$(1)))
paper_modules = $(call module_names,$(shell find EJP/P25_EJP$(1) -name '*.lean' | sort))
lib_modules   = $(call module_names,$(shell find EJP/Lib -name '*.lean' | sort))

.DEFAULT_GOAL := all
.PHONY: all help build build-lib clean check FORCE

# Pattern-generated build-<id> targets must not be listed in .PHONY; an explicit
# .PHONY entry would suppress the pattern rule.

# Default: build the whole library.
all: build

help:
	@echo "Targets:"
	@echo "  build        lake build EJP (whole library)"
	@echo "  build-lib    build only EJP.Lib"
	@echo "  build-<id>   build one paper's modules (paper ids: $(PAPERS))"
	@echo "  check        alias for build"
	@echo "  clean        lake clean"

# Whole library, exactly the `EJP` root target.
build:
	lake build EJP

# Reusable library alone (no paper modules).
build-lib:
	lake build $(lib_modules)

# One paper's modules, including modules not (yet) imported by EJP.lean.
build-%: FORCE
	lake build $(call paper_modules,$*)

check: build

# Remove Lean build artifacts.
clean:
	lake clean

.SECONDARY:

FORCE:
