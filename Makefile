# Local developer shortcuts for the multi-paper EJP formalization.
# Paper directories are discovered from EJP/P25_EJP<id>/.
# Prerequisites: elan/lake on PATH, network access for the first dependency fetch.

PAPERS       := $(patsubst EJP/P25_EJP%,%,$(patsubst %/,%,$(wildcard EJP/P25_EJP*/)))
SMOKE_PAPERS := 1465

module_names  = $(subst /,.,$(patsubst %.lean,%,$(1)))
paper_modules = $(call module_names,$(shell find EJP/P25_EJP$(1) -name '*.lean' | sort))
lib_modules   = $(call module_names,$(shell find EJP/Lib -name '*.lean' | sort))

.DEFAULT_GOAL := all
.PHONY: all help build build-lib smoke clean check FORCE

# Pattern-generated targets (build-<id>, smoke-<id>, check-<id>) must not be
# listed in .PHONY: an explicit .PHONY entry would suppress the pattern rule.

# Default: build the whole library and run every smoke test.
all: check

help:
	@echo "Targets:"
	@echo "  build        lake build EJP (whole library)"
	@echo "  build-lib    build only EJP.Lib"
	@echo "  build-<id>   build one paper's modules (paper ids: $(PAPERS))"
	@echo "  smoke        run every paper's smoke executable"
	@echo "  smoke-<id>   run one paper's smoke executable (smoke ids: $(SMOKE_PAPERS))"
	@echo "  check        build + smoke everything"
	@echo "  check-<id>   build one paper, then smoke it if available"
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

# Run every paper smoke executable.
smoke: $(addprefix smoke-,$(SMOKE_PAPERS))

# One paper's smoke executable.
smoke-%: FORCE
	@case " $(SMOKE_PAPERS) " in \
	  *" $* "*) lake exe smoke_P25_EJP$* ;; \
	  *) echo "no smoke executable for paper $* (have: $(SMOKE_PAPERS))" >&2; exit 2 ;; \
	esac

check: build
	@$(MAKE) --no-print-directory smoke

# Build one paper, then smoke it if a smoke executable exists.
check-%: build-%
	@case " $(SMOKE_PAPERS) " in \
	  *" $* "*) $(MAKE) --no-print-directory smoke-$* ;; \
	  *) echo "paper $*: no smoke executable; build only" ;; \
	esac

# Remove Lean build artifacts.
clean:
	lake clean

# Pattern-rule targets are not real files; never treat them as intermediates.
.SECONDARY:

FORCE:
