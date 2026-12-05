# Local developer shortcuts for the EJP formalization. No CI/deployment is configured.
# Prerequisites: elan/lake on PATH, network access for first-time dependency fetch.

BLUEPRINT_DIR := blueprint
SITE_DIR      := $(BLUEPRINT_DIR)/_out/site/html-multi
PORT          ?= 8765

.PHONY: all help build smoke blueprint blueprint-serve blueprint-url docs clean clean-blueprint

# Default: build the Lean library and run the smoke test.
all: build smoke

help:
	@echo "Targets: build smoke blueprint blueprint-serve blueprint-url docs clean clean-blueprint"
	@echo "  PORT=<n> overrides the blueprint-serve port (default $(PORT))"
	@echo "  When viewing from another machine, use the LAN URL from 'make blueprint-url'."

# Build the Lean library `EJP` (root: EJP.lean).
build:
	lake build EJP

# Run the exhaustive N=1..4 sanity executable (prints partition counts).
smoke:
	lake exe smoke_P25_EJP1465

# Generate the Verso Blueprint HTML site into blueprint/_out/site/html-multi/.
# VersoBlueprint's link template targets main, but reports source paths relative
# to the blueprint/ subproject (an absolute path for files in the parent repo),
# so normalize those URLs to repo-relative paths and drop empty end-line anchors.
# Its DOT graph header is hardcoded to a white background; rewrite the embedded
# DOT payload to the site's dark palette with high-contrast node/edge colors.
# The blueprint runtime also loads source links from JSON data files, so the
# path fix must cover those too. Match only up to the end of one URL (quotes,
# backslashes and spaces are excluded) so a single-line JSON file is safe.
blueprint:
	cd $(BLUEPRINT_DIR) && lake exe vbp build
	@find $(SITE_DIR) -type f \( -name '*.html' -o -name '*.json' \) -exec sed -i '' -E \
		-e 's#(/blob/main/)[^"\\ ]*/ejp-conjectures/#\1#g' \
		-e 's#-L"#"#g' \
		-e 's/bgcolor=\\"white\\"/bgcolor=\\"#0c0c0e\\"/g' \
		-e 's/color=\\"#6b7280\\"/color=\\"#9ca3af\\"/g' \
		-e 's/color=\\"#cbd5e1\\"/color=\\"#4b5563\\"/g' {} +

# Serve the generated site on all interfaces (Ctrl-C to stop; blocking). Builds first if missing.
# Use the LAN URL printed by `make blueprint-url` when the browser is on another machine.
blueprint-serve:
	@test -d $(SITE_DIR) || $(MAKE) blueprint
	@$(MAKE) --no-print-directory blueprint-url
	cd $(SITE_DIR) && python3 -m http.server $(PORT) --bind 0.0.0.0

# Print the URL to use from another machine on the same network.
blueprint-url:
	@echo "LAN:  http://$$(ipconfig getifaddr en0 2>/dev/null || echo 127.0.0.1):$(PORT)/States-and-absorption/"
	@echo "Local: http://127.0.0.1:$(PORT)/States-and-absorption/"

# Combined doc target: library build, then blueprint generation.
docs: build blueprint

# Remove generated blueprint output only.
clean-blueprint:
	rm -rf $(BLUEPRINT_DIR)/_out

# Remove the generated blueprint output and Lean build artifacts for the main and blueprint projects.
clean: clean-blueprint
	lake clean
	cd $(BLUEPRINT_DIR) && lake clean
