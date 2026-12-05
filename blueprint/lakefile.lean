import Lake
open Lake DSL

-- Local-only Verso Blueprint subproject for the EJP formalization.
-- Build with `lake exe vbp build` (see ../Makefile); no CI or hosting is configured.
require VersoBlueprint from git "https://github.com/leanprover/verso-blueprint"@"v4.36.0"
require EJP from ".."

package EJPBlueprint where
  precompileModules := false
  leanOptions := #[⟨`experimental.module, true⟩, ⟨`weak.verso.blueprint.project, "EJPBlueprint"⟩]

@[default_target]
lean_lib EJPBlueprint where
