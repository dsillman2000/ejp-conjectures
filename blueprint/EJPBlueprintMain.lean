import VersoManual
import VersoBlueprint.PreviewManifest
import EJPBlueprint.Blueprint

open Verso Doc
open Verso.Genre Manual
open Verso.Output.Html

/-- Local-only site configuration. Body text uses Source Serif 4 (with serif
fallbacks); mathematical notation is handled by Verso's KaTeX rendering. -/
def ejpBlueprintConfig : RenderConfig :=
  { extraHead := #[Lean.Html.raw
      "<style>
:root {
  color-scheme: dark;
  --verso-text-font-family: 'Source Serif 4', Georgia, 'Times New Roman', serif;
  --verso-structure-font-family: 'Source Serif 4', Georgia, 'Times New Roman', serif;

  /* Core dark palette (OpenCode-inspired) */
  --verso-background-color: #0c0c0e;
  --verso-surface-color: #161618;
  --verso-border-color: #38383a;
  --verso-muted-color: #a1a1a6;
  --verso-text-color: #ffffff;
  --verso-code-color: #e5e5ea;
  --verso-structure-color: #ffffff;
  --verso-link-color: #409cff;
  --verso-selected-color: rgba(64, 156, 255, 0.22);

  /* Table of Contents & burger */
  --verso-toc-background-color: #161618;
  --verso-toc-text-color: #c7c7cc;
  --verso-toc-border-color: #2c2c2e;
  --verso-toc-resize-handle-color: #68686f;
  --verso-burger-toc-visible-color: #ffffff;
  --verso-burger-toc-visible-shadow-color: #0c0c0e;
  --verso-burger-toc-hidden-color: #ffffff;
  --verso-burger-toc-hidden-shadow-color: #0c0c0e;

  /* Tooltips & Lean messages */
  --verso-tooltip-color: #ffffff;
  --verso-tooltip-bg-color: #1c1c1f;
  --verso-tooltip-border-color: #38383a;
  --verso-tooltip-separator-color: #2c2c2e;
  --verso-code-info-hover-bg-color: rgba(64, 156, 255, 0.25);
  --verso-info-indicator-color: #409cff;
  --verso-tooltip-info-border-color: #409cff;
  --verso-code-warning-hover-bg-color: rgba(255, 159, 10, 0.25);
  --verso-warning-indicator-color: #ff9f0a;
  --verso-tooltip-warning-border-color: #ff9f0a;
  --verso-code-error-hover-bg-color: rgba(255, 69, 58, 0.25);
  --verso-error-indicator-color: #ff453a;
  --verso-message-error-color: #ff6961;
  --verso-tooltip-error-border-color: #ff453a;

  /* Proof states & code hover */
  --verso-tactic-state-color: #ffffff;
  --verso-tactic-state-bg-color: #1c1c1f;
  --verso-tactic-state-border-color: #38383a;
  --verso-tactic-toggle-color: #68686f;
  --verso-tactic-toggle-checked-color: #a1a1a6;
  --verso-code-hover-bg-color: rgba(255, 255, 255, 0.1);
  --verso-code-keyword-color: #70b8ff;
  --verso-code-const-color: #e5e5ea;
  --verso-code-var-color: #c7c7cc;

  /* VersoBlueprint palette */
  --bp-color-surface: #161618;
  --bp-color-surface-muted: #1c1c1f;
  --bp-color-surface-subtle: #141416;
  --bp-color-surface-modern: #19191d;
  --bp-color-surface-warn: rgba(255, 159, 10, 0.12);
  --bp-color-surface-warn-soft: rgba(255, 159, 10, 0.18);
  --bp-color-surface-note: rgba(255, 159, 10, 0.1);
  --bp-color-border: #38383a;
  --bp-color-border-soft: #2c2c2e;
  --bp-color-border-muted: #38383a;
  --bp-color-border-panel: #38383a;
  --bp-color-border-strong: #68686f;
  --bp-color-text-strong: #ffffff;
  --bp-color-text: #f5f5f7;
  --bp-color-text-muted: #c7c7cc;
  --bp-color-text-subtle: #a1a1a6;
  --bp-color-text-faint: #68686f;
  --bp-color-link: #409cff;
  --bp-color-accent-success: #30d158;
  --bp-color-accent-warning: #ff9f0a;
  --bp-color-accent-danger: #ff453a;
  --bp-color-accent-info: #bf5af2;
  --bp-color-status-success-text: #30d158;
  --bp-color-status-warning-text: #ff9f0a;
  --bp-color-status-warning-strong: #ffb340;
  --bp-color-status-warning-border: rgba(255, 159, 10, 0.4);
  --bp-color-status-warning-border-soft: rgba(255, 159, 10, 0.25);
  --bp-color-status-error-text: #ff453a;
  --bp-color-status-error-strong: #ff6961;
  --bp-color-status-error-border-soft: rgba(255, 69, 58, 0.3);
  --bp-color-status-note-border: rgba(255, 159, 10, 0.35);
  --bp-color-status-note-text: #ffb340;
  --bp-color-focus-border: #409cff;
  --bp-color-focus-surface: rgba(0, 122, 255, 0.16);
  --bp-color-focus-ring: rgba(0, 122, 255, 0.28);
  --bp-color-selection: rgba(0, 122, 255, 0.22);
  --bp-color-selection-ring: rgba(0, 122, 255, 0.3);
  --bp-color-selection-surface-strong: rgba(0, 122, 255, 0.32);
  --bp-color-selection-surface-soft: rgba(0, 122, 255, 0.18);
  --bp-color-selection-surface-faint: rgba(0, 122, 255, 0.12);
  --bp-color-target-ring: rgba(0, 122, 255, 0.32);
  --bp-color-target-surface: rgba(0, 122, 255, 0.18);
  --bp-color-target-ring-strong: rgba(0, 122, 255, 0.4);
  --bp-color-modern-border: #38383a;
  --bp-color-modern-surface-alt: #1c1c1f;
  --bp-color-modern-caption: rgba(0, 122, 255, 0.2);
  --bp-color-bold-link: #ffb340;
  --bp-color-biblio-border: rgba(191, 90, 242, 0.35);
  --bp-color-biblio-surface: #1c1c1f;
  --bp-color-biblio-border-soft: rgba(191, 90, 242, 0.22);
  --bp-color-biblio-surface-soft: #161618;
  --bp-color-biblio-link: #da8fff;
  --bp-shadow-sm: 0 4px 14px rgba(0, 0, 0, 0.45);
  --bp-shadow-md: 0 10px 24px rgba(0, 0, 0, 0.55);
  --bp-shadow-lg: 0 12px 28px rgba(0, 0, 0, 0.65);
  --bp-shadow-modern: 0 6px 18px rgba(0, 0, 0, 0.4);
}

/* Preserve Source Serif 4 structural font rules */
body > div.with-toc > main > div.content-wrapper > section h1,
body > header > div.header-title-wrapper > a.header-title > h1,
body > div.with-toc > nav#toc > div.first,
body > div.with-toc > main > div.content-wrapper > nav.prev-next-buttons {
  font-family: 'Source Serif 4', Georgia, 'Times New Roman', serif;
}

/* Base page & links */
html, body {
  background-color: #0c0c0e;
  color: #ffffff;
}
a {
  color: #409cff;
}
a:hover {
  color: #66b2ff;
}

/* Header & ToC overrides */
header {
  background: #161618;
  border-bottom: 1px solid #2c2c2e;
  box-shadow: 0 1px 8px rgba(0, 0, 0, 0.5);
}
.header-title {
  color: #ffffff;
}
#toc a {
  color: #c7c7cc;
}
#toc a:hover {
  color: #ffffff;
}
#toc .split-toc label.toggle-split-toc::before {
  background-color: #a1a1a6;
}
@media screen and (max-width: 700px) {
  body:has(#toggle-toc:checked) .toc-backdrop {
    background-color: rgba(0, 0, 0, 0.65);
  }
}
main .section-toc a,
main .section-toc a:visited {
  color: #c7c7cc;
}
.prev-next-buttons > * {
  color: #c7c7cc;
}
.prev-next-buttons > *:hover {
  color: #ffffff;
}

/* Namedocs & Lean code / KaTeX math */
.namedocs {
  border-color: #38383a;
  background-color: #161618;
}
.namedocs .text {
  border-top-color: #2c2c2e;
}
.namedocs .label {
  background: #1c1c1f;
  border-color: #38383a;
  color: #c7c7cc;
}
code.bp_math,
.katex {
  color: #ffffff;
}
code.bp_math {
  background: transparent;
}
main code:not(.hl):not(.bp_math):not(.verso-message),
main pre:not(.hl) {
  background-color: #1c1c1f;
  color: #e5e5ea;
}
main pre:not(.hl) code {
  background-color: transparent;
}

/* Blueprint wrappers, relation panels, and external decls */
.bp_kind_theorem_content,
div.theorem_thmcontent,
.bp_kind_proposition_content,
div.proposition_thmcontent,
.bp_kind_lemma_content,
div.lemma_thmcontent,
.bp_kind_corollary_content,
div.corollary_thmcontent {
  border-left-color: #68686f;
}
.bp_external_decl_meta,
.bp_external_decl_head_meta,
.bp_external_decl_rendered .inheritance {
  color: #a1a1a6;
}
.bp_external_decl_error {
  color: #da8fff;
}
.bp_relation_badge_origin_automatic {
  --bp-relation-badge-bg: rgba(191, 90, 242, 0.16);
  --bp-relation-badge-border: rgba(191, 90, 242, 0.35);
  --bp-relation-badge-text: #da8fff;
  --bp-relation-badge-prefix: #bf5af2;
}

/* Dependency graph & controls */
.bp_graph_canvas {
  background-color: #0c0c0e;
}
.bp_graph_canvas svg g.cluster > text,
.bp_graph_canvas svg .cluster text {
  fill: #e5e5ea !important;
}
.bp_group_hover_preview,
.bp_graph_legend_popover,
.bp_graph_options_popover {
  background: rgba(22, 22, 24, 0.96);
  border-color: #38383a;
  color: #ffffff;
}
html[data-bp-style=\"blueprint\"] .bp_graph_legend_item {
  color: #f5f5f7;
}
html[data-bp-style=\"bold\"] .bp_graph_legend_group {
  background: rgba(28, 28, 31, 0.92);
}
.bp_graph_controls_select,
.bp_graph_controls_button,
.bp_graph_pack_input,
#bp-style-switcher select {
  background-color: #1c1c1f;
  color: #ffffff;
  border-color: #38383a;
}

/* Tables in main content (excluding TOC and Lean proof hypotheses) */
main section table:not(.hypotheses) {
  border-collapse: collapse;
  color: #c7c7cc;
}
main section table:not(.hypotheses) th,
main section table:not(.hypotheses) td {
  border: 1px solid #2c2c2e;
  padding: 0.4rem 0.65rem;
}
main section table:not(.hypotheses) th {
  background-color: #1c1c1f;
  color: #ffffff;
}
main section table:not(.hypotheses) tr:nth-child(even) td {
  background-color: rgba(255, 255, 255, 0.02);
}

/* Search & highlight UI */
#search-wrapper .combobox .cb_edit,
.search-page-input {
  background-color: #1c1c1f;
  color: #ffffff;
  border-color: #38383a;
}
#search-wrapper .cb_edit:empty:before {
  color: #68686f;
}
#search-wrapper ul[role=\"listbox\"],
#highlight-controls {
  background-color: #161618;
  color: #ffffff;
  border-color: #38383a;
}
#highlight-prev,
#highlight-next,
#highlight-close,
#highlight-current-count {
  background-color: #1c1c1f;
  color: #ffffff;
  border-color: #38383a;
}
.tippy-box {
  background-color: #1c1c1f;
  color: #ffffff;
  border-color: #38383a;
}
</style>"] }

def main (args : List String) : IO UInt32 :=
  Informal.PreviewManifest.blueprintMainWithPreviewData
    (%doc EJPBlueprint.Blueprint)
    args
    (extensionImpls := by exact extension_impls%)
    (config := ejpBlueprintConfig)
