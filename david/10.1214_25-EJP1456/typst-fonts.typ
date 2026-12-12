// Typst font header for pandoc --pdf-engine=typst.
// Uses Typst rather than xelatex (cannot instantiate Source Serif 4's variable
// SemiBold axis) or lualatex (missing lualatex-math.sty on TeX Live 2019).
// Expects Source Serif 4 (variable font with SemiBold weight) and Roboto Mono.
#set text(font: "Source Serif 4", size: 10.5pt)
#show strong: set text(weight: "semibold")
#show heading: set text(weight: "semibold")
#show raw: set text(font: "Roboto Mono", size: 9.5pt)
