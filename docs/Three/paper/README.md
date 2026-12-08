# Manuscript

[The maximum number of regions enclosed by three cubes](main.pdf)
gives the elementary upper bound for arbitrary placements and a direct
count of the bounded regions of the Escher compound. The verification
section identifies the corresponding Lean theorems.

## Build

Run `make` from this directory with `latexmk` and `pdflatex` installed,
or run `make TECTONIC=tectonic`. The target `make check` checks the
LaTeX log for unresolved references and overflowing lines.

The source is in [main.tex](main.tex), [sections/](sections/), and
[references.tex](references.tex).

## Companion proofs

The [elementary proof note](elementary-proof.md) gives the corner-forest
argument and discusses an extension to convex polytopes.
The [companion manuscript](three-cube.pdf) gives the homological argument
for convex polytopes with at most six facets each.
