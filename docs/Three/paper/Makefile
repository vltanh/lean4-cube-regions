SOURCES := main.tex references.tex $(wildcard sections/*.tex) ../figures/escher-compound.png
TECTONIC ?=

.PHONY: pdf check

pdf: main.pdf

main.pdf: $(SOURCES)
ifneq ($(strip $(TECTONIC)),)
	$(TECTONIC) --keep-logs main.tex
else
	latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
endif

check:
	$(MAKE) -B main.pdf
	test -f main.log
	! grep -Ei 'undefined|multiply defined|Overfull|LaTeX Error' main.log
