# Build the papers (need pdflatex + bibtex, e.g. TeX Live).
#   make               the working draft, which applies to the current main (realfp.pdf)
#   make v0.2.0        the paper that describes the v0.2.0 release (realfp-v0.2.0.pdf, frozen)
#   make v0.3.0        the paper that describes the v0.3.0 release (realfp-v0.3.0.pdf, frozen)
#   make v0.3.1        the paper that describes the v0.3.1 release (realfp-v0.3.1.pdf, frozen)
#   make v0.3.2        the paper that describes the v0.3.2 release (realfp-v0.3.2.pdf, frozen)
#   latexmk -pdf realfp.tex   also works
all: realfp.pdf

realfp.pdf: realfp.tex refs.bib
	pdflatex -interaction=nonstopmode realfp.tex
	bibtex realfp
	pdflatex -interaction=nonstopmode realfp.tex
	pdflatex -interaction=nonstopmode realfp.tex

v0.2.0: realfp-v0.2.0.pdf

v0.3.0: realfp-v0.3.0.pdf

v0.3.1: realfp-v0.3.1.pdf

v0.3.2: realfp-v0.3.2.pdf

realfp-v0.3.0.pdf: realfp-v0.3.0.tex refs.bib
	pdflatex -interaction=nonstopmode realfp-v0.3.0.tex
	bibtex realfp-v0.3.0
	pdflatex -interaction=nonstopmode realfp-v0.3.0.tex
	pdflatex -interaction=nonstopmode realfp-v0.3.0.tex

realfp-v0.3.1.pdf: realfp-v0.3.1.tex refs.bib
	pdflatex -interaction=nonstopmode realfp-v0.3.1.tex
	bibtex realfp-v0.3.1
	pdflatex -interaction=nonstopmode realfp-v0.3.1.tex
	pdflatex -interaction=nonstopmode realfp-v0.3.1.tex

realfp-v0.3.2.pdf: realfp-v0.3.2.tex refs.bib
	pdflatex -interaction=nonstopmode realfp-v0.3.2.tex
	bibtex realfp-v0.3.2
	pdflatex -interaction=nonstopmode realfp-v0.3.2.tex
	pdflatex -interaction=nonstopmode realfp-v0.3.2.tex

realfp-v0.2.0.pdf: realfp-v0.2.0.tex refs.bib
	pdflatex -interaction=nonstopmode realfp-v0.2.0.tex
	bibtex realfp-v0.2.0
	pdflatex -interaction=nonstopmode realfp-v0.2.0.tex
	pdflatex -interaction=nonstopmode realfp-v0.2.0.tex

# Check every Lean snippet used in the paper (from a built checkout).
snippets:
	cd ../RealFPMathlib && lake lean ../paper/snippets/PaperSnippets.lean

clean:
	rm -f *.aux *.bbl *.blg *.log *.out *.toc *.fls *.fdb_latexmk

.PHONY: all v0.2.0 v0.3.0 v0.3.1 v0.3.2 snippets clean
