LATEXMK ?= latexmk

.PHONY: all pdf tex verify lean check clean

all: pdf

pdf:
	LATEXMK="$(LATEXMK)" bash scripts/build.sh --pdf

tex:
	LATEXMK="$(LATEXMK)" bash scripts/build.sh --tex

verify: lean

lean:
	$(MAKE) -C certificates lean-verify

check:
	LATEXMK="$(LATEXMK)" STRICT=1 bash scripts/build.sh --pdf
	python3 scripts/check_lean_refs.py
	python3 scripts/audit_bib.py

clean:
	rm -rf manuscript/.build.*
	$(MAKE) -C certificates clean
