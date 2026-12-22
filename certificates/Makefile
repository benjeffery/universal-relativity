SHELL := /bin/bash
.SHELLFLAGS := -eu -o pipefail -c

LAKE ?= lake

.PHONY: verify lean-verify clean

verify: lean-verify

lean-verify:
	cd lean && $(LAKE) build
	@! grep -rnE '\b(sorry|axiom|native_decide|maxHeartbeats|maxRecDepth|grind|aesop)\b|UniversalRelativity\.' lean/src/ || { echo "Forbidden token or external import detected in lean/src/!"; exit 1; }
	cd lean && $(LAKE) test
	cd lean && $(LAKE) exe Audit --self-test
	@echo ""
	@echo "Lean 4.36.0 certificate package (UniversalRelativityCert) PASSED all 4 gates."

clean:
	rm -rf lean/.lake/build
