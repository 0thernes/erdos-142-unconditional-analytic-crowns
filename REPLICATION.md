# Clean-Room Replication Guide (`REPLICATION.md`)

**Repository:** `https://github.com/0thernes/erdos-142-unconditional-analytic-crowns`  
**Pinned Toolchain:** `leanprover/lean4:v4.36.0` (zero external Lean packages / zero Mathlib)  
**Python Requirement:** Python 3.10+ (standard library only; zero `pip` installs required)

## 1. Full Machine-Checked Lean 4 Replay

```bash
git clone https://github.com/0thernes/erdos-142-unconditional-analytic-crowns.git
cd erdos-142-unconditional-analytic-crowns

# Build all 13 UncondCrowns modules + Challenge + Solution + VerifyAxioms
# (0 warnings, autoImplicit = false, zero Mathlib, zero sorry, zero native_decide)
lake build UncondCrowns Challenge Solution VerifyAxioms
```

## 2. Independent Axiom & Fresh-Kernel Verification

```bash
# Audit all 50 declarations via #print axioms and compare verbatim against committed receipt
lake env lean VerifyAxioms.lean > /tmp/axioms_out.txt
diff -u audit_artifacts/verify_axioms_output.txt /tmp/axioms_out.txt

# Replay all environments from scratch using Lean's independent kernel checker
lake env leanchecker --fresh Solution
lake env leanchecker UncondCrowns
```

## 3. Independent Zero-Float Exact Python Oracle & Live Tamper Test

```bash
python3 scripts/verify_uncond_crowns.py --tamper-test
```

## 4. Checksum & Timestamp Verification

```bash
sha256sum -c CHECKSUMS.sha256
# Optional RFC 3161 DigiCert timestamp check (requires openssl):
# openssl ts -reply -in CHECKSUMS.sha256.tsr -text
```

## 5. Clean-Room Manuscript Compilation

```bash
# Using Tectonic or pdflatex + bibtex:
tectonic -X compile paper/main.tex --outdir paper/build
# Or unpack dist/arxiv_submission.tar.gz in an empty directory and compile main.tex.
```
