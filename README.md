# Conditional Explicit Bounds and Zero-Gap Low-Range Classifications for Generalized `qx+d` Cycles via `openai/math` Family 383

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25600861.svg)](https://doi.org/10.5281/zenodo.25600861)

Lean 4.36.0 formalization (**15 modules, 188 public theorems/lemmas, zero `sorry`, zero `native_decide`, zero custom axioms**), unified 10-page arXiv-ready paper PDF (zero warnings / zero boxes), CPU C++17 audits (`4 × 10^8` odd samples), and AMD RX 7900 XT (`gfx1100`) HIP/ROCm GPU scan (`1.5 × 10^10` odd integers, `x₀ ≤ 10^10`, `1.566 s`, `POST_VERIFIED = true`).

- **Paper PDF (10 pages, Tectonic 0 warnings / 0 boxes):** [paper/route_a_abc_collatz.pdf](paper/route_a_abc_collatz.pdf)
- **Self-contained LaTeX & arXiv checklist:** [paper/route_a_abc_collatz.tex](paper/route_a_abc_collatz.tex) · [paper/ARXIV_CHECKLIST.md](paper/ARXIV_CHECKLIST.md)
- **Release `v2.0.0` (Concept DOI `10.5281/zenodo.25600861`):** [`releases/tag/v2.0.0`](https://github.com/aaddbda/collatz-abc-cycles-lean/releases/tag/v2.0.0) (prior `v1.1.0` DOI: [`10.5281/zenodo.25602093`](https://doi.org/10.5281/zenodo.25602093))
- **Author:** Wangchaohong Ke (East China University of Science and Technology, `kewangchaohong@gmail.com`, ORCID [`0009-0005-2875-719X`](https://orcid.org/0009-0005-2875-719X))

## What's New in `v2.0.0` (Merged `ConditionalABC/`)

`v2.0.0` merges the 11-module `ConditionalABC/` pluggable sub-library (`104` theorems) into the 4-module `3x+d` Route A core (`84` theorems) for a single cohesive **`15`-module / `188`-theorem** repository and flagship paper:

1. **Generalization to all odd `q ≥ 3`, odd `d ≥ 1`, `gcd(q, d) = 1`**: `(q - 2)` affine invariant, `(q - 2)`-free projective height lower bound, universal `δ = 1/q` Baker-free 1-circuit bound, and all-odd-`q` all-`m` 2-adic proper-subsum exclusion.
2. **Zero-gap complete 1-circuit classifications (unbounded `x ∈ ℕ`)**: Pure-kernel `by decide` `u`-reduction certificates (`3x+1`: `n ≤ 1000`; `5x+1`, `3x+5`: `n ≤ 500`) stitched with `ParamABCInterface (1/2) C` (`C ≤ 10^200 / 10^45 / 10^100`).
3. **Unconditional arbitrary-`m` mod-256 sieve & `m = 2` dichotomy**: Eliminates `86/128` (`67.19%`) odd minimum-valley residues for `3x+1` (`x₀ > 1`) and `39/128` (`30.47%`) for `5x+1` (`x₀ ∉ {1, 13}`); excludes all 62 proper subsums for `m = 2`.
4. **Single-line upgrade bridge**: `Plugs/UnconditionalBridge.lean` wraps every theorem for one-line activation if and when `openai/math` Family 383 completes traditional human peer review.
5. **15-billion-sample GPU scan**: Exact device-side 128-bit RX 7900 XT HIP kernel + Python arbitrary-precision post-verification (`1.566 s`, `gpu_ovf = 0`, `POST_VERIFIED = true`) covering 1-circuits and minimal-valley 2-cycles for `x₀ ≤ 10^10`.

## Academic Boundary Statement

As of December 24, 2026, `openai/math` Family 383 has compiled zero-`sorry` in Lean 4 (`v4.34.1`) but remains pending full traditional human peer review. Every conditional theorem in this repository takes the upstream interface explicitly as a pure-`Prop` parameter (zero custom axioms, zero `sorry`, zero `native_decide`). We make **no** unconditional claim regarding `abc` or Collatz, and unconditional forward Collatz odd and full-`ℕ` stopping-time density increments are **`0`**.

## Lean 4 Module Catalog (`15` modules, `188/188` standard-axiom theorems)

- **Core Route A `3x+d` (`4` modules, `84` theorems)**: `GenCollatzCycle.lean` (26), `EffectiveABCCycle.lean` (20), `FourTermExceptionCycle.lean` (18), `MCycleSubsumStructure.lean` (20).
- **Pluggable `ConditionalABC/` (`11` modules, `104` theorems)**: `Interfaces/Family383.lean` (5), `Core/CycleEquation.lean` (23), `Core/RadicalBound.lean` (11), `Core/BakerInterface.lean` (4), `Certs/LowRangeElim.lean` (8), `Certs/CongruenceSieve.lean` (14), `Theorems/OneCycle.lean` (5), `Theorems/GenQxPlusD.lean` (7), `Theorems/MCycle.lean` (12), `Theorems/CombinedBound.lean` (7), `Plugs/UnconditionalBridge.lean` (8).

## Reproduce

```bash
sha256sum -c SHA256SUMS.txt
python3 scripts/route_a4_v2_check.py
python3 scripts/cond_abc_lowrange_check.py
cd lean && lake build
lake env lean verify_route_a_axioms.lean
lake env lean verify_cond_abc_axioms.lean
```

## License

Apache License 2.0 (code and formalizations) · CC BY 4.0 (manuscript). See [CITATION.cff](CITATION.cff).
