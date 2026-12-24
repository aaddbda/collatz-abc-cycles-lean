# Conditional Explicit Bounds for Generalized $3x+d$ Cycles via the `openai/math` Family 383 Interfaces

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25600861.svg)](https://doi.org/10.5281/zenodo.25600861)

Lean 4.36.0 formalization (**zero `sorry`, zero `native_decide`, zero custom axioms**), 9-page paper PDF, and multi-threaded C++17 numerical audits (`3 × 10^8` cumulative odd samples, `0` overflows, `0` violations) reducing finiteness and explicit length bounds for generalized $3x+d$ cycles to the public Diophantine interfaces of `openai/math` Family 383.

- **Paper PDF (9 pages, Tectonic 0 warnings):** [paper/route_a_abc_collatz.pdf](paper/route_a_abc_collatz.pdf)
- **Self-contained LaTeX source & arXiv checklist:** [paper/route_a_abc_collatz.tex](paper/route_a_abc_collatz.tex) · [paper/ARXIV_CHECKLIST.md](paper/ARXIV_CHECKLIST.md)
- **Bilingual review guide:** [REVIEW_README.md](REVIEW_README.md)
- **Release `v1.1.0` (final closure, Zenodo archive, review bundle zip + PDF + checksums):** [`releases/tag/v1.1.0`](https://github.com/aaddbda/collatz-abc-cycles-lean/releases/tag/v1.1.0) · Zenodo Concept DOI: [`10.5281/zenodo.25600861`](https://doi.org/10.5281/zenodo.25600861) (prior `v1.0.1`: [`10.5281/zenodo.25600862`](https://doi.org/10.5281/zenodo.25600862))
- **Author:** Wangchaohong Ke (East China University of Science and Technology, `kewangchaohong@gmail.com`)

## Academic Boundary Statement

1. **No unconditional claim on `abc` or Collatz.** As of December 24, 2026, the Lean 4 formalization of `openai/math` Family 383 has been independently compiled with zero `sorry`, **but full traditional human peer review is still pending**. Every theorem here that uses a Family 383 statement encodes it verbatim as an explicit pure-`Prop` hypothesis parameter (zero custom `axiom`s).
2. **Sharp distinction between `1 < c < 2` and `c > 3` (`c = 4`).** In the four-term affine plane ($m = 1$), we prove unconditionally that every generalized $3x+d$ $1$-circuit avoids all $3$ degree-$1$ lines $\mathcal{L}_1$ and all $12$ degree-$2$ Browkin–Brzeziński/Vojta conics $\mathcal{L}_2$. We also formalize a **cubic rational counterexample** (`fourTermEstimate_outside_diag_conic12_false_of_lt_three`) proving that for every $c < 3$, the bound outside only $\mathcal{L}_1 \cup \mathcal{L}_2$ is strictly false over $\mathbb{Q}$. Consequently, our Baker-free `1 < c < 2` bounds explicitly avoid a residual higher-degree exceptional set `E_hi`, whereas the Baker-combined bounds for `c > 3` (including the Brownawell–Masser regime `c = 4`) require no extra generic-position assumption beyond $\mathcal{L}_1$.
3. **Two unformalized interface seams (disclosed in Remark 4.4 of the paper).** (a) Specialization of upstream `OAI.NumberTheory.Vojta.Unbounded.Four.Estimate` (over $\overline{\mathbb{Q}}$) to `FourTermEstimate` (over `Fin 2 → ℚ`); and (b) the classical Brownawell–Masser (1986) theorem identifying the exceptional locus for $c > 3$ (in particular $c = 4$) with $\mathcal{L}_1$.
4. **Pure standard axioms & zero unconditional density gain.** All **84 public theorems/lemmas** depend solely on subsets of `[propext, Classical.choice, Quot.sound]`. Unconditional density gain for the standard Collatz map $T_1$ is **`0`** (both odd density and full $\mathbb{N}$ density).
5. **Prior literature.** Brox (2000) proved unconditionally via Baker's method that each fixed $m \ge 1$ admits only finitely many $3x+1$ $m$-cycles, and Hercher (2023) ruled out $m \le 91$. Our work is complementary: Baker-free conditional reductions from Family 383 `abc`/Vojta interfaces, uniform treatment of generalized odd $3x+d$ maps, and full Lean 4 formalization.

## Verified Assets

### Lean 4 modules (`lean/CollatzLab/`, Lean v4.36.0 / Mathlib v4.36.0)

| Module | Lines | Public theorems | Highlights |
|---|---:|---:|---|
| [GenCollatzCycle.lean](lean/CollatzLab/GenCollatzCycle.lean) | 860 | 26 | Generalized `3x+d` run invariants, `1`-circuit $2$-adic `q`-reduction, `(2m+2)`-term zero-sum tuple, Baker-free & Baker valley bounds |
| [EffectiveABCCycle.lean](lean/CollatzLab/EffectiveABCCycle.lean) | 989 | 20 | Verbatim Family 383 pure-`Prop` interfaces, exact `ℚ` Mathlib bridges, exception-free 3-term `EffectiveABC` bounds, `naive_three_term_abc_vacuous`, `SharpHigherABC` generic-position `m`-cycle bounds |
| [FourTermExceptionCycle.lean](lean/CollatzLab/FourTermExceptionCycle.lean) | 979 | 18 | Projective invariance, unconditional $\mathcal{L}_1$ and $\mathcal{L}_2$ (12-conic) exclusions, formalized cubic counterexample (`c < 3`), Baker-free `1 < c < 2` (outside `E_hi`), and Baker-combined `c = 4` bounds |
| [MCycleSubsumStructure.lean](lean/CollatzLab/MCycleSubsumStructure.lean) | 1,007 | 20 | Odd scaling & primitive `m`-cycle reduction (exact `gcd = 1`), unconditional all-`m` **all-proper-subsum** 2-adic exclusion (`genMCycleTuple_no_proper_vanishing_subsum`, $1 \le |S| \le 2m+1$) and `m=1` 14-subsum corollary (`genOneCircuitTuple_no_proper_vanishing_subsum`), sharpened primitive bounds saving a full `log d` |
| **Total** | **3,835** | **84** | Standalone build: `7185 jobs`, 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide` |

*23 pre-existing transitive `CollatzLab` dependency `.lean` files are bundled in `lean/CollatzLab/` so `lake build` works standalone.*

### C++17 numerical audits (`scripts/`, 24 threads, 128-bit arithmetic)

| Suite | Odd samples | Time (s) | Cycles | Overflows / Violations | Key result |
|---|---:|---:|---:|:---:|---|
| [route_a_gen3xd_verify.cpp](scripts/route_a_gen3xd_verify.cpp) | `10^8` | `12.84` | 31 | `0 / 0` | Recovers all expected `3x+5` cycles (`{1, 5, 19, 23}`) |
| [route_a2_four_term_verify.cpp](scripts/route_a2_four_term_verify.cpp) | `10^8` | `23.30` | 180 | `0 / 0` | `68` `1`-circuits, `L1 = L2 = 0`, `max_q3 = 1.272790`, `max_q4 = 1.122414` |
| [route_a3_mcycle_subsum_verify.cpp](scripts/route_a3_mcycle_subsum_verify.cpp) | `10^8` | `23.84` | 180 | `0 / 0` | `89` primitive / `91` imprimitive, `0` proper vanishing subsums across `172` cycles (`m ≤ 11`) |

## Reproduce

```bash
# 1. Verify SHA-256 manifest of the archived bundle files
sha256sum -c SHA256SUMS.txt

# 2. Build standalone Lean 4 subset & verify all 84 axiom audits
cd lean
lake exe cache get   # optional prebuilt Mathlib oleans
lake build
lake env lean verify_route_a_axioms.lean

# 3. Compile and run C++17 numerical audits & 2-adic valuation check
cd ../scripts
python3 route_a4_v2_check.py
g++ -O3 -std=c++17 -pthread route_a_gen3xd_verify.cpp -o /tmp/route_a_gen3xd_verify
g++ -O3 -std=c++17 -pthread route_a2_four_term_verify.cpp -o /tmp/route_a2_four_term_verify
g++ -O3 -std=c++17 -pthread route_a3_mcycle_subsum_verify.cpp -o /tmp/route_a3_mcycle_subsum_verify

# 4. Recompile the 9-page paper PDF
cd ../paper
tectonic route_a_abc_collatz.tex
```

## Provenance & License

Read-only copies of the upstream `openai/math` Family 383 comparator files are archived under [docs/references/openai_math_383/](docs/references/openai_math_383/). Licensed under the [Apache License 2.0](LICENSE). Please see [CITATION.cff](CITATION.cff) for citation metadata.
