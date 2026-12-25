# arXiv Submission Checklist — Route A `v2.0.0` (`math.NT`, cross-list `cs.LO`)

- **Title**: *Conditional Explicit Bounds and Zero-Gap Low-Range Classifications for Generalized $qx+d$ Cycles via the `openai/math` Family 383 Interfaces*
- **Author**: Wangchaohong Ke (East China University of Science and Technology, `kewangchaohong@gmail.com`, ORCID `0009-0005-2875-719X`)
- **Primary Category**: `math.NT` (Number Theory)
- **Cross-list**: `cs.LO` (Logic in Computer Science)
- **License**: Apache 2.0 (code) / CC BY 4.0 (paper)
- **Repo**: `https://github.com/aaddbda/collatz-abc-cycles-lean` (release `v2.0.0`)
- **Zenodo**: Concept DOI `10.5281/zenodo.25600861` (prior `v1.1.0` DOI: `10.5281/zenodo.25602093`)

## Verification Summary (`v2.0.0`, 2026-12-24)
- [x] `15` Lean 4.36.0 modules (`8,318` jobs, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`): `4` core Route A (`84` theorems) + `11` `ConditionalABC/` (`104` theorems) = **`188/188` standard-axiom theorems**.
- [x] Cleaned redundant `hL_pow : LStart = LStart` placeholder in `CongruenceSieve.lean`.
- [x] CPU audits: `4 × 10^8` odd samples (`3 × 10^8` `3x+d` + `10^8` `qx+d`, `0` overflows, `0` violations).
- [x] GPU HIP audit: `1.5 × 10^{10}` odd integers ($x_0 \le 10^{10}$, `3x+1`, `3x+5`, `5x+1`, AMD RX 7900 XT, `1.566 s`, `gpu_ovf = 0`, `POST_VERIFIED = true`).
- [x] `OAI383` cites repo URL, commit `2c4c41bc28c6b9ea621a8ca587988cfff55c269c`, and all 3 Family 383 preprint links; `Lean4` cited; `15/15` bidirectional citations.
- [x] Abstract `1,329` plain-text chars (`184` words, well under arXiv `1,920`-char limit); `0` warnings / `0` boxes; all 4 tables strictly before `References`.
- [ ] Upload `route_a_abc_collatz.tex` (only `.tex`, no `.pdf`) to arXiv after first-time `math.NT` endorsement (`QU7XZI`) clears.
