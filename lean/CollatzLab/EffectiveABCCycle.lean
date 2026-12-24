/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import CollatzLab.GenCollatzCycle
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import all CollatzLab.SimonsDeWeger
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Conditional Explicit Bounds for Generalized `3x+d` Cycles via `openai/math` Family 383

This module encodes the exact public statements of `openai/math` Family 383
(`EffectiveABC.lean` and `SharpHigherABC.lean`) as pure `Prop` hypotheses (**zero custom axioms**,
**zero `sorry`**, **zero `native_decide`**).

**Academic boundary**: As of 2026-12-24, `openai/math` Family 383 has compiled zero-`sorry` in
Lean 4 but remains pending full traditional human peer review. Every theorem below is an explicit
**conditional reduction**: if the corresponding Family 383 hypothesis holds, then the stated bound
follows unconditionally in Lean 4's kernel.

Main results:
1. Verbatim-aligned interfaces: `EffectiveABCBound`, `OAIEffectiveABCHyp`, `oaiCutoff` (4-level
   exponential tower), `oaiTupleHeight`, `oaiRadical`, `oaiCharge`, `oaiCost`, `oaiRatioField`,
   `SharpHigherABCAt`, and `SharpHigherABCHyp`.
2. Exact `ℚ` bridge lemmas: `oaiCharge_rat_rat`, `oaiCost_rat`, `oaiRatioField_finrank_rat`,
   `sharpHigherABCAt_of_hyp`, `oaiTupleHeight_int_ge`, and `oaiRadical_int_le_log_rad`.
3. **Stage 1a (Pure 3-term `EffectiveABC`, zero exceptions, zero Baker)**:
   `gen_one_circuit_exp_bound_of_abc`, `gen_one_circuit_explicit_bounds_of_abc_one`,
   `gen_one_circuit_bounds_of_oai_effective_abc`, `steiner_one_circuit_bounds_of_oai_effective_abc`,
   and the negative control `naive_three_term_abc_vacuous`.
4. **Stage 1b & Stage 2 (`SharpHigherABC` for generalized `3x+d` `m`-cycles)**:
   `gen_mcycle_len_bound_of_sharp_higher_abc` (Baker-free for `0 < ε < 1`),
   `gen_mcycle_len_bound_of_sharp_higher_abc_and_baker` (all `ε > 0`),
   `gen_mcycle_generic_bounded_of_oai_sharp_higher_abc`, and
   `collatz_mcycle_generic_bounded_of_oai_sharp_higher_abc`.
-/

public section

namespace CollatzLab

open NumberField IsDedekindDomain

/-! ## 1. Verbatim-Aligned `openai/math` Family 383 Interfaces (Pure `Prop`) -/

/-- Radical of a natural number: product of distinct prime factors. -/
@[expose] def abcRadical (n : ℕ) : ℕ := n.primeFactors.prod id

/-- Admissible primitive positive triple `(a, b, c)` with `a + b = c` and `gcd(a, b) = 1`. -/
@[expose] def abcAdmissible (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.Coprime a b

/-- Parameterized effective 3-term `abc` inequality `c ≤ K * rad(a*b*c)^(1 + δ)`. -/
@[expose] def EffectiveABCBound (K δ : ℝ) : Prop :=
  ∀ a b c : ℕ, abcAdmissible a b c →
    (c : ℝ) ≤ K * (abcRadical (a * b * c) : ℝ) ^ (1 + δ)

/-- `OAI.NumberTheory.ABC.Effective.eta`. -/
noncomputable def oaiEta (δ : ℝ) : ℝ := δ / (1 + 2 * δ)

/-- `OAI.NumberTheory.ABC.Effective.wittLength`. -/
noncomputable def oaiWittLength (η : ℝ) : ℕ := 2 ^ ⌈64000 / η⌉₊

/-- `OAI.NumberTheory.ABC.Effective.digitCount`. -/
noncomputable def oaiDigitCount (η : ℝ) : ℕ := 2 ^ ((oaiWittLength η) ^ 50)

/-- `OAI.NumberTheory.ABC.Effective.heightThreshold`. -/
noncomputable def oaiHeightThreshold (η : ℝ) : ℕ := 2 ^ ((oaiDigitCount η) ^ 3)

/-- `OAI.NumberTheory.ABC.Effective.cutoff` (four-level exponential tower). -/
noncomputable def oaiCutoff (δ : ℝ) : ℕ := 3 ^ oaiHeightThreshold (oaiEta δ)

/-- Pure `Prop` mirror of `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`. -/
@[expose] def OAIEffectiveABCHyp : Prop :=
  ∀ δ : ℝ, 0 < δ → EffectiveABCBound (oaiCutoff δ : ℝ) δ

/-- `OAI.NumberTheory.Vojta.normalizedLogDiscriminant`. -/
noncomputable def oaiNormalizedLogDiscriminant (F : Type) [Field F] [NumberField F] : ℝ :=
  Real.log |NumberField.discr F| / Module.finrank ℚ F

/-- `OAI.NumberTheory.Vojta.Unbounded.cost`. -/
noncomputable def oaiCost (u : ℝ) (F : Type) [Field F] [NumberField F] : ℝ :=
  (Module.finrank ℚ F : ℝ) ^ u * (1 + oaiNormalizedLogDiscriminant F)

/-- `OAI.NumberTheory.Vojta.Unbounded.charge`. -/
noncomputable def oaiCharge (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] : ℝ :=
  (∑ᶠ w : HeightOneSpectrum (𝓞 E),
    ((w.asIdeal.ramificationIdx (𝓞 F) : ℝ) - 1) * Real.log w.asIdeal.absNorm)
    / Module.finrank ℚ E

/-- `OAI.NumberTheory.Vojta.Unbounded.tupleHeight`. -/
noncomputable def oaiTupleHeight {ι E : Type} [Field E] [NumberField E] (a : ι → E) : ℝ :=
  Height.logHeight a / Module.finrank ℚ E

open Classical in
/-- `OAI.NumberTheory.Vojta.Unbounded.radical`. -/
noncomputable def oaiRadical {ι E : Type} [Field E] [NumberField E] (a : ι → E) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 E),
    if ∀ i j, v.valuation E (a i) = v.valuation E (a j)
    then 0 else Real.log (Ideal.absNorm v.asIdeal) / Module.finrank ℚ E

/-- `OAI.NumberTheory.Vojta.Unbounded.ratioField`. -/
noncomputable def oaiRatioField (F : Type) [Field F] {ι E : Type} [Field E] [Algebra F E]
    (a : ι → E) : IntermediateField F E :=
  IntermediateField.adjoin F {x | ∃ i j, a i / a j = x}

/-- Specialization of `sharp_higher_abc` to `F = E = ℚ` with explicit `(n, ε, P, C)`. -/
@[expose] def SharpHigherABCAt (n : ℕ) (ε : ℝ) (P : MvPolynomial (Fin n) ℚ)
    (C : ℝ) : Prop :=
  ∀ a : Fin (n + 1) → ℚ,
    ∑ i, a i = 0 →
    (∀ i, a i ≠ 0) →
    MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0 →
      oaiTupleHeight a ≤ (1 + ε) * oaiRadical a + C

/-- Full verbatim pure `Prop` mirror of `OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc`. -/
@[expose] def SharpHigherABCHyp : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (ε : ℝ), 0 < ε → ∀ (b : ℕ), 1 ≤ b →
    ∃ P : MvPolynomial (Fin n) ℚ,
      P ≠ 0 ∧
      P.IsHomogeneous P.totalDegree ∧
      (n = 2 → P = 1) ∧
      ∀ u : ℝ, 0 < u →
        ∃ C : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
          [Algebra F E] (a : Fin (n + 1) → E),
          ∑ i, a i = 0 →
          (∀ i, a i ≠ 0) →
          MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0 →
          Module.finrank F (oaiRatioField F a) ≤ b →
            oaiTupleHeight a ≤ (1 + ε) * (oaiRadical a + oaiCharge F E) + C * oaiCost u F

/-! ## 2. Radical Arithmetic & Exact `ℚ` Bridge Lemmas -/

lemma abcRadical_pos {n : ℕ} : 0 < abcRadical n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

lemma abcRadical_le_self {n : ℕ} (hn : 1 ≤ n) : abcRadical n ≤ n := by
  have hdvd : abcRadical n ∣ n := Nat.prod_primeFactors_dvd n
  exact Nat.le_of_dvd (by omega) hdvd

lemma abcRadical_mul_le (a b : ℕ) : abcRadical (a * b) ≤ abcRadical a * abcRadical b := by
  by_cases ha : a = 0
  · subst ha
    have h1 : 1 ≤ abcRadical b := abcRadical_pos
    simpa [abcRadical] using h1
  by_cases hb : b = 0
  · subst hb
    have h1 : 1 ≤ abcRadical a := abcRadical_pos
    simpa [abcRadical] using h1
  dsimp [abcRadical]
  rw [Nat.primeFactors_mul ha hb]
  have hsub : (a.primeFactors ∪ b.primeFactors) =
      a.primeFactors ∪ (b.primeFactors \ a.primeFactors) := by
    ext p; simp
  rw [hsub, Finset.prod_union Finset.disjoint_sdiff]
  have hle : (b.primeFactors \ a.primeFactors).prod id ≤ b.primeFactors.prod id :=
    Finset.prod_le_prod_of_subset_of_one_le Finset.sdiff_subset
      fun p hp _ => (Nat.prime_of_mem_primeFactors hp).pos
  exact Nat.mul_le_mul_left _ hle

lemma abcRadical_prime_pow_le {p k : ℕ} (hp : p.Prime) : abcRadical (p ^ k) ≤ p := by
  by_cases hk : k = 0
  · subst hk
    have := hp.pos
    simp [abcRadical]; omega
  · dsimp [abcRadical]
    rw [Nat.primeFactors_pow p hk, hp.primeFactors]
    simp

/-- For `Δ ≥ 1`, `abcRadical (3^n * Δ * 2^L) ≤ 6 * Δ`. -/
lemma abcRadical_three_two_mul_le (n L : ℕ) {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    abcRadical (3 ^ n * Δ * 2 ^ L) ≤ 6 * Δ := by
  have h1 := abcRadical_mul_le (3 ^ n * Δ) (2 ^ L)
  have h2 := abcRadical_mul_le (3 ^ n) Δ
  have h3 := abcRadical_prime_pow_le (p := 3) (k := n) (by decide)
  have h4 := abcRadical_prime_pow_le (p := 2) (k := L) (by decide)
  have h5 : abcRadical Δ ≤ Δ := abcRadical_le_self hΔ
  calc
    abcRadical (3 ^ n * Δ * 2 ^ L) ≤ abcRadical (3 ^ n * Δ) * abcRadical (2 ^ L) := h1
    _ ≤ (abcRadical (3 ^ n) * abcRadical Δ) * abcRadical (2 ^ L) :=
        Nat.mul_le_mul_right _ h2
    _ ≤ (3 * Δ) * 2 := Nat.mul_le_mul (Nat.mul_le_mul h3 h5) h4
    _ = 6 * Δ := by ring

/-- Over `ℚ`, `oaiCharge ℚ ℚ = 0` because every prime has ramification index `1`. -/
theorem oaiCharge_rat_rat : oaiCharge ℚ ℚ = 0 := by
  dsimp [oaiCharge]
  apply div_eq_zero_iff.mpr
  left
  refine finsum_eq_zero_of_forall_eq_zero fun w => ?_
  have : w.asIdeal.IsPrime := w.isPrime
  apply mul_eq_zero_of_left
  rw [sub_eq_zero]
  norm_cast
  rw [Ideal.ramificationIdx_def]
  have hmap_eq : Ideal.map (algebraMap (𝓞 ℚ) (Localization.AtPrime w.asIdeal))
      (w.asIdeal.under (𝓞 ℚ)) = IsLocalRing.maximalIdeal (Localization.AtPrime w.asIdeal) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := w.asIdeal)]
    congr 1
  have hlen : ∀ (I : Ideal (Localization.AtPrime w.asIdeal)),
      I = IsLocalRing.maximalIdeal (Localization.AtPrime w.asIdeal) →
      (Module.length (Localization.AtPrime w.asIdeal)
        (Localization.AtPrime w.asIdeal ⧸ I)).toNat = 1 := by
    intro I hI
    rw [hI]
    have h1 : Module.length (Localization.AtPrime w.asIdeal)
        (Localization.AtPrime w.asIdeal ⧸
          IsLocalRing.maximalIdeal (Localization.AtPrime w.asIdeal)) = 1 := by
      rw [Module.length_eq_one_iff, isSimpleModule_iff_isCoatom, ← Ideal.isMaximal_def]
      exact IsLocalRing.maximalIdeal.isMaximal (Localization.AtPrime w.asIdeal)
    simp [h1]
  refine hlen _ ?_
  convert hmap_eq using 2
  · ext x; rfl
  · ext x
    exact Iff.rfl

/-- Over `ℚ`, `oaiCost u ℚ = 1` for every `u : ℝ`. -/
theorem oaiCost_rat (u : ℝ) : oaiCost u ℚ = 1 := by
  simp [oaiCost, oaiNormalizedLogDiscriminant]

/-- Any ratio field over `ℚ` inside `ℚ` has degree at most `1`. -/
theorem oaiRatioField_finrank_rat {ι : Type} (a : ι → ℚ) :
    Module.finrank ℚ (oaiRatioField ℚ a) ≤ 1 := by
  have hle : Module.finrank ℚ (oaiRatioField ℚ a).toSubmodule ≤ Module.finrank ℚ ℚ :=
    Submodule.finrank_le _
  simpa using hle

/-- Extract the `F = E = ℚ` specialization `SharpHigherABCAt` from `SharpHigherABCHyp`. -/
theorem sharpHigherABCAt_of_hyp (hhyp : SharpHigherABCHyp) {n : ℕ} (hn : 2 ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : MvPolynomial (Fin n) ℚ,
      P ≠ 0 ∧ P.IsHomogeneous P.totalDegree ∧ (n = 2 → P = 1) ∧
      ∃ C : ℝ, SharpHigherABCAt n ε P C := by
  obtain ⟨P, hPne, hPhom, hP2, hC_all⟩ := hhyp n hn ε hε 1 (le_refl 1)
  obtain ⟨C, hC⟩ := hC_all 1 (by norm_num)
  refine ⟨P, hPne, hPhom, hP2, C, ?_⟩
  intro a hsum hne hPaeval
  have h := hC ℚ ℚ a hsum hne hPaeval (oaiRatioField_finrank_rat a)
  rw [oaiCharge_rat_rat, oaiCost_rat, add_zero, mul_one] at h
  exact h

/-- Projective height lower bound for a nonzero integer tuple:
`log (|a i| / gcd) ≤ oaiTupleHeight (fun j => (a j : ℚ))`. -/
theorem oaiTupleHeight_int_ge {k : ℕ} (a : Fin k → ℤ)
    (hne : ∀ i, a i ≠ 0) (i : Fin k) :
    let g : ℕ := (Finset.univ.gcd a).natAbs
    Real.log ((a i).natAbs / (g : ℝ)) ≤ oaiTupleHeight (fun j => (a j : ℚ)) := by
  intro g
  have hfin : Module.finrank ℚ ℚ = 1 := by simp
  dsimp [oaiTupleHeight]
  rw [hfin, Nat.cast_one, div_one]
  have : Nonempty (Fin k) := ⟨i⟩
  have hg_pos : 0 < g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    have hgcd0 : Finset.univ.gcd a = 0 := Int.natAbs_eq_zero.mp hg0
    have hai0 : a i = 0 := (Finset.gcd_eq_zero_iff.mp hgcd0) i (Finset.mem_univ i)
    exact hne i hai0
  let b : Fin k → ℤ := fun j => a j / (g : ℤ)
  have hdvd : ∀ j : Fin k, (g : ℤ) ∣ a j := fun j => by
    have h1 := Finset.gcd_dvd (f := a) (Finset.mem_univ j)
    exact Int.natCast_dvd.mpr (Int.natAbs_dvd_natAbs.mpr h1)
  have hscale : (fun j => (a j : ℚ)) = (g : ℚ) • (fun j => (b j : ℚ)) := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, b]
    have hmul : (g : ℤ) * (a j / (g : ℤ)) = a j := Int.mul_ediv_cancel' (hdvd j)
    exact_mod_cast hmul.symm
  have hgcd_b : Finset.univ.gcd b = 1 := by
    set h := (Finset.univ.gcd b).natAbs
    have hdiv_all : ∀ j : Fin k, ((g * h : ℕ) : ℤ) ∣ a j := fun j => by
      have h1 : (h : ℤ) ∣ b j :=
        Int.natCast_dvd.mpr (Int.natAbs_dvd_natAbs.mpr (Finset.gcd_dvd (Finset.mem_univ j)))
      rcases h1 with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      have hmul : (g : ℤ) * b j = a j := Int.mul_ediv_cancel' (hdvd j)
      rw [← hmul, hc]; push_cast; ring
    have hgh_dvd : ((g * h : ℕ) : ℤ) ∣ Finset.univ.gcd a :=
      Finset.dvd_gcd fun j _ => hdiv_all j
    have hgh_nat : g * h ∣ g := Int.natCast_dvd.mp hgh_dvd
    have h1 : h ∣ 1 := by
      have hgh' : g * h ∣ g * 1 := by simpa using hgh_nat
      exact (Nat.mul_dvd_mul_iff_left hg_pos).mp hgh'
    have hh1 : h = 1 := Nat.dvd_one.mp h1
    have hnorm : normalize (Finset.univ.gcd b) = Finset.univ.gcd b := Finset.normalize_gcd
    have habs : (Finset.univ.gcd b).natAbs = 1 := hh1
    rcases Int.natAbs_eq_iff.mp habs with hp | hn
    · exact hp
    · rw [hn] at hnorm
      have hneg1 : normalize (-(1 : ℤ)) = (1 : ℤ) := by
        change Int.sign (-1) * (-1) = 1; norm_num
      have h1eq : (1 : ℤ) = -1 := by simp [hneg1] at hnorm
      omega
  have hheight : Height.logHeight (fun j => (a j : ℚ)) =
      Real.log ↑(⨆ j : Fin k, |b j|) := by
    rw [hscale, Height.logHeight_eq_log_mulHeight,
      Height.mulHeight_smul_eq_mulHeight _ (by exact_mod_cast hg_pos.ne')]
    have hrat := Rat.logHeight_eq_max_abs_of_gcd_eq_one hgcd_b
    rw [Height.logHeight_eq_log_mulHeight] at hrat
    exact hrat
  rw [hheight]
  have hbi_le : |b i| ≤ ⨆ j : Fin k, |b j| := Finite.le_ciSup (fun j : Fin k => |b j|) i
  have hbi_eq : ((b i).natAbs : ℝ) = (a i).natAbs / (g : ℝ) := by
    have hmul : (g : ℤ) * b i = a i := Int.mul_ediv_cancel' (hdvd i)
    have hnat : g * (b i).natAbs = (a i).natAbs := by
      have := congrArg Int.natAbs hmul
      simpa [Int.natAbs_mul] using this
    have hR : (g : ℝ) * ((b i).natAbs : ℝ) = ((a i).natAbs : ℝ) := by exact_mod_cast hnat
    have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
    field_simp
    linarith
  have hbi_pos : (0 : ℝ) < (a i).natAbs / (g : ℝ) := by
    have ha_pos : (0 : ℝ) < ((a i).natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_pos.mpr (hne i)
    have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
    positivity
  have hbi_cast : ((|b i| : ℤ) : ℝ) = ((b i).natAbs : ℝ) := by
    rw [Int.abs_eq_natAbs, Int.cast_natCast]
  have hle_R : (a i).natAbs / (g : ℝ) ≤ ((⨆ j : Fin k, |b j| : ℤ) : ℝ) := by
    rw [← hbi_eq, ← hbi_cast]
    exact_mod_cast hbi_le
  exact Real.log_le_log hbi_pos hle_R

private lemma rat_norm_intCast (p : ℤ) : Algebra.norm ℤ (p : 𝓞 ℚ) = p := by
  have hfin : Module.finrank ℤ (𝓞 ℚ) = 1 := by rw [RingOfIntegers.rank ℚ]; simp
  have : (p : 𝓞 ℚ) = algebraMap ℤ (𝓞 ℚ) p := rfl
  rw [this, Algebra.norm_algebraMap, hfin, pow_one]

private lemma rat_heightOne_prime_and_mem_dvd (v : HeightOneSpectrum (𝓞 ℚ)) :
    (Ideal.absNorm v.asIdeal).Prime ∧
    ∀ z : ℤ, Rat.ringOfIntegersEquiv.symm z ∈ v.asIdeal →
      Ideal.absNorm v.asIdeal ∣ z.natAbs := by
  let e := Rat.ringOfIntegersEquiv
  let I : Ideal ℤ := v.asIdeal.map e.toRingHom
  have : I.IsPrime := Ideal.map_isPrime_of_equiv e
  have hI_ne : I ≠ ⊥ := by
    intro hbot
    have : v.asIdeal = ⊥ := by
      have := congrArg (Ideal.map e.symm.toRingHom) hbot
      simpa [I, Ideal.map_map] using this
    exact v.ne_bot this
  obtain ⟨p0, hp0⟩ := Submodule.IsPrincipal.principal I
  have hp0_ne : p0 ≠ 0 := by
    intro h0; apply hI_ne
    rw [hp0, h0, Ideal.span_singleton_eq_bot]
  have hp0_prime : Prime p0 := by
    rw [← Ideal.span_singleton_prime hp0_ne]
    have hsp : Ideal.span ({p0} : Set ℤ) = I := hp0.symm
    rw [hsp]; infer_instance
  have hnorm_eq : Ideal.absNorm v.asIdeal = p0.natAbs := by
    have hv_eq : v.asIdeal = Ideal.span {e.symm p0} := by
      have h1 : I.map e.symm.toRingHom = v.asIdeal := by
        simp [I, Ideal.map_map]
      rw [← h1, hp0, Ideal.map_span]
      simp
    rw [hv_eq, Ideal.absNorm_span_singleton]
    have hsm : e.symm p0 = (p0 : 𝓞 ℚ) := by
      apply RingOfIntegers.ext
      simp
    rw [hsm, rat_norm_intCast]
  refine ⟨?_, ?_⟩
  · rw [hnorm_eq]; exact Int.prime_iff_natAbs_prime.mp hp0_prime
  · intro z hz
    have hzI : z ∈ I := by
      have : e (e.symm z) ∈ I := Ideal.mem_map_of_mem e.toRingHom hz
      simpa using this
    rw [hp0, Ideal.mem_span_singleton] at hzI
    rw [hnorm_eq]
    exact Int.natAbs_dvd_natAbs.mpr hzI

private lemma rat_heightOne_absNorm_inj :
    Function.Injective (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) := by
  intro v1 v2 heq
  let e := Rat.ringOfIntegersEquiv
  let I1 : Ideal ℤ := v1.asIdeal.map e.toRingHom
  let I2 : Ideal ℤ := v2.asIdeal.map e.toRingHom
  obtain ⟨p1, hp1⟩ := Submodule.IsPrincipal.principal I1
  obtain ⟨p2, hp2⟩ := Submodule.IsPrincipal.principal I2
  have hn1 : Ideal.absNorm v1.asIdeal = p1.natAbs := by
    have hv1 : v1.asIdeal = Ideal.span {e.symm p1} := by
      have h1 : I1.map e.symm.toRingHom = v1.asIdeal := by simp [I1, Ideal.map_map]
      rw [← h1, hp1, Ideal.map_span]; simp
    rw [hv1, Ideal.absNorm_span_singleton]
    have hsm : e.symm p1 = (p1 : 𝓞 ℚ) := by apply RingOfIntegers.ext; simp
    rw [hsm, rat_norm_intCast]
  have hn2 : Ideal.absNorm v2.asIdeal = p2.natAbs := by
    have hv2 : v2.asIdeal = Ideal.span {e.symm p2} := by
      have h2 : I2.map e.symm.toRingHom = v2.asIdeal := by simp [I2, Ideal.map_map]
      rw [← h2, hp2, Ideal.map_span]; simp
    rw [hv2, Ideal.absNorm_span_singleton]
    have hsm : e.symm p2 = (p2 : 𝓞 ℚ) := by apply RingOfIntegers.ext; simp
    rw [hsm, rat_norm_intCast]
  have hnat : p1.natAbs = p2.natAbs := by linarith [heq, hn1, hn2]
  have hI_eq : I1 = I2 := by
    rw [hp1, hp2]
    rcases Int.natAbs_eq_natAbs_iff.mp hnat with h | h
    · rw [h]
    · rw [h]
      exact Ideal.span_singleton_neg p2
  have hv_eq : v1.asIdeal = v2.asIdeal := by
    have h1 : I1.map e.symm.toRingHom = v1.asIdeal := by simp [I1, Ideal.map_map]
    have h2 : I2.map e.symm.toRingHom = v2.asIdeal := by simp [I2, Ideal.map_map]
    rw [← h1, ← h2, hI_eq]
  exact HeightOneSpectrum.ext hv_eq

/-- For a nonzero integer tuple whose prime divisors all divide `M ≥ 1`,
its `ℚ`-radical in `SharpHigherABC` satisfies `oaiRadical ≤ log (abcRadical M)`. -/
theorem oaiRadical_int_le_log_rad {k : ℕ} (a : Fin k → ℤ)
    (_hne : ∀ i, a i ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    (hsupp : ∀ i : Fin k, ∀ p : ℕ, p.Prime → p ∣ (a i).natAbs → p ∣ M) :
    oaiRadical (fun j => (a j : ℚ)) ≤ Real.log (abcRadical M) := by
  classical
  have hfin : Module.finrank ℚ ℚ = 1 := by simp
  let f : HeightOneSpectrum (𝓞 ℚ) → ℝ := fun v =>
    if ∀ i j, v.valuation ℚ (a i : ℚ) = v.valuation ℚ (a j : ℚ)
    then 0 else Real.log (Ideal.absNorm v.asIdeal) / Module.finrank ℚ ℚ
  have heq_f : oaiRadical (fun j => (a j : ℚ)) = ∑ᶠ v, f v := by
    dsimp [oaiRadical]
    refine finsum_congr fun v => ?_
    dsimp [f]
    by_cases h : ∀ i j, v.valuation ℚ (a i : ℚ) = v.valuation ℚ (a j : ℚ) <;>
      simp [h]
  rw [heq_f]
  let S : Set (HeightOneSpectrum (𝓞 ℚ)) :=
    {v | Ideal.absNorm v.asIdeal ∈ M.primeFactors}
  have hS_fin : S.Finite := by
    refine Set.Finite.of_finite_image (f := fun v => Ideal.absNorm v.asIdeal) ?_
      (Set.injOn_of_injective rat_heightOne_absNorm_inj)
    exact (M.primeFactors.finite_toSet).subset (by rintro _ ⟨v, hv, rfl⟩; exact hv)
  have hsupp_f : Function.support f ⊆ S := by
    intro v hv
    have hfv : f v ≠ 0 := hv
    by_cases heq : ∀ i j, v.valuation ℚ (a i : ℚ) = v.valuation ℚ (a j : ℚ)
    · exact False.elim (hfv (by dsimp [f]; rw [ite_eq_left heq]))
    · push Not at heq
      obtain ⟨i, j, hij⟩ := heq
      have hlt_one : ∃ t : Fin k, v.valuation ℚ (a t : ℚ) < 1 := by
        have hle_i : v.valuation ℚ (a i : ℚ) ≤ 1 := by
          have : (a i : ℚ) = algebraMap (𝓞 ℚ) ℚ (Rat.ringOfIntegersEquiv.symm (a i)) :=
            (Rat.ringOfIntegersEquiv_symm_apply_coe (a i)).symm
          rw [this]; exact v.valuation_le_one _
        have hle_j : v.valuation ℚ (a j : ℚ) ≤ 1 := by
          have : (a j : ℚ) = algebraMap (𝓞 ℚ) ℚ (Rat.ringOfIntegersEquiv.symm (a j)) :=
            (Rat.ringOfIntegersEquiv_symm_apply_coe (a j)).symm
          rw [this]; exact v.valuation_le_one _
        rcases lt_or_eq_of_le hle_i with hli | hei
        · exact ⟨i, hli⟩
        · rcases lt_or_eq_of_le hle_j with hlj | hej
          · exact ⟨j, hlj⟩
          · exact False.elim (hij (hei.trans hej.symm))
      obtain ⟨t, ht⟩ := hlt_one
      have hmem : Rat.ringOfIntegersEquiv.symm (a t) ∈ v.asIdeal := by
        have hcoe : (a t : ℚ) = algebraMap (𝓞 ℚ) ℚ (Rat.ringOfIntegersEquiv.symm (a t)) :=
          (Rat.ringOfIntegersEquiv_symm_apply_coe (a t)).symm
        rw [hcoe] at ht
        exact (v.valuation_lt_one_iff_mem _).mp ht
      obtain ⟨hp, hdvd_fn⟩ := rat_heightOne_prime_and_mem_dvd v
      have hdvd_at : Ideal.absNorm v.asIdeal ∣ (a t).natAbs := hdvd_fn (a t) hmem
      have hdvd_M : Ideal.absNorm v.asIdeal ∣ M := hsupp t _ hp hdvd_at
      exact Nat.mem_primeFactors.mpr ⟨hp, hdvd_M, by omega⟩
  rw [finsum_eq_sum_of_support_subset f (s := hS_fin.toFinset)
    (fun v hv => hS_fin.mem_toFinset.mpr (hsupp_f hv))]
  have hterm_le : ∑ v ∈ hS_fin.toFinset, f v ≤
      ∑ v ∈ hS_fin.toFinset, Real.log (Ideal.absNorm v.asIdeal) := by
    refine Finset.sum_le_sum fun v _ => ?_
    dsimp [f]
    rw [hfin, Nat.cast_one, div_one]
    split_ifs
    · have hp := (rat_heightOne_prime_and_mem_dvd v).1
      exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    · exact le_refl _
  have hinj_sum : ∑ v ∈ hS_fin.toFinset, Real.log (Ideal.absNorm v.asIdeal) ≤
      ∑ p ∈ M.primeFactors, Real.log (p : ℝ) := by
    have himg : ∑ v ∈ hS_fin.toFinset, Real.log (Ideal.absNorm v.asIdeal) =
        ∑ p ∈ hS_fin.toFinset.image (fun v => Ideal.absNorm v.asIdeal), Real.log (p : ℝ) :=
      (Finset.sum_image (f := fun p : ℕ => Real.log (p : ℝ))
        (fun _ _ _ _ h => rat_heightOne_absNorm_inj h)).symm
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
    exact hS_fin.mem_toFinset.mp hv
  have hlog_prod : ∑ p ∈ M.primeFactors, Real.log (p : ℝ) = Real.log (abcRadical M) := by
    dsimp [abcRadical]
    rw [Nat.cast_prod, Real.log_prod]
    · simp
    · intro p hp; exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  linarith

/-! ## 3. Stage 1a: Pure 3-Term `EffectiveABC` Bounds (Zero Exceptions, Zero Baker) -/

/-- Under any `EffectiveABCBound K δ` (`0 < K`, `0 < δ`, `δ < 5/3`), every generalized `3x+d`
1-circuit obeys an explicit upper bound on `n`:
`2^((5 - 3*δ)*n) < K^5 * (6*d)^(5*(1+δ)) * (1+d)^(5*δ)`. -/
theorem gen_one_circuit_exp_bound_of_abc {K δ : ℝ}
    (hK : 0 < K) (hδ : 0 < δ) (_hδ_hi : δ < 5 / 3)
    (habc : EffectiveABCBound K δ)
    {d x n b : ℕ} (hc : IsGenOneCircuit d x n b) :
    (2 : ℝ) ^ ((5 - 3 * δ) * (n : ℝ)) <
      K ^ (5 : ℕ) * (6 * (d : ℝ)) ^ (5 * (1 + δ)) * ((1 + d : ℕ) : ℝ) ^ (5 * δ) := by
  rcases gen_one_circuit_eq hc with ⟨hlt, _, _⟩
  rcases gen_one_circuit_q_eq hc with ⟨q, hq_pos, _, hq_eq⟩
  set Δ := 2 ^ (n + b) - 3 ^ n
  have hΔ_pos : 1 ≤ Δ := by omega
  have h3n_pos : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
  have h2L_eq : 3 ^ n + Δ = 2 ^ (n + b) := by omega
  have hcop : Nat.Coprime (3 ^ n) Δ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : Nat.gcd (3 ^ n) Δ = Nat.gcd (3 ^ n) (Δ + 3 ^ n) := by
      rw [Nat.gcd_add_self_right]
    rw [h1, add_comm, h2L_eq]
    exact ((by decide : Nat.Coprime 3 2).pow n (n + b)).gcd_eq_one
  have habc_app := habc (3 ^ n) Δ (2 ^ (n + b)) ⟨h3n_pos, hΔ_pos, h2L_eq, hcop⟩
  have hrad_le : abcRadical (3 ^ n * Δ * 2 ^ (n + b)) ≤ 6 * Δ :=
    abcRadical_three_two_mul_le n (n + b) hΔ_pos
  have hΔ_le : Δ ≤ d * 2 ^ b := by
    have h1 : Δ ≤ Δ * q := Nat.le_mul_of_pos_right Δ hq_pos
    rw [hq_eq] at h1
    have h2 : d * (2 ^ b - 1) ≤ d * 2 ^ b := Nat.mul_le_mul_left d (Nat.sub_le _ _)
    exact le_trans h1 h2
  have hrad_R :
      (abcRadical (3 ^ n * Δ * 2 ^ (n + b)) : ℝ) ≤ 6 * (d : ℝ) * (2 : ℝ) ^ b := by
    have hnat : abcRadical (3 ^ n * Δ * 2 ^ (n + b)) ≤ 6 * d * 2 ^ b := by
      calc
        abcRadical (3 ^ n * Δ * 2 ^ (n + b)) ≤ 6 * Δ := hrad_le
        _ ≤ 6 * (d * 2 ^ b) := Nat.mul_le_mul_left 6 hΔ_le
        _ = 6 * d * 2 ^ b := by ring
    exact_mod_cast hnat
  have hpow_rad : (abcRadical (3 ^ n * Δ * 2 ^ (n + b)) : ℝ) ^ (1 + δ) ≤
      (6 * (d : ℝ) * (2 : ℝ) ^ b) ^ (1 + δ) :=
    Real.rpow_le_rpow (by positivity) hrad_R (by linarith)
  have h2L_le : (2 : ℝ) ^ (n + b) ≤ K * (6 * (d : ℝ) * (2 : ℝ) ^ b) ^ (1 + δ) := by
    have hcast : ((2 ^ (n + b) : ℕ) : ℝ) = (2 : ℝ) ^ (n + b) := Nat.cast_pow 2 (n + b)
    rw [← hcast]
    exact le_trans habc_app (mul_le_mul_of_nonneg_left hpow_rad hK.le)
  have h5_b : (2 : ℝ) ^ (5 * b) < ((1 + d : ℕ) : ℝ) ^ (5 : ℕ) * (2 : ℝ) ^ (3 * n) := by
    exact_mod_cast gen_one_circuit_five_b_bound hc
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by have := hc.hd; omega : 1 ≤ d)
  have h2L5 : ((2 : ℝ) ^ (n + b)) ^ (5 : ℕ) ≤
      (K * (6 * (d : ℝ) * (2 : ℝ) ^ b) ^ (1 + δ)) ^ (5 : ℕ) :=
    pow_le_pow_left₀ (by positivity) h2L_le 5
  have hsplit_lhs :
      ((2 : ℝ) ^ (n + b)) ^ (5 : ℕ) = (2 : ℝ) ^ (5 * n) * (2 : ℝ) ^ (5 * b) := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  have hsplit_rhs : (K * (6 * (d : ℝ) * (2 : ℝ) ^ b) ^ (1 + δ)) ^ (5 : ℕ) =
      K ^ (5 : ℕ) * (6 * (d : ℝ)) ^ (5 * (1 + δ)) * ((2 : ℝ) ^ (5 * b)) ^ (1 + δ) := by
    rw [mul_pow, Real.mul_rpow (by positivity) (by positivity), mul_pow]
    have h6 : ((6 * (d : ℝ)) ^ (1 + δ)) ^ (5 : ℕ) = (6 * (d : ℝ)) ^ (5 * (1 + δ)) := by
      rw [← Real.rpow_natCast ((6 * (d : ℝ)) ^ (1 + δ)) 5, ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    have h2 : (((2 : ℝ) ^ b) ^ (1 + δ)) ^ (5 : ℕ) = ((2 : ℝ) ^ (5 * b)) ^ (1 + δ) := by
      rw [← Real.rpow_natCast (((2 : ℝ) ^ b) ^ (1 + δ)) 5,
        ← Real.rpow_mul (by positivity),
        show (2 : ℝ) ^ (5 * b) = ((2 : ℝ) ^ b) ^ (5 : ℕ) by rw [← pow_mul, mul_comm],
        ← Real.rpow_natCast ((2 : ℝ) ^ b) 5, ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    rw [h6, h2]; ring
  rw [hsplit_lhs, hsplit_rhs] at h2L5
  have hcancel : (2 : ℝ) ^ (5 * n) ≤
      K ^ (5 : ℕ) * (6 * (d : ℝ)) ^ (5 * (1 + δ)) * ((2 : ℝ) ^ (5 * b)) ^ δ := by
    have h2b_eq :
        ((2 : ℝ) ^ (5 * b)) ^ (1 + δ) = (2 : ℝ) ^ (5 * b) * ((2 : ℝ) ^ (5 * b)) ^ δ := by
      rw [Real.rpow_add (by positivity), Real.rpow_one]
    rw [h2b_eq] at h2L5
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (5 * b) := by positivity
    nlinarith
  have h2b_rpow : ((2 : ℝ) ^ (5 * b)) ^ δ <
      (((1 + d : ℕ) : ℝ) ^ (5 : ℕ) * (2 : ℝ) ^ (3 * n)) ^ δ :=
    Real.rpow_lt_rpow (by positivity) h5_b hδ
  have h2b_rhs : (((1 + d : ℕ) : ℝ) ^ (5 : ℕ) * (2 : ℝ) ^ (3 * n)) ^ δ =
      ((1 + d : ℕ) : ℝ) ^ (5 * δ) * (2 : ℝ) ^ (3 * δ * (n : ℝ)) := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
    have h1 : (((1 + d : ℕ) : ℝ) ^ (5 : ℕ)) ^ δ = ((1 + d : ℕ) : ℝ) ^ (5 * δ) := by
      rw [← Real.rpow_natCast ((1 + d : ℕ) : ℝ) 5, ← Real.rpow_mul (by positivity)]
      push_cast; rfl
    have h2 : ((2 : ℝ) ^ (3 * n)) ^ δ = (2 : ℝ) ^ (3 * δ * (n : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) (3 * n), ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    rw [h1, h2]
  rw [h2b_rhs] at h2b_rpow
  have hlt_all : (2 : ℝ) ^ (5 * n) <
      K ^ (5 : ℕ) * (6 * (d : ℝ)) ^ (5 * (1 + δ)) *
      (((1 + d : ℕ) : ℝ) ^ (5 * δ) * (2 : ℝ) ^ (3 * δ * (n : ℝ))) :=
    lt_of_le_of_lt hcancel (mul_lt_mul_of_pos_left h2b_rpow (by positivity))
  have hlhs_r : (2 : ℝ) ^ (5 * n) =
      (2 : ℝ) ^ ((5 - 3 * δ) * (n : ℝ)) * (2 : ℝ) ^ (3 * δ * (n : ℝ)) := by
    rw [← Real.rpow_add (by positivity), ← Real.rpow_natCast (2 : ℝ) (5 * n)]
    congr 1; push_cast; ring
  rw [hlhs_r] at hlt_all
  have hpos3 : (0 : ℝ) < (2 : ℝ) ^ (3 * δ * (n : ℝ)) := by positivity
  nlinarith

/-- Explicit logarithmic bounds on `n`, `b`, and `x` for any generalized `3x+d` 1-circuit
under `EffectiveABCBound K 1` (`δ = 1`, `0 < K`). -/
theorem gen_one_circuit_explicit_bounds_of_abc_one {K : ℝ} (hK : 0 < K)
    (habc : EffectiveABCBound K 1)
    {d x n b : ℕ} (hc : IsGenOneCircuit d x n b) :
    (n : ℝ) <
      (5 * Real.log K + 10 * Real.log (6 * (d : ℝ)) +
        5 * Real.log ((1 + d : ℕ) : ℝ)) / (2 * Real.log 2) ∧
    (b : ℝ) < (3 * (n : ℝ) + 5 * Real.log ((1 + d : ℕ) : ℝ) / Real.log 2) / 5 ∧
    x < d * 3 ^ n := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by have := hc.hd; omega : 1 ≤ d)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp := gen_one_circuit_exp_bound_of_abc hK (by norm_num) (by norm_num) habc hc
  have hlog := Real.log_lt_log (by positivity) hexp
  rw [Real.log_rpow (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_rpow (by positivity), Real.log_rpow (by positivity)] at hlog
  have hn_lt : (n : ℝ) <
      (5 * Real.log K + 10 * Real.log (6 * (d : ℝ)) +
        5 * Real.log ((1 + d : ℕ) : ℝ)) / (2 * Real.log 2) := by
    rw [lt_div_iff₀ (by positivity)]
    have h5 : ((5 : ℕ) : ℝ) = 5 := by norm_num
    rw [h5] at hlog
    linarith
  have h5b : (2 : ℝ) ^ (5 * b) < ((1 + d : ℕ) : ℝ) ^ (5 : ℕ) * (2 : ℝ) ^ (3 * n) := by
    exact_mod_cast gen_one_circuit_five_b_bound hc
  have hlogb := Real.log_lt_log (by positivity) h5b
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at hlogb
  have hb_lt :
      (b : ℝ) < (3 * (n : ℝ) + 5 * Real.log ((1 + d : ℕ) : ℝ) / Real.log 2) / 5 := by
    have h1 : 5 * (b : ℝ) * Real.log 2 <
        3 * (n : ℝ) * Real.log 2 + 5 * Real.log ((1 + d : ℕ) : ℝ) := by
      push_cast at hlogb ⊢; linarith
    have h2 : 5 * (b : ℝ) < 3 * (n : ℝ) + 5 * Real.log ((1 + d : ℕ) : ℝ) / Real.log 2 := by
      have := (lt_div_iff₀ hlog2).mpr h1
      rw [add_div, mul_div_cancel_right₀ _ hlog2.ne'] at this
      linarith
    linarith
  exact ⟨hn_lt, hb_lt, gen_one_circuit_x_lt hc⟩

/-- Conditional explicit bounds for all generalized `3x+d` 1-circuits under
`OAIEffectiveABCHyp` (`δ = 1`, `K = oaiCutoff 1`). -/
theorem gen_one_circuit_bounds_of_oai_effective_abc (habc : OAIEffectiveABCHyp)
    {d x n b : ℕ} (hc : IsGenOneCircuit d x n b) :
    (n : ℝ) <
      (5 * Real.log (oaiCutoff 1 : ℝ) + 10 * Real.log (6 * (d : ℝ)) +
        5 * Real.log ((1 + d : ℕ) : ℝ)) / (2 * Real.log 2) ∧
    (b : ℝ) < (3 * (n : ℝ) + 5 * Real.log ((1 + d : ℕ) : ℝ) / Real.log 2) / 5 ∧
    x < d * 3 ^ n := by
  have hK : (0 : ℝ) < (oaiCutoff 1 : ℝ) := by
    exact_mod_cast (by dsimp [oaiCutoff]; positivity : 0 < oaiCutoff 1)
  exact gen_one_circuit_explicit_bounds_of_abc_one hK (habc 1 (by norm_num)) hc

/-- Direct specialization to standard Collatz (`3x+1`) Steiner 1-circuits. -/
theorem steiner_one_circuit_bounds_of_oai_effective_abc (habc : OAIEffectiveABCHyp)
    {x a b : ℕ} (hc : IsOneCircuit x a b) :
    (a : ℝ) <
      (5 * Real.log (oaiCutoff 1 : ℝ) + 10 * Real.log 6 + 5 * Real.log 2) / (2 * Real.log 2) ∧
    (b : ℝ) < (3 * (a : ℝ) + 5) / 5 ∧
    x < 3 ^ a := by
  have h := gen_one_circuit_bounds_of_oai_effective_abc habc (isGenOneCircuit_one_iff.mpr hc)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · simpa using h.1
  · have h2 : 5 * Real.log ((1 + 1 : ℕ) : ℝ) / Real.log 2 = 5 := by
      have : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
      rw [this, mul_div_cancel_right₀ _ hlog2.ne']
    linarith [h.2.1, h2]
  · simpa using h.2.2

private lemma abcRadical_eq_self_of_squarefree {m : ℕ} (hm : m ≠ 0) (hsq : Squarefree m) :
    abcRadical m = m := by
  dsimp [abcRadical]
  have hfac : ∀ p ∈ m.primeFactors, m.factorization p = 1 := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpos := hprime.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hp)
    have hle : m.factorization p ≤ 1 := by
      by_contra h2
      have hpow : p ^ 2 ∣ m :=
        (hprime.pow_dvd_iff_le_factorization hm).mpr (by omega)
      have hmul : p * p ∣ m := by simpa [sq] using hpow
      exact hprime.ne_one (Nat.isUnit_iff.mp (hsq p hmul))
    omega
  calc
    ∏ p ∈ m.primeFactors, id p = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [hfac p hp, pow_one]; rfl
    _ = m := (Nat.prod_primeFactors_pow_factorization hm).symm

private lemma squarefree_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b)
    (ha : Squarefree a) (hb : Squarefree b) : Squarefree (a * b) := by
  intro x hx
  have hxa : Nat.gcd x a * Nat.gcd x a ∣ a := by
    have h := (Nat.mul_dvd_mul (Nat.gcd_dvd_left x a) (Nat.gcd_dvd_left x a)).trans hx
    have hca : Nat.Coprime (Nat.gcd x a) b := hcop.coprime_dvd_left (Nat.gcd_dvd_right x a)
    exact (hca.mul_left hca).dvd_of_dvd_mul_right h
  have hxb : Nat.gcd x b * Nat.gcd x b ∣ b := by
    have hx' : x * x ∣ b * a := by rw [mul_comm b a]; exact hx
    have h := (Nat.mul_dvd_mul (Nat.gcd_dvd_left x b) (Nat.gcd_dvd_left x b)).trans hx'
    have hcb : Nat.Coprime (Nat.gcd x b) a := hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right x b)
    exact (hcb.mul_left hcb).dvd_of_dvd_mul_right h
  have hxcop_a : Nat.Coprime x a := Nat.isUnit_iff.mp (ha _ hxa)
  have hxcop_b : Nat.Coprime x b := Nat.isUnit_iff.mp (hb _ hxb)
  have hx_ab : Nat.Coprime x (a * b) := hxcop_a.mul_right hxcop_b
  have hxdvd_ab : x ∣ a * b := (dvd_mul_right x x).trans hx
  have hx1 : x = 1 := Nat.dvd_one.mp (hx_ab.dvd_of_dvd_mul_right (by simpa using hxdvd_ab))
  rw [hx1]
  exact isUnit_one

/-- Negative control: naive 3-term `abc` applied to `3^n * x₀ + D = 2^L * x₀` is **vacuous**
whenever `n ≥ 1`, `L ≥ 1`, `D ≥ 1` and `x₀ ≥ 1` are squarefree with `gcd(x₀, 6) = 1`,
`gcd(D, 6*x₀) = 1`, and `2^L ≤ 6 * D`. -/
theorem naive_three_term_abc_vacuous {n L x0 D : ℕ} {δ : ℝ}
    (hn : 1 ≤ n) (hL : 1 ≤ L) (hx0 : 1 ≤ x0) (hD_pos : 1 ≤ D)
    (hx0_sq : Squarefree x0) (hx0_cop : Nat.Coprime x0 6)
    (hD_sq : Squarefree D) (hD_cop : Nat.Coprime D (6 * x0))
    (hbig : 2 ^ L ≤ 6 * D) (hδ : 0 ≤ δ) :
    ((2 ^ L * x0 : ℕ) : ℝ) ≤
      (abcRadical ((3 ^ n * x0) * D * (2 ^ L * x0)) : ℝ) ^ (1 + δ) := by
  have hprod_ne : (3 ^ n * x0) * D * (2 ^ L * x0) ≠ 0 := by positivity
  have hrad_ge : 6 * D * x0 ≤ abcRadical ((3 ^ n * x0) * D * (2 ^ L * x0)) := by
    have h6_sq : Squarefree (6 : ℕ) := by
      rw [show (6 : ℕ) = 2 * 3 by decide]
      exact squarefree_mul_of_coprime (by decide : Nat.Coprime 2 3)
        Nat.prime_two.squarefree Nat.prime_three.squarefree
    have h6D_sq : Squarefree (6 * D) :=
      squarefree_mul_of_coprime hD_cop.coprime_mul_right_right.symm h6_sq hD_sq
    have hcop_6D_x0 : Nat.Coprime (6 * D) x0 :=
      hx0_cop.symm.mul_left hD_cop.coprime_mul_left_right
    have h6Dx0_sq : Squarefree (6 * D * x0) :=
      squarefree_mul_of_coprime hcop_6D_x0 h6D_sq hx0_sq
    have h6Dx0_dvd : 6 * D * x0 ∣ (3 ^ n * x0) * D * (2 ^ L * x0) := by
      have h3 : 3 ∣ 3 ^ n := dvd_pow_self 3 (by omega)
      have h2 : 2 ∣ 2 ^ L := dvd_pow_self 2 (by omega)
      rcases h3 with ⟨c3, hc3⟩
      rcases h2 with ⟨c2, hc2⟩
      refine ⟨c3 * c2 * x0, ?_⟩
      rw [hc3, hc2]; ring
    have hsub : (6 * D * x0).primeFactors ⊆ ((3 ^ n * x0) * D * (2 ^ L * x0)).primeFactors :=
      Nat.primeFactors_mono h6Dx0_dvd hprod_ne
    have hrad_eq : abcRadical (6 * D * x0) = 6 * D * x0 :=
      abcRadical_eq_self_of_squarefree (by positivity) h6Dx0_sq
    calc
      6 * D * x0 = abcRadical (6 * D * x0) := hrad_eq.symm
      _ ≤ abcRadical ((3 ^ n * x0) * D * (2 ^ L * x0)) :=
        Finset.prod_le_prod_of_subset_of_one_le hsub
          fun p hp _ => (Nat.prime_of_mem_primeFactors hp).pos
  have hle : 2 ^ L * x0 ≤ abcRadical ((3 ^ n * x0) * D * (2 ^ L * x0)) :=
    le_trans (Nat.mul_le_mul_right x0 hbig) hrad_ge
  have hge1 : (1 : ℝ) ≤ (abcRadical ((3 ^ n * x0) * D * (2 ^ L * x0)) : ℝ) := by
    exact_mod_cast abcRadical_pos (n := (3 ^ n * x0) * D * (2 ^ L * x0))
  calc
    ((2 ^ L * x0 : ℕ) : ℝ) ≤ (abcRadical ((3 ^ n * x0) * D * (2 ^ L * x0)) : ℝ) := by
      exact_mod_cast hle
    _ = (abcRadical ((3 ^ n * x0) * D * (2 ^ L * x0)) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (abcRadical ((3 ^ n * x0) * D * (2 ^ L * x0)) : ℝ) ^ (1 + δ) :=
      Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)

/-! ## 4. Stage 1b & Stage 2: `SharpHigherABC` Bounds for Generalized `m`-Cycles -/

/-- Baker-free explicit length bound for any generalized `3x+d` `m`-cycle in generic position
outside the exceptional hypersurface `P`, under `SharpHigherABCAt (2 * m + 1) ε P C` (`0<ε<1`). -/
theorem gen_mcycle_len_bound_of_sharp_higher_abc {d m : ℕ} {ε C : ℝ}
    {P : MvPolynomial (Fin (2 * m + 1)) ℚ}
    (hε_lo : 0 < ε) (hε_hi : ε < 1)
    (hsharp : SharpHigherABCAt (2 * m + 1) ε P C)
    {x r s : Fin m → ℕ} (hc : IsGenMCycle d m x r s)
    (hmin : ∀ i, x ⟨0, hc.hm⟩ ≤ x i)
    (hgeneric : MvPolynomial.aeval
      ((fun i => (genMCycleTuple d m hc.hm x r s i : ℚ)) ∘ Fin.castSucc) P ≠ 0) :
    (mCycleLen r s : ℝ) <
      (ε * Real.log (m * d : ℝ) + (1 + ε) * Real.log (6 * d : ℝ) +
        Real.log (d : ℝ) + C) / ((1 - ε) * Real.log 2) := by
  set a : Fin (2 * m + 2) → ℤ := genMCycleTuple d m hc.hm x r s
  set aq : Fin (2 * m + 2) → ℚ := fun i => (a i : ℚ)
  set x0 := x ⟨0, hc.hm⟩
  set L := mCycleLen r s
  have hd_pos : 1 ≤ d := by have := hc.hd; omega
  have hm_pos : 1 ≤ m := hc.hm
  have hx0_pos : 1 ≤ x0 := hc.hx ⟨0, hc.hm⟩
  have hsum : ∑ i, aq i = 0 := by
    have hs : ∑ i, a i = 0 := genMCycleTuple_sum_eq_zero hc
    change ∑ i, (a i : ℚ) = 0
    exact_mod_cast hs
  have hne : ∀ i, aq i ≠ 0 := fun i => by
    change (a i : ℚ) ≠ 0
    exact_mod_cast genMCycleTuple_ne_zero hc i
  have hmain := hsharp aq hsum hne hgeneric
  have h0_val : (a ⟨0, by omega⟩).natAbs = 2 ^ L * x0 := by
    simp only [a, genMCycleTuple, ↓reduceIte, L, x0]
    exact Int.natAbs_natCast _
  have hht_ge := oaiTupleHeight_int_ge a (genMCycleTuple_ne_zero hc) ⟨0, by omega⟩
  have hg_dvd : (Finset.univ.gcd a).natAbs ∣ d := genMCycleTuple_gcd_dvd hc
  have hg_pos : 1 ≤ (Finset.univ.gcd a).natAbs := by
    by_contra h0
    have hzero : (Finset.univ.gcd a).natAbs = 0 := by omega
    have hgcd0 := Int.natAbs_eq_zero.mp hzero
    exact genMCycleTuple_ne_zero hc ⟨0, by omega⟩
      ((Finset.gcd_eq_zero_iff.mp hgcd0) ⟨0, by omega⟩ (Finset.mem_univ _))
  have hg_le : ((Finset.univ.gcd a).natAbs : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hd_pos hg_dvd
  have hht_lb : (L : ℝ) * Real.log 2 + Real.log (x0 : ℝ) - Real.log (d : ℝ) ≤
      oaiTupleHeight aq := by
    have hdiv_ge : (2 ^ L * x0 : ℝ) / (d : ℝ) ≤
        ((a ⟨0, by omega⟩).natAbs : ℝ) / ((Finset.univ.gcd a).natAbs : ℝ) := by
      rw [h0_val]; push_cast
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hg_le
    have hlog_le := Real.log_le_log (by positivity) hdiv_ge
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_le
    linarith
  have hrad_ub : oaiRadical aq ≤ Real.log (6 * (d : ℝ)) + Real.log (x0 : ℝ) := by
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hx0R : (0 : ℝ) < (x0 : ℝ) := by exact_mod_cast hx0_pos
    have h1 := oaiRadical_int_le_log_rad a (genMCycleTuple_ne_zero hc)
      (M := 6 * d * x0) (Nat.mul_pos (Nat.mul_pos (by decide) hd_pos) hx0_pos)
      (fun i p hp hdvd => genMCycleTuple_prime_dvd hc i hp hdvd)
    have h2 : (abcRadical (6 * d * x0) : ℝ) ≤ (6 * d * x0 : ℝ) := by
      exact_mod_cast abcRadical_le_self
        (Nat.mul_pos (Nat.mul_pos (by decide) hd_pos) hx0_pos)
    have h3 := Real.log_le_log (by exact_mod_cast abcRadical_pos (n := 6 * d * x0)) h2
    rw [Real.log_mul (by positivity) (by positivity)] at h3
    linarith
  have hx0_ub : Real.log (x0 : ℝ) < Real.log (m * d : ℝ) + (L : ℝ) * Real.log 2 := by
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hx0R : (0 : ℝ) < (x0 : ℝ) := by exact_mod_cast hx0_pos
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have h := gen_mcycle_min_lt_two_pow hc hx0_pos hmin
    have hlog := Real.log_lt_log hx0R h
    rw [Real.log_mul (by positivity) (pow_ne_zero L (by norm_num : (2 : ℝ) ≠ 0)),
      Real.log_pow] at hlog
    exact hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcomb : (L : ℝ) * Real.log 2 + Real.log (x0 : ℝ) - Real.log (d : ℝ) ≤
      (1 + ε) * (Real.log (6 * (d : ℝ)) + Real.log (x0 : ℝ)) + C := by
    have := mul_le_mul_of_nonneg_left hrad_ub (by linarith : (0 : ℝ) ≤ 1 + ε)
    linarith
  have hcomb2 : (L : ℝ) * Real.log 2 - Real.log (d : ℝ) ≤
      ε * Real.log (x0 : ℝ) + (1 + ε) * Real.log (6 * (d : ℝ)) + C := by linarith
  have hεx : ε * Real.log (x0 : ℝ) <
      ε * (Real.log (m * d : ℝ) + (L : ℝ) * Real.log 2) :=
    mul_lt_mul_of_pos_left hx0_ub hε_lo
  rw [lt_div_iff₀ (mul_pos (by linarith) hlog2)]
  linarith

/-- Baker-combined length bound for any generalized `3x+d` `m`-cycle in generic position,
valid for **every** `ε > 0`:
`L * log 2 < ε * D * log L + ε * log (m * d / C_B) + (1 + ε) * log (6 * d) + log d + C`. -/
theorem gen_mcycle_len_bound_of_sharp_higher_abc_and_baker
    {d m D : ℕ} {ε C C_B : ℝ}
    {P : MvPolynomial (Fin (2 * m + 1)) ℚ}
    (hε : 0 < ε) (hCB : 0 < C_B)
    (hsharp : SharpHigherABCAt (2 * m + 1) ε P C)
    (hbaker : BakerLog23Bound C_B D)
    {x r s : Fin m → ℕ} (hc : IsGenMCycle d m x r s)
    (hK2 : 2 ≤ mCycleOddSteps r)
    (hmin : ∀ i, x ⟨0, hc.hm⟩ ≤ x i)
    (hgeneric : MvPolynomial.aeval
      ((fun i => (genMCycleTuple d m hc.hm x r s i : ℚ)) ∘ Fin.castSucc) P ≠ 0) :
    (mCycleLen r s : ℝ) * Real.log 2 <
      ε * (D : ℝ) * Real.log (mCycleLen r s : ℝ) +
      ε * Real.log ((m * d : ℝ) / C_B) +
      (1 + ε) * Real.log (6 * d : ℝ) + Real.log (d : ℝ) + C := by
  set a : Fin (2 * m + 2) → ℤ := genMCycleTuple d m hc.hm x r s
  set aq : Fin (2 * m + 2) → ℚ := fun i => (a i : ℚ)
  set x0 := x ⟨0, hc.hm⟩
  set K := mCycleOddSteps r
  set L := mCycleLen r s
  have hd_pos : 1 ≤ d := by have := hc.hd; omega
  have hx0_pos : 1 ≤ x0 := hc.hx ⟨0, hc.hm⟩
  have hsum : ∑ i, aq i = 0 := by
    change ∑ i, (a i : ℚ) = 0
    exact_mod_cast genMCycleTuple_sum_eq_zero hc
  have hne : ∀ i, aq i ≠ 0 := fun i => by
    change (a i : ℚ) ≠ 0
    exact_mod_cast genMCycleTuple_ne_zero hc i
  have hmain := hsharp aq hsum hne hgeneric
  have h0_val : (a ⟨0, by omega⟩).natAbs = 2 ^ L * x0 := by
    simp only [a, genMCycleTuple, ↓reduceIte, L, x0]
    exact Int.natAbs_natCast _
  have hht_ge := oaiTupleHeight_int_ge a (genMCycleTuple_ne_zero hc) ⟨0, by omega⟩
  have hg_dvd : (Finset.univ.gcd a).natAbs ∣ d := genMCycleTuple_gcd_dvd hc
  have hg_pos : 1 ≤ (Finset.univ.gcd a).natAbs := by
    by_contra h0
    have hgcd0 := Int.natAbs_eq_zero.mp (by omega : (Finset.univ.gcd a).natAbs = 0)
    exact genMCycleTuple_ne_zero hc ⟨0, by omega⟩
      ((Finset.gcd_eq_zero_iff.mp hgcd0) ⟨0, by omega⟩ (Finset.mem_univ _))
  have hg_le : ((Finset.univ.gcd a).natAbs : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hd_pos hg_dvd
  have hht_lb : (L : ℝ) * Real.log 2 + Real.log (x0 : ℝ) - Real.log (d : ℝ) ≤
      oaiTupleHeight aq := by
    have hdiv_ge : (2 ^ L * x0 : ℝ) / (d : ℝ) ≤
        ((a ⟨0, by omega⟩).natAbs : ℝ) / ((Finset.univ.gcd a).natAbs : ℝ) := by
      rw [h0_val]; push_cast
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hg_le
    have hlog_le := Real.log_le_log (by positivity) hdiv_ge
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_le
    linarith
  have hrad_ub : oaiRadical aq ≤ Real.log (6 * (d : ℝ)) + Real.log (x0 : ℝ) := by
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hx0R : (0 : ℝ) < (x0 : ℝ) := by exact_mod_cast hx0_pos
    have h1 := oaiRadical_int_le_log_rad a (genMCycleTuple_ne_zero hc)
      (M := 6 * d * x0) (Nat.mul_pos (Nat.mul_pos (by decide) hd_pos) hx0_pos)
      (fun i p hp hdvd => genMCycleTuple_prime_dvd hc i hp hdvd)
    have h2 : (abcRadical (6 * d * x0) : ℝ) ≤ (6 * d * x0 : ℝ) := by
      exact_mod_cast abcRadical_le_self
        (Nat.mul_pos (Nat.mul_pos (by decide) hd_pos) hx0_pos)
    have h3 := Real.log_le_log (by exact_mod_cast abcRadical_pos (n := 6 * d * x0)) h2
    rw [Real.log_mul (by positivity) (by positivity)] at h3
    linarith
  have hx0_baker : (x0 : ℝ) < (m * d : ℝ) * (K : ℝ) ^ D / C_B :=
    gen_mcycle_min_lt_baker_poly hc hCB hbaker hK2 hx0_pos hmin
  have hm_pos : 1 ≤ m := hc.hm
  have hK_le_L : (K : ℝ) ≤ (L : ℝ) := by
    have hnat : K ≤ L := by
      change ∑ i : Fin m, r i ≤ ∑ i : Fin m, (r i + s i)
      exact Finset.sum_le_sum fun i _ => Nat.le_add_right (r i) (s i)
    exact_mod_cast hnat
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  have hL_pos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le hK_pos hK_le_L
  have hlogx :
      Real.log (x0 : ℝ) < Real.log ((m * d : ℝ) / C_B) + (D : ℝ) * Real.log (L : ℝ) := by
    have h1 : (x0 : ℝ) < ((m * d : ℝ) / C_B) * (L : ℝ) ^ D := by
      have hpow : (K : ℝ) ^ D ≤ (L : ℝ) ^ D := pow_le_pow_left₀ hK_pos.le hK_le_L D
      have hmul : (m * d : ℝ) / C_B * (K : ℝ) ^ D ≤ (m * d : ℝ) / C_B * (L : ℝ) ^ D :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      have heq :
          (m * d : ℝ) * (K : ℝ) ^ D / C_B = (m * d : ℝ) / C_B * (K : ℝ) ^ D := by ring
      linarith
    have hlog := Real.log_lt_log (by positivity) h1
    rw [Real.log_mul (by positivity) (pow_ne_zero D hL_pos.ne'), Real.log_pow] at hlog
    exact hlog
  have hcomb : (L : ℝ) * Real.log 2 - Real.log (d : ℝ) ≤
      ε * Real.log (x0 : ℝ) + (1 + ε) * Real.log (6 * (d : ℝ)) + C := by
    have := mul_le_mul_of_nonneg_left hrad_ub (by linarith : (0 : ℝ) ≤ 1 + ε)
    linarith
  have hεx := mul_lt_mul_of_pos_left hlogx hε
  linarith

/-- Main conditional finiteness theorem from verbatim `SharpHigherABCHyp`:
for every `m ≥ 1` and odd `d ≥ 1`, there exists a nonzero homogeneous exceptional polynomial
`P : MvPolynomial (Fin (2*m+1)) ℚ` and a finite bound `Lmax : ℝ` such that every generalized
`3x+d` `m`-cycle in generic position (`P(a) ≠ 0`) has total compressed length `L < Lmax`. -/
theorem gen_mcycle_generic_bounded_of_oai_sharp_higher_abc (hhyp : SharpHigherABCHyp)
    {d m : ℕ} (hm : 1 ≤ m) :
    ∃ P : MvPolynomial (Fin (2 * m + 1)) ℚ,
      P ≠ 0 ∧ P.IsHomogeneous P.totalDegree ∧
      ∃ Lmax : ℝ, ∀ (x r s : Fin m → ℕ) (hc : IsGenMCycle d m x r s),
        (∀ i, x ⟨0, hc.hm⟩ ≤ x i) →
        MvPolynomial.aeval
          ((fun i => (genMCycleTuple d m hc.hm x r s i : ℚ)) ∘ Fin.castSucc) P ≠ 0 →
          (mCycleLen r s : ℝ) < Lmax := by
  obtain ⟨P, hPne, hPhom, _, C, hsharp⟩ :=
    sharpHigherABCAt_of_hyp hhyp (n := 2 * m + 1) (by omega) (ε := 1 / 2) (by norm_num)
  refine ⟨P, hPne, hPhom,
    ((1 / 2 : ℝ) * Real.log (m * d : ℝ) + (1 + 1 / 2) * Real.log (6 * d : ℝ) +
      Real.log (d : ℝ) + C) / ((1 - 1 / 2) * Real.log 2), ?_⟩
  intro x r s hc hmin hgeneric
  exact gen_mcycle_len_bound_of_sharp_higher_abc (by norm_num) (by norm_num) hsharp hc hmin hgeneric

/-- Direct specialization to standard Collatz (`3x+1`) `m`-cycles (`IsMCycle`). -/
theorem collatz_mcycle_generic_bounded_of_oai_sharp_higher_abc (hhyp : SharpHigherABCHyp)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ P : MvPolynomial (Fin (2 * m + 1)) ℚ,
      P ≠ 0 ∧ P.IsHomogeneous P.totalDegree ∧
      ∃ Lmax : ℝ, ∀ (x r s : Fin m → ℕ) (hc : IsMCycle m x r s),
        (∀ i, x ⟨0, hc.hm⟩ ≤ x i) →
        MvPolynomial.aeval
          ((fun i => (genMCycleTuple 1 m hc.hm x r s i : ℚ)) ∘ Fin.castSucc) P ≠ 0 →
          (mCycleLen r s : ℝ) < Lmax := by
  obtain ⟨P, hPne, hPhom, Lmax, hbound⟩ :=
    gen_mcycle_generic_bounded_of_oai_sharp_higher_abc hhyp (d := 1) hm
  refine ⟨P, hPne, hPhom, Lmax, ?_⟩
  intro x r s hc hmin hgeneric
  exact hbound x r s (isGenMCycle_one_iff.mpr hc) hmin hgeneric

end CollatzLab
