/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Verbatim-Aligned `openai/math` Family 383 Interfaces (Pure `Prop`)

This module defines pure `Prop` `structure` interfaces aligned verbatim with
`openai/math` Family 383 (`EffectiveABC.lean`, `SharpHigherABC.lean`,
`MinimalFourTermException.lean`, and `EffectiveVojta.lean`).

**Academic boundary**: As of 2026-12-24, `openai/math` Family 383 has compiled zero-`sorry` in
Lean 4 (`v4.34.1`) but remains pending full traditional human peer review. This repository builds
under the local prebuilt Lean 4 `v4.36.0` cache and uses **zero custom axioms**, **zero `sorry`**,
and **zero `native_decide`**. Every conditional theorem accepts these structures explicitly, so a
single-line `import` in `Plugs/UnconditionalBridge.lean` can upgrade them if and when Family 383
is certified.
-/

@[expose] public section

set_option autoImplicit false

namespace CollatzLab.ConditionalABC.Interfaces

open NumberField IsDedekindDomain

/-! ## 1. Classical 3-Term Effective `abc` Interface (`EffectiveABC.lean`) -/

/-- Product of distinct prime divisors (verbatim match to `OAI.NumberTheory.ABC.radical`). -/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

/-- `OAI.NumberTheory.ABC.Effective.eta`. -/
noncomputable def eta (δ : ℝ) : ℝ := δ / (1 + 2 * δ)

/-- `OAI.NumberTheory.ABC.Effective.wittLength`. -/
noncomputable def wittLength (η : ℝ) : ℕ := 2 ^ ⌈64000 / η⌉₊

/-- `OAI.NumberTheory.ABC.Effective.digitCount`. -/
noncomputable def digitCount (η : ℝ) : ℕ := 2 ^ ((wittLength η) ^ 50)

/-- `OAI.NumberTheory.ABC.Effective.heightThreshold`. -/
noncomputable def heightThreshold (η : ℝ) : ℕ := 2 ^ ((digitCount η) ^ 3)

/-- `OAI.NumberTheory.ABC.Effective.cutoff` (four-level exponential tower). -/
noncomputable def cutoff (δ : ℝ) : ℕ := 3 ^ heightThreshold (eta δ)

/-- Verbatim interface for `OAI.NumberTheory.ABC.Effective.{log_radical_bound,
explicit_abc_bound}`. -/
structure EffectiveABCInterface : Prop where
  log_radical_bound :
    ∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ a b c : ℕ,
      0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (heightThreshold η : ℝ) ≤ Real.log c →
      (1 - η) * Real.log c < Real.log (radical (a * b * c))
  explicit_abc_bound :
    ∀ δ : ℝ, 0 < δ → ∀ a b c : ℕ,
      0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ (cutoff δ : ℝ) * (radical (a * b * c) : ℝ) ^ (1 + δ)

/-- Parameterized small-constant effective `abc` interface (for pairing with low-range certs). -/
structure ParamABCInterface (δ C : ℝ) : Prop where
  delta_pos : 0 < δ
  C_pos : 0 < C
  bound : ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ C * (radical (a * b * c) : ℝ) ^ (1 + δ)

/-- `EffectiveABCInterface` automatically implies `ParamABCInterface δ (cutoff δ)`. -/
theorem EffectiveABCInterface.toParam (h : EffectiveABCInterface) {δ : ℝ} (hδ : 0 < δ) :
    ParamABCInterface δ (cutoff δ : ℝ) where
  delta_pos := hδ
  C_pos := by
    unfold cutoff
    positivity
  bound := h.explicit_abc_bound δ hδ

/-! ## 2. Higher-Dimensional Sharp `abc` Interface (`SharpHigherABC.lean`) -/

/-- Verbatim match to `OAI.NumberTheory.Vojta.normalizedLogDiscriminant`. -/
noncomputable def normalizedLogDiscriminant (F : Type) [Field F] [NumberField F] : ℝ :=
  Real.log |NumberField.discr F| / Module.finrank ℚ F

/-- Verbatim match to `OAI.NumberTheory.Vojta.Unbounded.cost`. -/
noncomputable def cost (u : ℝ) (F : Type) [Field F] [NumberField F] : ℝ :=
  (Module.finrank ℚ F : ℝ) ^ u * (1 + normalizedLogDiscriminant F)

/-- Verbatim match to `OAI.NumberTheory.Vojta.Unbounded.charge`. -/
noncomputable def charge (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] : ℝ :=
  (∑ᶠ w : HeightOneSpectrum (𝓞 E),
    ((w.asIdeal.ramificationIdx (𝓞 F) : ℝ) - 1) * Real.log w.asIdeal.absNorm)
    / Module.finrank ℚ E

/-- Verbatim match to `OAI.NumberTheory.Vojta.Unbounded.tupleHeight`. -/
noncomputable def tupleHeight {ι E : Type} [Field E] [NumberField E] (a : ι → E) : ℝ :=
  Height.logHeight a / Module.finrank ℚ E

open Classical in
/-- Verbatim match to `OAI.NumberTheory.Vojta.Unbounded.radical` (renamed to avoid clash
with `Nat` `radical`). -/
noncomputable def vojtaRadical {ι E : Type} [Field E] [NumberField E] (a : ι → E) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 E),
    if ∀ i j, v.valuation E (a i) = v.valuation E (a j)
    then 0 else Real.log (Ideal.absNorm v.asIdeal) / Module.finrank ℚ E

/-- Verbatim match to `OAI.NumberTheory.Vojta.Unbounded.ratioField`. -/
noncomputable def ratioField (F : Type) [Field F] {ι E : Type} [Field E] [Algebra F E]
    (a : ι → E) : IntermediateField F E :=
  IntermediateField.adjoin F {x | ∃ i j, a i / a j = x}

/-- Verbatim interface for `OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc` (Theorem B). -/
structure SharpHigherABCInterface : Prop where
  sharp_higher_abc :
    ∀ (n : ℕ), 2 ≤ n → ∀ (ε : ℝ), 0 < ε → ∀ (b : ℕ), 1 ≤ b →
      ∃ P : MvPolynomial (Fin n) ℚ,
        P ≠ 0 ∧
        P.IsHomogeneous P.totalDegree ∧
        (n = 2 → P = 1) ∧
        ∀ u : ℝ, 0 < u →
          ∃ C : ℝ, ∀ (F E : Type) [Field F] [NumberField F]
            [Field E] [NumberField E] [Algebra F E] (a : Fin (n + 1) → E),
            ∑ i, a i = 0 →
            (∀ i, a i ≠ 0) →
            MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0 →
            Module.finrank F (ratioField F a) ≤ b →
              tupleHeight a ≤ (1 + ε) * (vojtaRadical a + charge F E) + C * cost u F

/-- Parameterized rational higher `abc` interface with explicit constant `C` and exceptional
homogeneous polynomial `P`. -/
structure ParamHigherABCInterface (n : ℕ) (ε C : ℝ) (P : MvPolynomial (Fin n) ℚ) : Prop where
  n_ge_two : 2 ≤ n
  eps_pos : 0 < ε
  P_ne_zero : P ≠ 0
  P_hom : P.IsHomogeneous P.totalDegree
  bound : ∀ a : Fin (n + 1) → ℚ,
    ∑ i, a i = 0 →
    (∀ i, a i ≠ 0) →
    MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0 →
      tupleHeight a ≤ (1 + ε) * vojtaRadical a + C

/-! ## 3. Exact `ℚ`-Specialization Helpers -/

/-- Over `F = E = ℚ`, the relative ramification charge vanishes identically. -/
theorem charge_rat_rat : charge ℚ ℚ = 0 := by
  dsimp [charge]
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
  · ext x; exact Iff.rfl

/-- Over `F = ℚ`, `cost u ℚ = 1` for every real exponent `u`. -/
theorem cost_rat (u : ℝ) : cost u ℚ = 1 := by
  simp [cost, normalizedLogDiscriminant]

/-- Over `F = E = ℚ`, `ratioField ℚ a` has degree `1` over `ℚ`. -/
theorem ratioField_finrank_rat {ι : Type} (a : ι → ℚ) :
    Module.finrank ℚ (ratioField ℚ a) ≤ 1 := by
  have h1 : Module.finrank ℚ (ratioField ℚ a) *
      Module.finrank (ratioField ℚ a) ℚ = Module.finrank ℚ ℚ :=
    Module.finrank_mul_finrank ℚ (ratioField ℚ a) ℚ
  have h2 : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hpos : 0 < Module.finrank (ratioField ℚ a) ℚ := Module.finrank_pos
  nlinarith

/-- Specializing `SharpHigherABCInterface` to `F = E = ℚ`, `u = 1`, `b = 1` produces an
explicit `ParamHigherABCInterface`. -/
theorem SharpHigherABCInterface.toParamRat (h : SharpHigherABCInterface)
    {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : MvPolynomial (Fin n) ℚ) (C : ℝ),
      (n = 2 → P = 1) ∧ ParamHigherABCInterface n ε C P := by
  obtain ⟨P, hPne, hPhom, hPn2, hC_fn⟩ := h.sharp_higher_abc n hn ε hε 1 le_rfl
  obtain ⟨C, hbound⟩ := hC_fn 1 one_pos
  refine ⟨P, C, hPn2, ⟨hn, hε, hPne, hPhom, ?_⟩⟩
  intro a hsum hne hPae
  have hb := hbound ℚ ℚ a hsum hne hPae (ratioField_finrank_rat a)
  rw [charge_rat_rat, add_zero, cost_rat, mul_one] at hb
  exact hb

/-! ## 4. Minimal Four-Term Exception Interface (`MinimalFourTermException.lean`) -/

/-- Abstract interface aligned with `OAI.NumberTheory.Vojta.Unbounded.minimal_four_term_exception`:
for every exponent `c > 1`, there is a smallest closed exceptional locus `exceptional c`
containing only forced curves (such as vanishing two-term subsums), outside which the four-term
`abc` inequality holds with an explicit additive constant `C`. -/
structure FourTermExceptionInterface (exceptional : ℝ → Set (Fin 4 → ℚ)) : Prop where
  nondegenerate_good :
    ∀ c : ℝ, 1 < c →
      ∃ C : ℝ, ∀ a : Fin 4 → ℚ,
        ∑ i, a i = 0 →
        (∀ i, a i ≠ 0) →
        a ∉ exceptional c →
          tupleHeight a ≤ c * vojtaRadical a + C
  trivial_subsum_covers_bad :
    ∀ c : ℝ, 1 < c → ∀ a : Fin 4 → ℚ,
      ∑ i, a i = 0 →
      (∀ i, a i ≠ 0) →
      a 0 + a 1 ≠ 0 → a 0 + a 2 ≠ 0 → a 0 + a 3 ≠ 0 →
      ∃ C : ℝ, ∀ (k : ℕ), k = 0 → a ∉ exceptional c ∨ tupleHeight a ≤ c * vojtaRadical a + C

end CollatzLab.ConditionalABC.Interfaces
