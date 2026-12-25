/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import CollatzLab.ConditionalABC.Interfaces.Family383
public import CollatzLab.ConditionalABC.Core.CycleEquation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Radical Upper Bounds and Projective Height Lower Bounds for `qx + d` `m`-Cycles

This module establishes:
1. Elementary multiplicativity and power bounds for `Interfaces.radical`:
   `radical_pos`, `radical_le_self`, `radical_mul_le`, `radical_pow_le`,
   `radical_two_q_mul_le`.
2. Prime-support bound for every entry of `qxMCycleTuple`: all prime divisors divide
   `2 * q * (q - 2) * d * x 0`.
3. Exact `ℚ`-bridge bounds matching `openai/math` Family 383's `tupleHeight` and
   `vojtaRadical`:
   * `vojtaRadical_int_le_log_radical`
   * `vojtaRadical_qxMCycleTuple_le`
   * `qx_mcycle_coprime_x0_q`
   * `tupleHeight_qxMCycleTuple_ge`: `L * log 2 + log x₀ - log d ≤ tupleHeight a`.
-/

@[expose] public section

set_option autoImplicit false

namespace CollatzLab.ConditionalABC.Core

open CollatzLab.ConditionalABC.Interfaces
open NumberField IsDedekindDomain

/-! ## 1. Elementary Properties of `Interfaces.radical` -/

/-- `radical n ≥ 1` for every `n : ℕ`. -/
theorem radical_pos (n : ℕ) : 1 ≤ radical n := by
  unfold radical
  exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).ne_zero)

/-- `radical n ≤ n` for every `n ≥ 1`. -/
theorem radical_le_self {n : ℕ} (hn : 1 ≤ n) : radical n ≤ n := by
  unfold radical
  have hdvd : n.primeFactors.prod id ∣ n := Nat.prod_primeFactors_dvd n
  exact Nat.le_of_dvd (by omega) hdvd

/-- `radical (a * b) ≤ radical a * radical b` for all positive `a, b`. -/
theorem radical_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    radical (a * b) ≤ radical a * radical b := by
  unfold radical
  rw [Nat.primeFactors_mul ha hb]
  have hsub : a.primeFactors ∪ b.primeFactors =
      a.primeFactors ∪ (b.primeFactors \ a.primeFactors) := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  rw [hsub, Finset.prod_union Finset.disjoint_sdiff]
  have hle : (b.primeFactors \ a.primeFactors).prod id ≤ b.primeFactors.prod id :=
    Finset.prod_le_prod_of_subset_of_one_le Finset.sdiff_subset
      fun p hp _ => (Nat.prime_of_mem_primeFactors hp).pos
  exact Nat.mul_le_mul_left _ hle

/-- `radical (a ^ k) ≤ radical a` for all `a, k : ℕ`. -/
theorem radical_pow_le (a k : ℕ) : radical (a ^ k) ≤ radical a := by
  unfold radical
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [pow_zero, Nat.primeFactors_one, Finset.prod_empty]
    exact radical_pos a
  · rw [Nat.primeFactors_pow a hk]

/-- `radical (q ^ N * Δ * 2 ^ L) ≤ 2 * q * Δ` for odd `q ≥ 3`, `Δ ≥ 1`, any `N, L`. -/
theorem radical_q_two_mul_le {q : ℕ} (hq : 1 ≤ q) (N L : ℕ) {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    radical (q ^ N * Δ * 2 ^ L) ≤ 2 * q * Δ := by
  have hq0 : q ≠ 0 := by omega
  have hΔ0 : Δ ≠ 0 := by omega
  calc
    radical (q ^ N * Δ * 2 ^ L)
      ≤ radical (q ^ N * Δ) * radical (2 ^ L) :=
        radical_mul_le (Nat.mul_ne_zero (pow_ne_zero N hq0) hΔ0) (pow_ne_zero L (by decide))
    _ ≤ (radical (q ^ N) * radical Δ) * radical (2 ^ L) :=
        Nat.mul_le_mul_right _ (radical_mul_le (pow_ne_zero N hq0) hΔ0)
    _ ≤ (radical q * radical Δ) * radical 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (radical_pow_le q N)) (radical_pow_le 2 L)
    _ ≤ (q * Δ) * 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (radical_le_self hq) (radical_le_self hΔ))
          (radical_le_self (by decide))
    _ = 2 * q * Δ := by ring

/-! ## 2. Arithmetic Coprimality and Prime Support of `qxMCycleTuple` -/

/-- For every `qx + d` `m`-cycle (with `gcd(q, d) = 1` and odd `q ≥ 3`), `x 0` is coprime to `q`. -/
theorem qx_mcycle_coprime_x0_q {q d m : ℕ} {x ks bs : Fin m → ℕ}
    (hc : IsQxMCycle q d m x ks bs) :
    Nat.Coprime (x ⟨0, hc.hm⟩) q := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  have hpos : 0 < Nat.gcd (x ⟨0, hc.hm⟩) q := Nat.gcd_pos_of_pos_right _ (by have := hc.hq3; omega)
  have hge2 : Nat.gcd (x ⟨0, hc.hm⟩) q ≠ 1 := hne
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hge2
  have hpx : p ∣ x ⟨0, hc.hm⟩ := hpg.trans (Nat.gcd_dvd_left _ _)
  have hpq : p ∣ q := hpg.trans (Nat.gcd_dvd_right _ _)
  have hpd_not : ¬ p ∣ d := by
    intro hpd
    have hg := Nat.dvd_gcd hpq hpd
    rw [hc.hcop.gcd_eq_one] at hg
    exact hp.not_dvd_one hg
  have hp2_not : ¬ p ∣ 2 := by
    intro hp2
    have hpeq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    subst hpeq
    have := hc.hq_odd
    omega
  have heq := qx_mcycle_eq hc
  have hplhs : (p : ℤ) ∣
      ((q - 2) * (2 ^ qxMCycleL ks bs - q ^ qxMCycleN ks) * x ⟨0, hc.hm⟩ : ℤ) := by
    rcases hpx with ⟨c, hc_eq⟩
    exact ⟨(q - 2) * (2 ^ qxMCycleL ks bs - q ^ qxMCycleN ks) * c, by rw [hc_eq]; push_cast; ring⟩
  rw [heq] at hplhs
  let last : Fin m := ⟨m - 1, by have := hc.hm; omega⟩
  have hAlast : qxMCycleA ks last = 0 := by
    unfold qxMCycleA
    rw [show Finset.univ.filter (fun t : Fin m => last.val < t.val) = ∅ by
      ext t; simp [last]; omega]
    simp
  have hp_other : ∀ j : Fin m, j ≠ last →
      (p : ℤ) ∣ (d * q ^ (qxMCycleA ks j) * 2 ^ (qxMCycleB ks bs j) *
        ((q : ℤ) ^ (ks j) - (2 : ℤ) ^ (ks j))) := by
    intro j hj
    have hlt : j.val < m - 1 := by
      have := j.isLt
      have : j.val ≠ m - 1 := fun h => hj (by ext; exact h)
      omega
    have hApos : 1 ≤ qxMCycleA ks j := by
      have hmem : last ∈ Finset.univ.filter (fun t : Fin m => j.val < t.val) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, last]; exact hlt
      have hle : ks last ≤ qxMCycleA ks j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      exact le_trans (hc.hk last) hle
    have hpqA : (p : ℤ) ∣ (q : ℤ) ^ (qxMCycleA ks j) :=
      dvd_pow (Int.natCast_dvd_natCast.mpr hpq) (by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpqA _) _) _
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j : Fin m => (d * q ^ (qxMCycleA ks j) * 2 ^ (qxMCycleB ks bs j) *
      ((q : ℤ) ^ (ks j) - (2 : ℤ) ^ (ks j)))) (Finset.mem_univ last)
  rw [← hsplit] at hplhs
  have hp_rest : (p : ℤ) ∣ ∑ j ∈ Finset.univ.erase last,
      (d * q ^ (qxMCycleA ks j) * 2 ^ (qxMCycleB ks bs j) *
        ((q : ℤ) ^ (ks j) - (2 : ℤ) ^ (ks j))) :=
    Finset.dvd_sum fun j hj => hp_other j (Finset.ne_of_mem_erase hj)
  have hp_last : (p : ℤ) ∣ (d * q ^ (qxMCycleA ks last) * 2 ^ (qxMCycleB ks bs last) *
      ((q : ℤ) ^ (ks last) - (2 : ℤ) ^ (ks last))) :=
    (dvd_add_left hp_rest).mp hplhs
  rw [hAlast, pow_zero, mul_one] at hp_last
  have hp_last' : (p : ℤ) ∣
      (d : ℤ) * (2 : ℤ) ^ (qxMCycleB ks bs last) * (q : ℤ) ^ (ks last) -
      (d : ℤ) * (2 : ℤ) ^ (qxMCycleB ks bs last + ks last) := by
    convert hp_last using 1; rw [pow_add]; ring
  have hp_qterm : (p : ℤ) ∣
      (d : ℤ) * (2 : ℤ) ^ (qxMCycleB ks bs last) * (q : ℤ) ^ (ks last) :=
    dvd_mul_of_dvd_right
      (dvd_pow (Int.natCast_dvd_natCast.mpr hpq) (by have := hc.hk last; omega)) _
  have hp_2term : (p : ℤ) ∣ (d : ℤ) * (2 : ℤ) ^ (qxMCycleB ks bs last + ks last) :=
    (dvd_sub_right hp_qterm).mp hp_last'
  have hnat : p ∣ d * 2 ^ (qxMCycleB ks bs last + ks last) := by
    exact_mod_cast hp_2term
  rcases hp.dvd_mul.mp hnat with hpd | hp2p
  · exact hpd_not hpd
  · exact hp2_not (hp.dvd_of_dvd_pow hp2p)

/-- Every prime dividing any entry of `qxMCycleTuple` divides `2 * q * (q - 2) * d * x 0`. -/
theorem qxMCycleTuple_prime_dvd {q d m : ℕ} {x ks bs : Fin m → ℕ}
    (hc : IsQxMCycle q d m x ks bs) (i : Fin (2 * m + 2)) {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ (qxMCycleTuple q d m hc.hm x ks bs i).natAbs) :
    p ∣ 2 * q * (q - 2) * d * x ⟨0, hc.hm⟩ := by
  have h2 : (2 : ℕ) ∣ 2 * q * (q - 2) * d * x ⟨0, hc.hm⟩ :=
    ⟨q * (q - 2) * d * x ⟨0, hc.hm⟩, by ring⟩
  have hq : q ∣ 2 * q * (q - 2) * d * x ⟨0, hc.hm⟩ :=
    ⟨2 * (q - 2) * d * x ⟨0, hc.hm⟩, by ring⟩
  have hqm2 : (q - 2) ∣ 2 * q * (q - 2) * d * x ⟨0, hc.hm⟩ :=
    ⟨2 * q * d * x ⟨0, hc.hm⟩, by ring⟩
  have hd : d ∣ 2 * q * (q - 2) * d * x ⟨0, hc.hm⟩ :=
    ⟨2 * q * (q - 2) * x ⟨0, hc.hm⟩, by ring⟩
  have hx : x ⟨0, hc.hm⟩ ∣ 2 * q * (q - 2) * d * x ⟨0, hc.hm⟩ :=
    ⟨2 * q * (q - 2) * d, by ring⟩
  unfold qxMCycleTuple at hdvd
  split_ifs at hdvd with h0 h1 h2_lt
  · rw [Int.natAbs_natCast] at hdvd
    rcases hp.dvd_mul.mp hdvd with h12 | hpx
    · rcases hp.dvd_mul.mp h12 with hpqm2 | hp2
      · exact hpqm2.trans hqm2
      · exact (hp.dvd_of_dvd_pow hp2).trans h2
    · exact hpx.trans hx
  · rw [Int.natAbs_neg, Int.natAbs_natCast] at hdvd
    rcases hp.dvd_mul.mp hdvd with h12 | hpx
    · rcases hp.dvd_mul.mp h12 with hpqm2 | hpq
      · exact hpqm2.trans hqm2
      · exact (hp.dvd_of_dvd_pow hpq).trans hq
    · exact hpx.trans hx
  · rw [Int.natAbs_neg, Int.natAbs_natCast] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpdq | hp2
    · rcases hp.dvd_mul.mp hpdq with hpd | hpq
      · exact hpd.trans hd
      · exact (hp.dvd_of_dvd_pow hpq).trans hq
    · exact (hp.dvd_of_dvd_pow hp2).trans h2
  · rw [Int.natAbs_natCast] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpdq | hp2
    · rcases hp.dvd_mul.mp hpdq with hpd | hpq
      · exact hpd.trans hd
      · exact (hp.dvd_of_dvd_pow hpq).trans hq
    · exact (hp.dvd_of_dvd_pow hp2).trans h2

/-! ## 3. Exact `ℚ` Bridges for `tupleHeight` and `vojtaRadical` -/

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
      have h1 : I.map e.symm.toRingHom = v.asIdeal := by simp [I, Ideal.map_map]
      rw [← h1, hp0, Ideal.map_span]; simp
    rw [hv_eq, Ideal.absNorm_span_singleton]
    have hsm : e.symm p0 = (p0 : 𝓞 ℚ) := by apply RingOfIntegers.ext; simp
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
    · rw [h]; exact Ideal.span_singleton_neg p2
  have hv_eq : v1.asIdeal = v2.asIdeal := by
    have h1 : I1.map e.symm.toRingHom = v1.asIdeal := by simp [I1, Ideal.map_map]
    have h2 : I2.map e.symm.toRingHom = v2.asIdeal := by simp [I2, Ideal.map_map]
    rw [← h1, ← h2, hI_eq]
  exact HeightOneSpectrum.ext hv_eq

/-- For a nonzero integer tuple whose prime divisors all divide `M ≥ 1`,
`vojtaRadical (fun j => (a j : ℚ)) ≤ log (radical M)`. -/
theorem vojtaRadical_int_le_log_radical {k : ℕ} (a : Fin k → ℤ)
    (_hne : ∀ i, a i ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    (hsupp : ∀ i : Fin k, ∀ p : ℕ, p.Prime → p ∣ (a i).natAbs → p ∣ M) :
    vojtaRadical (fun j => (a j : ℚ)) ≤ Real.log (radical M) := by
  classical
  have hfin : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  let f : HeightOneSpectrum (𝓞 ℚ) → ℝ := fun v =>
    if ∀ i j, v.valuation ℚ (a i : ℚ) = v.valuation ℚ (a j : ℚ)
    then 0 else Real.log (Ideal.absNorm v.asIdeal) / Module.finrank ℚ ℚ
  have heq_f : vojtaRadical (fun j => (a j : ℚ)) = ∑ᶠ v, f v := by
    unfold vojtaRadical
    refine finsum_congr fun v => ?_
    dsimp [f]
    by_cases h : ∀ i j, v.valuation ℚ (a i : ℚ) = v.valuation ℚ (a j : ℚ) <;> simp [h]
  rw [heq_f]
  let S : Set (HeightOneSpectrum (𝓞 ℚ)) := {v | Ideal.absNorm v.asIdeal ∈ M.primeFactors}
  have hS_fin : S.Finite := by
    refine Set.Finite.of_finite_image (f := fun v => Ideal.absNorm v.asIdeal) ?_
      (Set.injOn_of_injective rat_heightOne_absNorm_inj)
    exact M.primeFactors.finite_toSet.subset (by rintro _ ⟨v, hv, rfl⟩; exact hv)
  have hsupp_f : Function.support f ⊆ S := by
    intro v hv
    by_cases heq : ∀ i j, v.valuation ℚ (a i : ℚ) = v.valuation ℚ (a j : ℚ)
    · exact False.elim (hv (by dsimp [f]; rw [ite_eq_left heq]))
    · push Not at heq
      obtain ⟨i, j, hij⟩ := heq
      have hlt_one : ∃ t : Fin k, v.valuation ℚ (a t : ℚ) < 1 := by
        have hle : ∀ t : Fin k, v.valuation ℚ (a t : ℚ) ≤ 1 := fun t => by
          have hcoe : (a t : ℚ) = algebraMap (𝓞 ℚ) ℚ (Rat.ringOfIntegersEquiv.symm (a t)) :=
            (Rat.ringOfIntegersEquiv_symm_apply_coe (a t)).symm
          rw [hcoe]; exact v.valuation_le_one _
        rcases lt_or_eq_of_le (hle i) with hli | hei
        · exact ⟨i, hli⟩
        · rcases lt_or_eq_of_le (hle j) with hlj | hej
          · exact ⟨j, hlj⟩
          · exact False.elim (hij (hei.trans hej.symm))
      obtain ⟨t, ht⟩ := hlt_one
      have hmem : Rat.ringOfIntegersEquiv.symm (a t) ∈ v.asIdeal := by
        have hcoe : (a t : ℚ) = algebraMap (𝓞 ℚ) ℚ (Rat.ringOfIntegersEquiv.symm (a t)) :=
          (Rat.ringOfIntegersEquiv_symm_apply_coe (a t)).symm
        rw [hcoe] at ht
        exact (v.valuation_lt_one_iff_mem _).mp ht
      obtain ⟨hp, hdvd_fn⟩ := rat_heightOne_prime_and_mem_dvd v
      have hdvd_M : Ideal.absNorm v.asIdeal ∣ M := hsupp t _ hp (hdvd_fn (a t) hmem)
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
    · exact le_rfl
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
  have hlog_prod : ∑ p ∈ M.primeFactors, Real.log (p : ℝ) = Real.log (radical M) := by
    unfold radical
    rw [Nat.cast_prod, Real.log_prod]
    · simp
    · intro p hp; exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  linarith

/-- Lower bound on `tupleHeight` of a nonzero integer tuple in terms of any coordinate divided by
the global gcd. -/
theorem tupleHeight_int_ge {k : ℕ} (a : Fin k → ℤ) (hne : ∀ i, a i ≠ 0) (i : Fin k) :
    let g : ℕ := (Finset.univ.gcd a).natAbs
    Real.log ((a i).natAbs / (g : ℝ)) ≤ tupleHeight (fun j => (a j : ℚ)) := by
  intro g
  have hfin : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  unfold tupleHeight
  rw [hfin, Nat.cast_one, div_one]
  have : Nonempty (Fin k) := ⟨i⟩
  have hg_pos : 0 < g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    have hgcd0 : Finset.univ.gcd a = 0 := Int.natAbs_eq_zero.mp hg0
    exact hne i ((Finset.gcd_eq_zero_iff.mp hgcd0) i (Finset.mem_univ i))
  let b : Fin k → ℤ := fun j => a j / (g : ℤ)
  have hdvd : ∀ j : Fin k, (g : ℤ) ∣ a j := fun j =>
    Int.natCast_dvd.mpr (Int.natAbs_dvd_natAbs.mpr (Finset.gcd_dvd (Finset.mem_univ j)))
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
    have hgh_nat : g * h ∣ g := Int.natCast_dvd.mp (Finset.dvd_gcd fun j _ => hdiv_all j)
    have hh1 : h = 1 := Nat.dvd_one.mp
      ((Nat.mul_dvd_mul_iff_left hg_pos).mp (by simpa using hgh_nat))
    have hnorm : normalize (Finset.univ.gcd b) = Finset.univ.gcd b := Finset.normalize_gcd
    rcases Int.natAbs_eq_iff.mp hh1 with hp | hn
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
    field_simp; linarith
  have hbi_pos : (0 : ℝ) < (a i).natAbs / (g : ℝ) := by
    have ha_pos : (0 : ℝ) < ((a i).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr (hne i)
    have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
    positivity
  have hbi_cast : ((|b i| : ℤ) : ℝ) = ((b i).natAbs : ℝ) := by
    rw [Int.abs_eq_natAbs, Int.cast_natCast]
  have hle_R : (a i).natAbs / (g : ℝ) ≤ ((⨆ j : Fin k, |b j| : ℤ) : ℝ) := by
    rw [← hbi_eq, ← hbi_cast]; exact_mod_cast hbi_le
  exact Real.log_le_log hbi_pos hle_R

/-- Sharp radical upper bound for any `qx + d` `m`-cycle tuple:
`vojtaRadical a ≤ log (2 * q * (q - 2) * d * x 0)`. -/
theorem vojtaRadical_qxMCycleTuple_le {q d m : ℕ} {x ks bs : Fin m → ℕ}
    (hc : IsQxMCycle q d m x ks bs) :
    vojtaRadical (fun j => (qxMCycleTuple q d m hc.hm x ks bs j : ℚ)) ≤
      Real.log (2 * q * (q - 2) * d * x ⟨0, hc.hm⟩ : ℕ) := by
  have hM : 1 ≤ 2 * q * (q - 2) * d * x ⟨0, hc.hm⟩ := by
    have h1 := hc.hq3
    have h2 := hc.hd_odd
    have h3 := hc.hx ⟨0, hc.hm⟩
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega))
      (by omega)) (by omega)) h3
  have h1 := vojtaRadical_int_le_log_radical (qxMCycleTuple q d m hc.hm x ks bs)
    (qxMCycleTuple_ne_zero hc) hM (fun i p hp hd => qxMCycleTuple_prime_dvd hc i hp hd)
  have hrad_le : (radical (2 * q * (q - 2) * d * x ⟨0, hc.hm⟩) : ℝ) ≤
      ((2 * q * (q - 2) * d * x ⟨0, hc.hm⟩ : ℕ) : ℝ) := by
    exact_mod_cast radical_le_self hM
  have hrad_pos : (0 : ℝ) < (radical (2 * q * (q - 2) * d * x ⟨0, hc.hm⟩) : ℝ) := by
    exact_mod_cast radical_pos _
  exact le_trans h1 (Real.log_le_log hrad_pos hrad_le)

/-- Sharp projective height lower bound for any `qx + d` `m`-cycle tuple:
`L * log 2 + log (x 0) - log d ≤ tupleHeight a`. The `(q - 2)` factor cancels exactly because
`gcd(a 0, a 2) ∣ (q - 2) * d`. -/
theorem tupleHeight_qxMCycleTuple_ge {q d m : ℕ} {x ks bs : Fin m → ℕ}
    (hc : IsQxMCycle q d m x ks bs) :
    (qxMCycleL ks bs : ℝ) * Real.log 2 + Real.log (x ⟨0, hc.hm⟩ : ℝ) - Real.log (d : ℝ) ≤
      tupleHeight (fun j => (qxMCycleTuple q d m hc.hm x ks bs j : ℚ)) := by
  have hm := hc.hm
  let a := qxMCycleTuple q d m hm x ks bs
  let i0 : Fin (2 * m + 2) := ⟨0, by omega⟩
  let i2 : Fin (2 * m + 2) := ⟨2, by omega⟩
  have ha0 : (a i0).natAbs = (q - 2) * 2 ^ qxMCycleL ks bs * x ⟨0, hm⟩ := by
    simp only [a, i0, qxMCycleTuple, ↓reduceIte]
    exact_mod_cast Int.natAbs_natCast ((q - 2) * 2 ^ qxMCycleL ks bs * x ⟨0, hm⟩)
  have hA0_add : qxMCycleA ks ⟨0, hm⟩ + ks ⟨0, hm⟩ = qxMCycleN ks := by
    unfold qxMCycleA qxMCycleN
    have hsplit : Finset.univ = insert (⟨0, hm⟩ : Fin m)
        (Finset.univ.filter (fun t : Fin m => 0 < t.val)) := by
      ext t; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
        Fin.ext_iff, true_iff]; omega
    have hnot : (⟨0, hm⟩ : Fin m) ∉ Finset.univ.filter (fun t : Fin m => 0 < t.val) := by simp
    conv_rhs => rw [hsplit, Finset.sum_insert hnot]
    ring
  have hB0 : qxMCycleB ks bs ⟨0, hm⟩ = 0 := by simp [qxMCycleB]
  have ha2 : (a i2).natAbs = d * q ^ qxMCycleN ks := by
    have hlt : (2 : ℕ) < 2 + m := by omega
    simp only [a, i2, qxMCycleTuple, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      ↓reduceIte, hlt, ↓reduceDIte, Nat.sub_self, hB0, pow_zero, mul_one, Int.natAbs_neg]
    rw [show (⟨0, by omega⟩ : Fin m) = ⟨0, hm⟩ from rfl, hA0_add]
    exact Int.natAbs_natCast _
  set g : ℕ := (Finset.univ.gcd a).natAbs
  have hg_dvd0 : g ∣ (a i0).natAbs :=
    Int.natAbs_dvd_natAbs.mpr (Finset.gcd_dvd (Finset.mem_univ i0))
  have hg_dvd2 : g ∣ (a i2).natAbs :=
    Int.natAbs_dvd_natAbs.mpr (Finset.gcd_dvd (Finset.mem_univ i2))
  rw [ha0] at hg_dvd0
  rw [ha2] at hg_dvd2
  have hcop2q : Nat.Coprime 2 q := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
    exact (Nat.odd_iff.mpr hc.hq_odd).coprime_two_right
  have hcop_prod : Nat.Coprime (2 ^ qxMCycleL ks bs * x ⟨0, hm⟩) (q ^ qxMCycleN ks) :=
    ((hcop2q.pow _ _).mul_left ((qx_mcycle_coprime_x0_q hc).pow_right _))
  have hg_dvd_qd : g ∣ (q - 2) * d := by
    have h1 : g ∣ (q - 2) * d * (2 ^ qxMCycleL ks bs * x ⟨0, hm⟩) :=
      hg_dvd0.trans ⟨d, by ring⟩
    have h2 : g ∣ (q - 2) * d * (q ^ qxMCycleN ks) :=
      hg_dvd2.trans ⟨q - 2, by ring⟩
    have hgcd := Nat.dvd_gcd h1 h2
    rw [Nat.gcd_mul_left, hcop_prod.gcd_eq_one, mul_one] at hgcd
    exact hgcd
  have hg_pos : 0 < g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    have hgcd0 : Finset.univ.gcd a = 0 := Int.natAbs_eq_zero.mp hg0
    exact qxMCycleTuple_ne_zero hc i0 ((Finset.gcd_eq_zero_iff.mp hgcd0) i0 (Finset.mem_univ i0))
  have hqm2_pos : 0 < q - 2 := by have := hc.hq3; omega
  have hd_pos : 0 < d := by have := hc.hd_odd; omega
  have hg_le : (g : ℝ) ≤ ((q - 2 : ℕ) : ℝ) * (d : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hqm2_pos hd_pos) hg_dvd_qd
  have hht := tupleHeight_int_ge a (qxMCycleTuple_ne_zero hc) i0
  have hratio_ge : (2 : ℝ) ^ qxMCycleL ks bs * (x ⟨0, hm⟩ : ℝ) / (d : ℝ) ≤
      ((a i0).natAbs : ℝ) / (g : ℝ) := by
    rw [ha0]
    push_cast
    have hqm2R : (0 : ℝ) < ((q - 2 : ℕ) : ℝ) := by exact_mod_cast hqm2_pos
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
    have hxR : (0 : ℝ) < (x ⟨0, hm⟩ : ℝ) := by exact_mod_cast hc.hx ⟨0, hm⟩
    rw [div_le_div_iff₀ hdR hgR]
    have hpos_mid : (0 : ℝ) < (2 : ℝ) ^ qxMCycleL ks bs * (x ⟨0, hm⟩ : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hg_le hpos_mid.le]
  have hlog_pos : (0 : ℝ) < (2 : ℝ) ^ qxMCycleL ks bs * (x ⟨0, hm⟩ : ℝ) / (d : ℝ) := by
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hxR : (0 : ℝ) < (x ⟨0, hm⟩ : ℝ) := by exact_mod_cast hc.hx ⟨0, hm⟩
    positivity
  have hlog_le := Real.log_le_log hlog_pos hratio_ge
  have hlog_eq : Real.log ((2 : ℝ) ^ qxMCycleL ks bs * (x ⟨0, hm⟩ : ℝ) / (d : ℝ)) =
      (qxMCycleL ks bs : ℝ) * Real.log 2 + Real.log (x ⟨0, hm⟩ : ℝ) - Real.log (d : ℝ) := by
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hxR : (0 : ℝ) < (x ⟨0, hm⟩ : ℝ) := by exact_mod_cast hc.hx ⟨0, hm⟩
    rw [Real.log_div (by positivity) hdR.ne', Real.log_mul (by positivity) hxR.ne', Real.log_pow]
  linarith

end CollatzLab.ConditionalABC.Core
