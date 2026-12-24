/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import CollatzLab.KLAsymptotic
import Mathlib.Tactic.Ring

/-!
# Reflected 4-Way Balanced Tree Verifier for Krasikov–Lagarias Certificates

Provides an $O(\log_4 m)$ balanced tree weight container `NTree`, a binary divide-and-conquer
range checker `checkRange`, a single-pass certificate row evaluator `klCheckRow`, and a generic
reflection theorem `kl_pi1_lower_bound_of_tree` proving `(collatzCount N : ℝ) ≥ c * N ^ (p / q)`
for any `k ≥ 2` directly from `checkRange ... = true` by kernel reduction (`by rfl`).
-/

public section

namespace CollatzLab

/-- 4-way balanced tree storing natural-number weights indexed in LSB base-4 order. -/
inductive NTree where
  | leaf (v : ℕ) : NTree
  | node (c0 c1 c2 c3 : NTree) : NTree

/-- Depth-bounded lookup into an `NTree` at index `idx` (2 bits per level). -/
@[expose] def NTree.get : ℕ → NTree → ℕ → ℕ
  | _, .leaf v, _ => v
  | 0, _, _ => 0
  | fuel + 1, .node c0 c1 c2 c3, idx =>
    match idx % 4 with
    | 0 => c0.get fuel (idx / 4)
    | 1 => c1.get fuel (idx / 4)
    | 2 => c2.get fuel (idx / 4)
    | _ => c3.get fuel (idx / 4)

/-- Binary divide-and-conquer boolean checker over `[lo, lo + len)` with depth `fuel`. -/
@[expose] def checkRange : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, _, len, _ => len == 0
  | fuel + 1, lo, len, P =>
    if len == 0 then true
    else if len == 1 then P lo
    else
      let mid := len / 2
      checkRange fuel lo mid P && checkRange fuel (lo + mid) (len - mid) P

/-- Soundness of `checkRange`: returning `true` implies `P i = true` on `[lo, lo + len)`. -/
theorem checkRange_sound :
    ∀ (fuel lo len : ℕ) (P : ℕ → Bool),
      checkRange fuel lo len P = true →
      ∀ i, lo ≤ i → i < lo + len → P i = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo len P h i hlo hhi
    simp only [checkRange, beq_iff_eq] at h
    omega
  | succ fuel ih =>
    intro lo len P h i hlo hhi
    by_cases h0 : len = 0
    · omega
    · by_cases h1 : len = 1
      · simp only [checkRange, beq_iff_eq, h1, ↓reduceIte] at h
        have hieq : i = lo := by omega
        rwa [hieq]
      · simp only [checkRange, beq_iff_eq, h0, h1, ↓reduceIte, Bool.and_eq_true] at h
        by_cases hlt : i < lo + len / 2
        · exact ih lo (len / 2) P h.1 i hlo hlt
        · exact ih (lo + len / 2) (len - len / 2) P h.2 i (by omega) (by omega)

/-- Single-pass reflected row checker for a level-$k$ Krasikov–Lagarias integer certificate. -/
@[expose] def klCheckRow (mod_k mp D p2a p32a δ_num Wmax fuel : ℕ)
    (tr : NTree) (i : ℕ) : Bool :=
  let wi := tr.get fuel i
  if decide (wi ≤ Wmax) then
    let r := i + i / 2 + 1
    let r2 := (2 * r) % mod_k
    let ti := r2 - r2 / 3 - 1
    let rhs2 := p2a * tr.get fuel ti
    let rhs3 :=
      if r % 3 == 2 then
        let j := (r2 - 1) / 3
        if j % 3 != 0 then
          let j0 := j - j / 3 - 1
          let m3 := min (tr.get fuel j0)
            (min (tr.get fuel (j0 + mp)) (tr.get fuel (j0 + 2 * mp)))
          p32a * m3
        else 0
      else 0
    decide (D * wi + δ_num ≤ rhs2 + rhs3)
  else false

/-- Standard residue finset `(ℤ / 3^k ℤ)ˣ` embedded in `Finset.range (3 ^ k)`. -/
@[expose] def klResSet (k : ℕ) : Finset ℕ :=
  (Finset.range (3 ^ k)).filter (fun r => r % 3 ≠ 0)

/-- Weight function `w r` decoded from an `NTree` via `r ↦ r - r / 3 - 1`. -/
@[expose] def klW (fuel : ℕ) (tr : NTree) (r : ℕ) : ℕ :=
  tr.get fuel (r - r / 3 - 1)

/-- On-the-fly lower bridge `t j = min_{u < 3} w (j + u * 3^(k - 1))`. -/
@[expose] def klT (k fuel : ℕ) (tr : NTree) (j : ℕ) : ℕ :=
  let M := 3 ^ (k - 1)
  min (klW fuel tr j) (min (klW fuel tr (j + M)) (klW fuel tr (j + 2 * M)))

/-- Explicit odd-preimage target residue `phi j ≡ (3 * j + 1) / 2 (mod 3^k)`. -/
@[expose] def klPhi (k j : ℕ) : ℕ :=
  (((3 ^ k + 1) / 2) * (3 * j + 1)) % 3 ^ k

/-- Explicit inverse lookup for `klPhi k`. -/
@[expose] def klPhiInv (k r : ℕ) : Option ℕ :=
  if r % 3 = 2 then
    let j := ((2 * r) % 3 ^ k - 1) / 3
    if j % 3 ≠ 0 then some j else none
  else none

private lemma pow_three_odd (k : ℕ) : (3 ^ k) % 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

private lemma res_idx_lt {r M : ℕ} (hr : r < 3 * M) (_h3 : r % 3 ≠ 0) :
    r - r / 3 - 1 < 2 * M := by
  omega

private lemma idx_res_inv {r : ℕ} (h3 : r % 3 ≠ 0) :
    (r - r / 3 - 1) + (r - r / 3 - 1) / 2 + 1 = r := by
  omega

private lemma lift_idx_eq {j u A : ℕ} (hj : j % 3 ≠ 0) :
    (j + u * (3 * A)) - (j + u * (3 * A)) / 3 - 1 = (j - j / 3 - 1) + u * (2 * A) := by
  have hdiv : (j + u * (3 * A)) / 3 = j / 3 + u * A := by
    have hrew : j + u * (3 * A) = j + 3 * (u * A) := by ring
    rw [hrew, Nat.add_mul_div_left _ _ (by decide)]
  rw [hdiv, Nat.sub_sub, Nat.sub_sub]
  have h1 : j / 3 + 1 ≤ j := by omega
  have h2 : j / 3 + u * A + 1 ≤ j + u * (3 * A) := by
    have hmul : u * A ≤ u * (3 * A) := Nat.mul_le_mul_left u (by omega)
    omega
  zify [h1, h2]
  ring

private lemma klPhi_spec (k j : ℕ) :
    (2 * klPhi k j) % 3 ^ k = (3 * j + 1) % 3 ^ k := by
  dsimp [klPhi]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  set M := 3 ^ k
  have hodd : M % 2 = 1 := pow_three_odd k
  have htwo : 2 * ((M + 1) / 2) = M + 1 := by omega
  have hmul : 2 * ((M + 1) / 2 * (3 * j + 1)) = M * (3 * j + 1) + (3 * j + 1) := by
    calc
      2 * ((M + 1) / 2 * (3 * j + 1)) = (2 * ((M + 1) / 2)) * (3 * j + 1) := by ring
      _ = (M + 1) * (3 * j + 1) := by rw [htwo]
      _ = M * (3 * j + 1) + (3 * j + 1) := by ring
  rw [hmul, Nat.mul_add_mod_self_left]

private lemma klPhi_mem (k j : ℕ) (hk : 1 ≤ k) : klPhi k j ∈ klResSet k := by
  simp only [klResSet, Finset.mem_filter, Finset.mem_range]
  have hpos : 0 < 3 ^ k := Nat.pow_pos (by decide)
  refine ⟨Nat.mod_lt _ hpos, ?_⟩
  have hk1 : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, Nat.pow_succ']
  have hdvd : 3 ∣ 3 ^ k := ⟨3 ^ (k - 1), hk1⟩
  have hspec := klPhi_spec k j
  have h2m3 : (2 * klPhi k j) % 3 = (3 * j + 1) % 3 := by
    have h1 := Nat.mod_mod_of_dvd (2 * klPhi k j) hdvd
    have h2 := Nat.mod_mod_of_dvd (3 * j + 1) hdvd
    rw [hspec] at h1
    exact h1.symm.trans h2
  omega

private lemma klPhiInv_spec {k r j : ℕ} (hk : 1 ≤ k) (hr : r ∈ klResSet k)
    (hjinv : klPhiInv k r = some j) :
    j ∈ klResSet (k - 1) ∧ klPhi k j = r := by
  simp only [klResSet, Finset.mem_filter, Finset.mem_range] at hr ⊢
  simp only [klPhiInv] at hjinv
  split_ifs at hjinv with h2 hj3
  injection hjinv with hjeq
  subst hjeq
  have hk1 : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, Nat.pow_succ']
  have hlt_r : (2 * r) % 3 ^ k < 3 * 3 ^ (k - 1) := by
    rw [← hk1]
    exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  refine ⟨⟨by omega, hj3⟩, ?_⟩
  have hdvd : 3 ∣ 3 ^ k := ⟨3 ^ (k - 1), hk1⟩
  have hr2_mod3 : ((2 * r) % 3 ^ k) % 3 = 1 := by
    rw [Nat.mod_mod_of_dvd _ hdvd]
    omega
  have h3j : 3 * (((2 * r) % 3 ^ k - 1) / 3) + 1 = (2 * r) % 3 ^ k := by omega
  dsimp [klPhi]
  rw [h3j, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  set M := 3 ^ k
  have hodd : M % 2 = 1 := pow_three_odd k
  have htwo : 2 * ((M + 1) / 2) = M + 1 := by omega
  have hmul : (M + 1) / 2 * (2 * r) = M * r + r := by
    calc
      (M + 1) / 2 * (2 * r) = (2 * ((M + 1) / 2)) * r := by ring
      _ = (M + 1) * r := by rw [htwo]
      _ = M * r + r := by ring
  rw [hmul, Nat.mul_add_mod_self_left]
  exact Nat.mod_eq_of_lt hr.1

private lemma klT_le_klW {k fuel : ℕ} (tr : NTree) (j u : ℕ) (hu : u < 3) :
    klT k fuel tr j ≤ klW fuel tr (j + u * 3 ^ (k - 1)) := by
  dsimp [klT]
  have hq : u = 0 ∨ u = 1 ∨ u = 2 := by omega
  rcases hq with rfl | rfl | rfl
  · simp only [Nat.zero_mul, Nat.add_zero]
    exact min_le_left _ _
  · simp only [Nat.one_mul]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  · exact le_trans (min_le_right _ _) (min_le_right _ _)

/-- Generic kernel reflection theorem from bounded `klCheckRow` verification over `[0, m)`. -/
theorem kl_pi1_lower_bound_of_all_rows (k : ℕ) (hk : 2 ≤ k)
    (p q D p2a p32a δ_num Wmax fuel : ℕ) (tr : NTree)
    (hp : 0 < p) (hq : 0 < q) (hD : 0 < D) (hδ : 0 < δ_num) (hWmax : 0 < Wmax)
    (hp2a : p2a ^ q * 2 ^ p ≤ D ^ q)
    (hp32a : p32a ^ q * 2 ^ p ≤ D ^ q * 3 ^ p)
    (hall : ∀ i < 2 * 3 ^ (k - 1),
      klCheckRow (3 ^ k) (2 * 3 ^ (k - 2)) D p2a p32a δ_num Wmax fuel tr i = true)
    (N : ℕ) (hN : 2 ≤ N) :
    ((δ_num : ℝ) / ((D : ℝ) * (Wmax : ℝ))) * (N : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤
      (collatzCount N : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  have h3k_gt1 : 1 < 3 ^ k := one_lt_pow₀ (by decide) (by omega)
  have hk_pow : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk1, Nat.pow_succ']
  have hkm1_pow : 3 ^ (k - 1) = 3 * 3 ^ (k - 2) := by
    have hk2 : k - 1 - 1 = k - 2 := by omega
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k - 1), Nat.pow_succ', hk2]
  have h1R : 1 ∈ klResSet k := by
    simp only [klResSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨h3k_gt1, by decide⟩
  have hR_lt : ∀ r ∈ klResSet k, r < 3 ^ k := by
    intro r hr
    simp only [klResSet, Finset.mem_filter, Finset.mem_range] at hr
    exact hr.1
  have hR_double : ∀ r ∈ klResSet k, (2 * r) % 3 ^ k ∈ klResSet k := by
    intro r hr
    simp only [klResSet, Finset.mem_filter, Finset.mem_range] at hr ⊢
    refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
    have hdvd : 3 ∣ 3 ^ k := ⟨3 ^ (k - 1), hk_pow⟩
    rw [Nat.mod_mod_of_dvd _ hdvd]
    omega
  have hJ_lt : ∀ j ∈ klResSet (k - 1), j < 3 ^ (k - 1) := by
    intro j hj
    simp only [klResSet, Finset.mem_filter, Finset.mem_range] at hj
    exact hj.1
  have hJ_lift : ∀ j ∈ klResSet (k - 1), ∀ u < 3, j + u * 3 ^ (k - 1) ∈ klResSet k := by
    intro j hj u hu
    simp only [klResSet, Finset.mem_filter, Finset.mem_range] at hj ⊢
    have hmul : u * 3 ^ (k - 1) ≤ 2 * 3 ^ (k - 1) := Nat.mul_le_mul_right _ (by omega)
    constructor
    · rw [hk_pow]; omega
    · rw [hkm1_pow]
      have hdiv3 : (j + u * (3 * 3 ^ (k - 2))) % 3 = j % 3 := by
        have hrew : j + u * (3 * 3 ^ (k - 2)) = j + 3 * (u * 3 ^ (k - 2)) := by ring
        rw [hrew, Nat.add_mul_mod_self_left]
      rw [hdiv3]
      exact hj.2
  have hWmax_bound : ∀ r ∈ klResSet k, klW fuel tr r ≤ Wmax := by
    intro r hr
    simp only [klResSet, Finset.mem_filter, Finset.mem_range] at hr
    have hr_mul : r < 3 * 3 ^ (k - 1) := hk_pow ▸ hr.1
    have hi_lt : r - r / 3 - 1 < 2 * 3 ^ (k - 1) := res_idx_lt hr_mul hr.2
    have hrow := hall (r - r / 3 - 1) hi_lt
    simp only [klCheckRow] at hrow
    cases hwi : decide (NTree.get fuel tr (r - r / 3 - 1) ≤ Wmax)
    · simp [hwi] at hrow
    · exact of_decide_eq_true hwi
  have hdrift_nat : ∀ r ∈ klResSet k,
      D * klW fuel tr r + δ_num ≤
        p2a * klW fuel tr ((2 * r) % 3 ^ k) +
          match klPhiInv k r with
          | some j => p32a * klT k fuel tr j
          | none => 0 := by
    intro r hr
    simp only [klResSet, Finset.mem_filter, Finset.mem_range] at hr
    have hr_mul : r < 3 * 3 ^ (k - 1) := hk_pow ▸ hr.1
    have hi_lt : r - r / 3 - 1 < 2 * 3 ^ (k - 1) := res_idx_lt hr_mul hr.2
    have hrow := hall (r - r / 3 - 1) hi_lt
    dsimp only [klCheckRow] at hrow
    split_ifs at hrow with hwi h2b hj3b
    · have hdec := of_decide_eq_true hrow
      rw [idx_res_inv hr.2] at hdec h2b hj3b
      have h2 : r % 3 = 2 := beq_iff_eq.mp h2b
      have hj3 : (((2 * r) % 3 ^ k - 1) / 3) % 3 ≠ 0 := by simpa using hj3b
      have hl1 : (((2 * r) % 3 ^ k - 1) / 3 + 3 ^ (k - 1)) -
          (((2 * r) % 3 ^ k - 1) / 3 + 3 ^ (k - 1)) / 3 - 1 =
          (((2 * r) % 3 ^ k - 1) / 3 - ((2 * r) % 3 ^ k - 1) / 3 / 3 - 1) +
            2 * 3 ^ (k - 2) := by
        simpa [hkm1_pow] using
          (lift_idx_eq (j := ((2 * r) % 3 ^ k - 1) / 3) (u := 1) (A := 3 ^ (k - 2)) hj3)
      have hl2 : (((2 * r) % 3 ^ k - 1) / 3 + 2 * 3 ^ (k - 1)) -
          (((2 * r) % 3 ^ k - 1) / 3 + 2 * 3 ^ (k - 1)) / 3 - 1 =
          (((2 * r) % 3 ^ k - 1) / 3 - ((2 * r) % 3 ^ k - 1) / 3 / 3 - 1) +
            2 * (2 * 3 ^ (k - 2)) := by
        simpa [hkm1_pow] using
          (lift_idx_eq (j := ((2 * r) % 3 ^ k - 1) / 3) (u := 2) (A := 3 ^ (k - 2)) hj3)
      simp only [klPhiInv, h2, hj3, ne_eq, not_false_eq_true, ↓reduceIte, klT, klW]
      rw [hl1, hl2]
      exact hdec
    · have hdec := of_decide_eq_true hrow
      rw [idx_res_inv hr.2] at hdec h2b hj3b
      have h2 : r % 3 = 2 := beq_iff_eq.mp h2b
      have hj3 : (((2 * r) % 3 ^ k - 1) / 3) % 3 = 0 := by simpa using hj3b
      simp only [klPhiInv, h2, hj3, ne_eq, not_true_eq_false, ↓reduceIte, klW]
      exact hdec
    · have hdec := of_decide_eq_true hrow
      rw [idx_res_inv hr.2] at hdec h2b
      have h2 : r % 3 ≠ 2 := by simpa using h2b
      simpa [klPhiInv, h2, klW] using hdec
  exact kl_asymptotic_of_nat_cert k hk1 (klResSet k) (klResSet (k - 1))
    (klW fuel tr) (klT k fuel tr) (klPhi k) (klPhiInv k) p q D p2a p32a δ_num Wmax
    hp hq hD hδ hWmax h1R hR_lt hR_double hJ_lt hJ_lift
    (fun j _ => klPhi_spec k j) (fun j _ => klPhi_mem k j hk1)
    (fun r hr j hjinv => klPhiInv_spec hk1 hr hjinv)
    (fun j _ u hu => klT_le_klW tr j u hu) hWmax_bound hp2a hp32a hdrift_nat N hN

/-- One-shot reflected `NTree` certificate theorem powered directly by `checkRange = true`. -/
theorem kl_pi1_lower_bound_of_tree (k : ℕ) (hk : 2 ≤ k)
    (p q D p2a p32a δ_num Wmax fuel_tree fuel_chk : ℕ) (tr : NTree)
    (hp : 0 < p) (hq : 0 < q) (hD : 0 < D) (hδ : 0 < δ_num) (hWmax : 0 < Wmax)
    (hp2a : p2a ^ q * 2 ^ p ≤ D ^ q)
    (hp32a : p32a ^ q * 2 ^ p ≤ D ^ q * 3 ^ p)
    (hchk : checkRange fuel_chk 0 (2 * 3 ^ (k - 1))
      (klCheckRow (3 ^ k) (2 * 3 ^ (k - 2)) D p2a p32a δ_num Wmax fuel_tree tr) = true)
    (N : ℕ) (hN : 2 ≤ N) :
    ((δ_num : ℝ) / ((D : ℝ) * (Wmax : ℝ))) * (N : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤
      (collatzCount N : ℝ) :=
  kl_pi1_lower_bound_of_all_rows k hk p q D p2a p32a δ_num Wmax fuel_tree tr
    hp hq hD hδ hWmax hp2a hp32a
    (fun i hi => checkRange_sound fuel_chk 0 (2 * 3 ^ (k - 1)) _ hchk i (Nat.zero_le i) (by omega))
    N hN

end CollatzLab
