/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import CollatzLab.Basic
import all CollatzLab.Basic
import Mathlib.Tactic.NormNum

/-!
# Universal 2-Adic Stopping-Time Descent Certificate Engine

This module formalizes the `HasDescent` stopping-time property, a bounded
2-adic valuation helper `ctzFuel`, an affine upper-bound checker `isBelow`,
a sound 2-adic descent certificate verifier `certifiesDescent`, and a
binary-split odd-residue counter `certifiedOddCount`.
-/

public section

namespace CollatzLab

/-- `HasDescent k n` holds if `n` drops strictly below itself within `1 ≤ s ≤ k` steps. -/
@[expose] def HasDescent (k n : ℕ) : Prop := ∃ s, 1 ≤ s ∧ s ≤ k ∧ syracuseIter s n < n

/-- Computable 2-adic valuation of `m` bounded above by fuel `p`. -/
@[expose] def ctzFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | p + 1, m => if m % 2 = 0 then 1 + ctzFuel p (m / 2) else 0

lemma ctzFuel_le (p m : ℕ) : ctzFuel p m ≤ p := by
  induction p generalizing m with
  | zero => simp [ctzFuel]
  | succ p ih =>
    simp only [ctzFuel]
    split_ifs
    · have h := ih (m / 2)
      omega
    · omega

lemma ctzFuel_dvd (p m : ℕ) : 2 ^ ctzFuel p m ∣ m := by
  induction p generalizing m with
  | zero => simp [ctzFuel]
  | succ p ih =>
    simp only [ctzFuel]
    split_ifs with h
    · have hd := ih (m / 2)
      have hm : m = 2 * (m / 2) := by omega
      rw [Nat.pow_add, Nat.pow_one]
      conv_rhs => rw [hm]
      exact Nat.mul_dvd_mul_left 2 hd
    · simp

lemma ctzFuel_lt_odd {p m : ℕ} (hm : 0 < m) (hlt : ctzFuel p m < p) :
    (m / 2 ^ ctzFuel p m) % 2 = 1 := by
  induction p generalizing m with
  | zero => omega
  | succ p ih =>
    simp only [ctzFuel] at hlt ⊢
    split_ifs at hlt ⊢ with h
    · have hm2 : 0 < m / 2 := by omega
      have hlt' : ctzFuel p (m / 2) < p := by omega
      have ih' := ih hm2 hlt'
      rw [Nat.pow_add, Nat.pow_one, ← Nat.div_div_eq_div_mul]
      exact ih'
    · simp
      omega

/-- Check whether `denom * nCur ≤ coeffK * k + constTerm` forces `nCur < 2 ^ M * k + r`
for every `k` satisfying `2 ^ M * k + r > 1`. -/
@[expose] def isBelow (M r denom coeffK constTerm : ℕ) : Bool :=
  let mod := 2 ^ M
  let kMin := if r ≤ 1 then 1 else 0
  decide (coeffK ≤ denom * mod ∧ coeffK * kMin + constTerm < denom * (mod * kMin + r))

lemma lt_of_isBelow {M r denom coeffK constTerm k nCur : ℕ}
    (hbel : isBelow M r denom coeffK constTerm = true)
    (hdenom : 0 < denom)
    (hk : (if r ≤ 1 then 1 else 0) ≤ k)
    (hle : denom * nCur ≤ coeffK * k + constTerm) :
    nCur < 2 ^ M * k + r := by
  simp only [isBelow, decide_eq_true_eq] at hbel
  rcases hbel with ⟨h1, h2⟩
  rcases Nat.exists_eq_add_of_le hk with ⟨t, rfl⟩
  set kMin := if r ≤ 1 then 1 else 0
  have hle' : denom * nCur ≤ (coeffK * kMin + constTerm) + coeffK * t := by
    calc
      denom * nCur ≤ coeffK * (kMin + t) + constTerm := hle
      _ = (coeffK * kMin + constTerm) + coeffK * t := by
        rw [Nat.mul_add, Nat.add_assoc, Nat.add_comm (coeffK * t) constTerm, ← Nat.add_assoc]
  have hlt1 : (coeffK * kMin + constTerm) + coeffK * t <
      denom * (2 ^ M * kMin + r) + denom * 2 ^ M * t :=
    Nat.add_lt_add_of_lt_of_le h2 (Nat.mul_le_mul_right t h1)
  have heq : denom * (2 ^ M * kMin + r) + denom * 2 ^ M * t =
      denom * (2 ^ M * (kMin + t) + r) := by
    simp only [Nat.mul_add, Nat.mul_assoc]
    ac_rfl
  have hmul : denom * nCur < denom * (2 ^ M * (kMin + t) + r) :=
    heq ▸ lt_of_le_of_lt hle' hlt1
  exact (Nat.mul_lt_mul_left hdenom).mp hmul

/-- Inner loop of the 2-adic affine descent certificate verifier. -/
@[expose] def certLoop (M r : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | steps + 1, p, a, b, exact, denom =>
    if exact && decide (1 ≤ p) then
      let m := 3 * b + 1
      let v := ctzFuel p m
      if v < p then
        let p' := p - v
        let a' := 3 * a
        let b' := m / 2 ^ v
        if isBelow M r 1 (2 ^ p' * a') b' then true
        else certLoop M r steps p' a' b' true 1
      else
        let a' := 3 * a
        let b' := m / 2 ^ p
        if isBelow M r 1 a' b' then true
        else certLoop M r steps 0 a' b' false 1
    else
      let denom' := 2 * denom
      let a' := 3 * a
      let b' := 3 * b + denom
      if isBelow M r denom' a' b' then true
      else certLoop M r steps 0 a' b' false denom'

/-- Certify that every `n > 1` with `n ≡ r (mod 2 ^ M)` drops below `n` within `fuel` steps. -/
@[expose] def certifiesDescent (fuel M r : ℕ) : Bool :=
  if M = 0 ∨ r % 2 = 0 ∨ 2 ^ M ≤ r then false
  else certLoop M r fuel M 1 r true 1

private lemma hasDescent_of_certLoop {M r k : ℕ}
    (hk : (if r ≤ 1 then 1 else 0) ≤ k) :
    ∀ steps p a b exact denom nCur,
      certLoop M r steps p a b exact denom = true →
      (exact = true → 1 ≤ p → nCur = 2 ^ p * a * k + b ∧ b % 2 = 1) →
      ((exact && decide (1 ≤ p)) = false →
        denom * nCur ≤ a * k + b ∧ 0 < denom ∧ nCur % 2 = 1) →
      ∃ s, 1 ≤ s ∧ s ≤ steps ∧ syracuseIter s nCur < 2 ^ M * k + r := by
  intro steps
  induction steps with
  | zero =>
    intro p a b exact denom nCur hcert _ _
    simp [certLoop] at hcert
  | succ steps ih =>
    intro p a b exact denom nCur hcert hexact hub
    simp only [certLoop] at hcert
    by_cases hbranch : (exact && decide (1 ≤ p)) = true
    · simp only [hbranch, ↓reduceIte] at hcert
      have hex : exact = true := by
        cases exact <;> simp_all
      have hp : 1 ≤ p := by
        simpa [hex] using hbranch
      rcases hexact hex hp with ⟨hnCur, hb⟩
      set m := 3 * b + 1
      set v := ctzFuel p m
      by_cases hv : v < p
      · simp only [hv, ↓reduceIte] at hcert
        set p' := p - v
        set a' := 3 * a
        set b' := m / 2 ^ v
        have hp' : 1 ≤ p' := by omega
        have hp_eq : p = v + p' := by omega
        have hdvd : 2 ^ v ∣ m := ctzFuel_dvd p m
        have hm_eq : m = 2 ^ v * b' := (Nat.mul_div_cancel' hdvd).symm
        have hm_pos : 0 < m := by omega
        have hb'_odd : b' % 2 = 1 := ctzFuel_lt_odd hm_pos hv
        have h3n : 3 * nCur + 1 = 2 ^ v * (2 ^ p' * a' * k + b') := by
          calc
            3 * nCur + 1 = 3 * (2 ^ p * a * k + b) + 1 := by rw [hnCur]
            _ = 2 ^ p * (3 * a) * k + (3 * b + 1) := by
              rw [Nat.mul_add, Nat.add_assoc]
              congr 1
              simp only [Nat.mul_assoc, Nat.mul_left_comm]
            _ = 2 ^ (v + p') * a' * k + 2 ^ v * b' := by rw [← hp_eq, ← hm_eq]
            _ = 2 ^ v * (2 ^ p' * a' * k + b') := by
              rw [Nat.pow_add, Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_add]
              dsimp only [a']
              simp only [Nat.mul_assoc]
        have hq_odd : (2 ^ p' * a' * k + b') % 2 = 1 := by
          have h2dvd : 2 ∣ 2 ^ p' := dvd_pow_self 2 (by omega)
          rcases h2dvd with ⟨q2, hq2⟩
          rw [hq2, Nat.mul_assoc, Nat.mul_assoc]
          omega
        have hsyr : syracuse nCur = 2 ^ p' * a' * k + b' :=
          syracuse_eq_of_odd h3n hq_odd
        by_cases hbel : isBelow M r 1 (2 ^ p' * a') b' = true
        · have hlt : syracuse nCur < 2 ^ M * k + r :=
            lt_of_isBelow hbel (by norm_num) hk (by rw [one_mul]; exact le_of_eq hsyr)
          exact ⟨1, le_refl 1, Nat.succ_pos steps, hlt⟩
        · simp only [hbel, Bool.false_eq_true, ↓reduceIte] at hcert
          have ihres := ih p' a' b' true 1 (syracuse nCur) hcert
            (fun _ _ => ⟨hsyr, hb'_odd⟩)
            (fun hfalse => by simp [hp'] at hfalse)
          rcases ihres with ⟨s', hs1, hs2, hlt⟩
          exact ⟨s' + 1, by omega, by omega, hlt⟩
      · simp only [hv, ↓reduceIte] at hcert
        set a' := 3 * a
        set b' := m / 2 ^ p
        have hv_le : v ≤ p := ctzFuel_le p m
        have hv_eq : v = p := by omega
        have hdvd : 2 ^ p ∣ m := by
          rw [← hv_eq]
          exact ctzFuel_dvd p m
        have hm_eq : m = 2 ^ p * b' := (Nat.mul_div_cancel' hdvd).symm
        have h3n : 3 * nCur + 1 = 2 ^ p * (a' * k + b') := by
          calc
            3 * nCur + 1 = 3 * (2 ^ p * a * k + b) + 1 := by rw [hnCur]
            _ = 2 ^ p * a' * k + m := by
              simp only [a', m, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.add_assoc]
            _ = 2 ^ p * (a' * k + b') := by
              rw [hm_eq, Nat.mul_assoc, ← Nat.mul_add]
        have hdvd3n : 2 ^ p ∣ 3 * nCur + 1 := ⟨a' * k + b', h3n⟩
        have hsyr_le_pow : 2 ^ p * syracuse nCur ≤ 2 ^ p * (a' * k + b') := by
          rw [← h3n]
          exact syracuse_le_of_dvd hdvd3n
        have hsyr_le : 1 * syracuse nCur ≤ a' * k + b' := by
          rw [one_mul]
          exact Nat.le_of_mul_le_mul_left hsyr_le_pow (by positivity)
        by_cases hbel : isBelow M r 1 a' b' = true
        · have hlt : syracuse nCur < 2 ^ M * k + r :=
            lt_of_isBelow hbel (by norm_num) hk hsyr_le
          exact ⟨1, le_refl 1, Nat.succ_pos steps, hlt⟩
        · simp only [hbel, Bool.false_eq_true, ↓reduceIte] at hcert
          have ihres := ih 0 a' b' false 1 (syracuse nCur) hcert
            (fun hf _ => by cases hf)
            (fun _ => ⟨hsyr_le, by norm_num, syracuse_odd nCur⟩)
          rcases ihres with ⟨s', hs1, hs2, hlt⟩
          exact ⟨s' + 1, by omega, by omega, hlt⟩
    · simp only [hbranch, Bool.false_eq_true, ↓reduceIte] at hcert
      have hfalse : (exact && decide (1 ≤ p)) = false := by
        cases h : exact && decide (1 ≤ p)
        · rfl
        · contradiction
      rcases hub hfalse with ⟨hle, hdenom, hodd⟩
      set denom' := 2 * denom
      set a' := 3 * a
      set b' := 3 * b + denom
      have h2syr : 2 * syracuse nCur ≤ 3 * nCur + 1 := two_mul_syracuse_le hodd
      have hle' : denom' * syracuse nCur ≤ a' * k + b' := by
        calc
          denom' * syracuse nCur = denom * (2 * syracuse nCur) := by
            dsimp only [denom']
            rw [Nat.mul_comm 2 denom, Nat.mul_assoc]
          _ ≤ denom * (3 * nCur + 1) := Nat.mul_le_mul_left denom h2syr
          _ = 3 * (denom * nCur) + denom := by
            rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm denom (3 * nCur), Nat.mul_assoc,
              Nat.mul_comm nCur denom]
          _ ≤ 3 * (a * k + b) + denom :=
            Nat.add_le_add_right (Nat.mul_le_mul_left 3 hle) denom
          _ = a' * k + b' := by
            rw [Nat.mul_add, Nat.mul_assoc]
            simp only [b', Nat.add_assoc]
      have hdenom' : 0 < denom' := by omega
      by_cases hbel : isBelow M r denom' a' b' = true
      · have hlt : syracuse nCur < 2 ^ M * k + r :=
          lt_of_isBelow hbel hdenom' hk hle'
        exact ⟨1, le_refl 1, Nat.succ_pos steps, hlt⟩
      · simp only [hbel, Bool.false_eq_true, ↓reduceIte] at hcert
        have ihres := ih 0 a' b' false denom' (syracuse nCur) hcert
          (fun hf _ => by cases hf)
          (fun _ => ⟨hle', hdenom', syracuse_odd nCur⟩)
        rcases ihres with ⟨s', hs1, hs2, hlt⟩
        exact ⟨s' + 1, by omega, by omega, hlt⟩

/-- Soundness of `certifiesDescent`: if `certifiesDescent fuel M r = true` and `n > 1` satisfies
`n % 2 ^ M = r`, then `n` drops strictly below itself within `fuel` Syracuse steps. -/
theorem hasDescent_of_certifiesDescent {fuel M r n : ℕ}
    (hcert : certifiesDescent fuel M r = true)
    (hmod : n % 2 ^ M = r) (hn : 1 < n) :
    HasDescent fuel n := by
  simp only [certifiesDescent] at hcert
  split_ifs at hcert with hbad
  have hM : 1 ≤ M := by omega
  have hr_odd : r % 2 = 1 := by omega
  set k := n / 2 ^ M
  have hn_eq : 2 ^ M * k + r = n := by
    rw [← hmod]
    exact Nat.div_add_mod n (2 ^ M)
  have hk : (if r ≤ 1 then 1 else 0) ≤ k := by
    split_ifs with hr1
    · by_contra hk0
      rw [Nat.not_le, Nat.lt_one_iff] at hk0
      rw [hk0, Nat.mul_zero, Nat.zero_add] at hn_eq
      omega
    · exact Nat.zero_le k
  have hres := hasDescent_of_certLoop hk fuel M 1 r true 1 n hcert
    (fun _ _ => ⟨by rw [Nat.mul_one, hn_eq], hr_odd⟩)
    (fun hf => by simp [hM] at hf)
  rcases hres with ⟨s, hs1, hs2, hlt⟩
  rw [hn_eq] at hlt
  exact ⟨s, hs1, hs2, hlt⟩

/-- Binary-split counter over odd residues mod `2 ^ M` with recursion depth `d`. -/
@[expose] def countOddSplit (fuel M : ℕ) : ℕ → ℕ → ℕ
  | 0, offset => if certifiesDescent fuel M offset then 1 else 0
  | d + 1, offset =>
    countOddSplit fuel M d offset + countOddSplit fuel M d (offset + 2 ^ (d + 1))

/-- Number of odd residues mod `2 ^ M` certified to descend within `fuel` Syracuse steps. -/
@[expose] def certifiedOddCount (fuel M : ℕ) : ℕ :=
  if M = 0 then 0 else countOddSplit fuel M (M - 1) 1

/-- 1-step descent for `n ≡ 1 (mod 4)` with `1 < n`. -/
theorem hasDescent1_of_mod4_eq1 (n : ℕ) (h : n % 4 = 1) (hn : 1 < n) : HasDescent 1 n := by
  apply hasDescent_of_certifiesDescent (fuel := 1) (M := 2) (r := 1)
  · decide
  · simpa using h
  · exact hn

/-- 3-step descent for all odd residues mod `32` certified by `certifiesDescent 3 5`. -/
theorem hasDescent3_of_certified_mod32 (n : ℕ) (hn : 1 < n)
    (h : certifiesDescent 3 5 (n % 32) = true) : HasDescent 3 n :=
  hasDescent_of_certifiesDescent h (by norm_num) hn

/-- 4-step descent for all odd residues mod `128` certified by `certifiesDescent 4 7`. -/
theorem hasDescent4_of_certified_mod128 (n : ℕ) (hn : 1 < n)
    (h : certifiesDescent 4 7 (n % 128) = true) : HasDescent 4 n :=
  hasDescent_of_certifiesDescent h (by norm_num) hn

/-- Exactly 1 of 2 odd residues mod `4` descends in 1 step (density 1/2). -/
theorem certifiedOddCount_mod2_step1 : certifiedOddCount 1 2 = 1 := by decide

/-- Exactly 12 of 16 odd residues mod `32` descend within 3 steps (density 3/4). -/
theorem certifiedOddCount_mod5_step3 : certifiedOddCount 3 5 = 12 := by decide

/-- Exactly 51 of 64 odd residues mod `128` descend within 4 steps (density 51/64). -/
theorem certifiedOddCount_mod7_step4 : certifiedOddCount 4 7 = 51 := by decide

end CollatzLab

end
