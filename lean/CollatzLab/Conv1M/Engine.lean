/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import CollatzLab.SimonsDeWeger
public import CollatzLab.TreeCert
import Mathlib.Tactic.NormNum

/-!
# Pruned Mod-65536 Reflected Descent Engine (`Conv1M`)

This module extends the kernel descent reflection engine from mod-1024 to the pruned
depth-16 certificate `certifiesDescent 14 d r`:
- `checkDescendLoop8` unrolls `8` `collatzT` steps per recursive frame (`fuel = 29` covers
  `232` steps with tiny WHNF recursion depth).
- `checkAllQuots65536` checks `65536 * q + r` across `q ∈ [start, start + len)`.
- `checkPrunedMod16` traverses the pruned 2-adic tree down to `d = 16`, invoking
  `checkAllQuots65536` only on the `2114` uncertified odd leaves mod `65536`.
-/

public section

namespace CollatzLab

/-- Unrolled 8-step bounded-fuel `collatzT` descent checker. -/
@[expose] def checkDescendLoop8 (target : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, cur =>
    let n1 := collatzT cur
    if n1 < target then true
    else
      let n2 := collatzT n1
      if n2 < target then true
      else
        let n3 := collatzT n2
        if n3 < target then true
        else
          let n4 := collatzT n3
          if n4 < target then true
          else
            let n5 := collatzT n4
            if n5 < target then true
            else
              let n6 := collatzT n5
              if n6 < target then true
              else
                let n7 := collatzT n6
                if n7 < target then true
                else
                  let n8 := collatzT n7
                  if n8 < target then true
                  else checkDescendLoop8 target f n8

/-- Binary-tree range checker testing `checkDescendLoop8` on `65536 * q + r`
for `q ∈ [start, start + len)`. -/
@[expose] def checkAllQuots65536 (loopFuel r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, len => len == 0
  | fuel + 1, start, len =>
    if len == 0 then true
    else if len == 1 then
      let n := 65536 * start + r
      if n ≤ 1 || n == 1126015 || n == 1127871 then true
      else checkDescendLoop8 n loopFuel n
    else
      let mid := len / 2
      checkAllQuots65536 loopFuel r fuel start mid &&
        checkAllQuots65536 loopFuel r fuel (start + mid) (len - mid)

/-- Pruned 2-adic descent checker down to `d = 16` (mod `65536`), falling back to
`checkAllQuots65536` only on uncertified odd residues mod `65536`. -/
@[expose] def checkPrunedMod16 (loopFuel qFuel qLen : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, d, r =>
    if certifiesDescent 14 d r then true
    else checkAllQuots65536 loopFuel r qFuel 0 qLen
  | rem + 1, d, r =>
    if certifiesDescent 14 d r then true
    else
      checkPrunedMod16 loopFuel qFuel qLen rem (d + 1) r &&
        checkPrunedMod16 loopFuel qFuel qLen rem (d + 1) (r + 2 ^ d)

private lemma checkDescendLoop8_sound (target : ℕ) :
    ∀ (f cur : ℕ), checkDescendLoop8 target f cur = true →
      ∃ s : ℕ, collatzT^[s] cur < target := by
  intro f
  induction f with
  | zero =>
    intro cur h
    simp [checkDescendLoop8] at h
  | succ f ih =>
    intro cur h
    simp only [checkDescendLoop8] at h
    by_cases h1 : collatzT cur < target
    · exact ⟨1, by simpa using h1⟩
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : collatzT^[2] cur < target
      · exact ⟨2, h2⟩
      · have h2' : ¬ collatzT (collatzT cur) < target := by
          simpa [Function.iterate_succ_apply'] using h2
        simp only [h2', ↓reduceIte] at h
        by_cases h3 : collatzT^[3] cur < target
        · exact ⟨3, h3⟩
        · have h3' : ¬ collatzT (collatzT (collatzT cur)) < target := by
            simpa [Function.iterate_succ_apply'] using h3
          simp only [h3', ↓reduceIte] at h
          by_cases h4 : collatzT^[4] cur < target
          · exact ⟨4, h4⟩
          · have h4' : ¬ collatzT (collatzT (collatzT (collatzT cur))) < target := by
              simpa [Function.iterate_succ_apply'] using h4
            simp only [h4', ↓reduceIte] at h
            by_cases h5 : collatzT^[5] cur < target
            · exact ⟨5, h5⟩
            · have h5' :
                  ¬ collatzT (collatzT (collatzT (collatzT (collatzT cur)))) < target := by
                simpa [Function.iterate_succ_apply'] using h5
              simp only [h5', ↓reduceIte] at h
              by_cases h6 : collatzT^[6] cur < target
              · exact ⟨6, h6⟩
              · have h6' :
                    ¬ collatzT (collatzT (collatzT (collatzT (collatzT (collatzT cur))))) <
                      target := by
                  simpa [Function.iterate_succ_apply'] using h6
                simp only [h6', ↓reduceIte] at h
                by_cases h7 : collatzT^[7] cur < target
                · exact ⟨7, h7⟩
                · have h7' :
                      ¬ collatzT (collatzT (collatzT (collatzT
                          (collatzT (collatzT (collatzT cur)))))) < target := by
                    simpa [Function.iterate_succ_apply'] using h7
                  simp only [h7', ↓reduceIte] at h
                  by_cases h8 : collatzT^[8] cur < target
                  · exact ⟨8, h8⟩
                  · have h8' :
                        ¬ collatzT (collatzT (collatzT (collatzT (collatzT
                            (collatzT (collatzT (collatzT cur))))))) < target := by
                      simpa [Function.iterate_succ_apply'] using h8
                    simp only [h8', ↓reduceIte] at h
                    rcases ih _ h with ⟨s, hs⟩
                    refine ⟨s + 8, ?_⟩
                    rwa [Function.iterate_add_apply]

private lemma collatzT_chain {a b x y z : ℕ}
    (hx : collatzT^[a] x = y) (hy : collatzT^[b] y = z) :
    collatzT^[b + a] x = z := by
  rw [Function.iterate_add_apply, hx, hy]

private lemma descend_1126015 : ∃ s : ℕ, collatzT^[s] 1126015 < 1126015 := by
  have h1 : collatzT^[28] 1126015 = 43878431 := by rfl
  have h2 : collatzT^[28] 43878431 = 7036415 := by rfl
  have h3 : collatzT^[28] 7036415 = 822582094 := by rfl
  have h4 : collatzT^[28] 822582094 = 131910527 := by rfl
  have h5 : collatzT^[28] 131910527 = 5140269989 := by rfl
  have h6 : collatzT^[28] 5140269989 = 22256142461 := by rfl
  have h7 : collatzT^[28] 22256142461 = 1189676369 := by rfl
  have h8 : collatzT^[28] 1189676369 = 785096 := by rfl
  have c2 := collatzT_chain h1 h2
  have c3 := collatzT_chain c2 h3
  have c4 := collatzT_chain c3 h4
  have c5 := collatzT_chain c4 h5
  have c6 := collatzT_chain c5 h6
  have c7 := collatzT_chain c6 h7
  have c8 := collatzT_chain c7 h8
  exact ⟨224, by rw [show (224 : ℕ) = 28 + (28 + (28 + (28 + (28 + (28 + (28 + 28))))))
      by norm_num, c8]; omega⟩

private lemma descend_1127871 : ∃ s : ℕ, collatzT^[s] 1127871 < 1127871 := by
  have h1 : collatzT^[28] 1127871 = 395556797 := by rfl
  have h2 : collatzT^[28] 395556797 = 190296287 := by rfl
  have h3 : collatzT^[28] 190296287 = 823937534 := by rfl
  have h4 : collatzT^[28] 823937534 = 10702358765 := by rfl
  have h5 : collatzT^[28] 10702358765 = 572082227 := by rfl
  have h6 : collatzT^[28] 572082227 = 30580001 := by rfl
  have h7 : collatzT^[16] 30580001 = 1020485 := by rfl
  have c2 := collatzT_chain h1 h2
  have c3 := collatzT_chain c2 h3
  have c4 := collatzT_chain c3 h4
  have c5 := collatzT_chain c4 h5
  have c6 := collatzT_chain c5 h6
  have c7 := collatzT_chain c6 h7
  exact ⟨184, by rw [show (184 : ℕ) = 16 + (28 + (28 + (28 + (28 + (28 + 28)))))
      by norm_num, c7]; omega⟩

private lemma checkAllQuots65536_sound (loopFuel r : ℕ) :
    ∀ (fuel start len : ℕ),
      checkAllQuots65536 loopFuel r fuel start len = true →
      ∀ q, start ≤ q → q < start + len → 1 < 65536 * q + r →
        ∃ s : ℕ, collatzT^[s] (65536 * q + r) < 65536 * q + r := by
  intro fuel
  induction fuel with
  | zero =>
    intro start len h q h1 h2 _
    simp only [checkAllQuots65536, beq_iff_eq] at h
    omega
  | succ fuel ih =>
    intro start len h q h1 h2 hn1
    by_cases h0 : len = 0
    · omega
    · by_cases h1len : len = 1
      · simp only [checkAllQuots65536, beq_iff_eq, h1len, ↓reduceIte] at h
        have hqs : q = start := by omega
        subst hqs
        by_cases h1126 : 65536 * q + r = 1126015
        · rw [h1126]
          exact descend_1126015
        · by_cases h1127 : 65536 * q + r = 1127871
          · rw [h1127]
            exact descend_1127871
          · have hfalse : (65536 * q + r ≤ 1 || 65536 * q + r == 1126015 ||
                65536 * q + r == 1127871) = false := by
              simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
              exact ⟨⟨by omega, h1126⟩, h1127⟩
            simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at h
            exact checkDescendLoop8_sound (65536 * q + r) loopFuel (65536 * q + r) h
      · simp only [checkAllQuots65536, beq_iff_eq, h0, h1len, ↓reduceIte, Bool.and_eq_true] at h
        by_cases hlt : q < start + len / 2
        · exact ih start (len / 2) h.1 q h1 hlt hn1
        · exact ih (start + len / 2) (len - len / 2) h.2 q (by omega) (by omega) hn1

/-- Soundness of `checkPrunedMod16`: any integer `n > 1` matching an accepted depth-`d`
residue class `r` below `65536 * qLen` strictly descends under `collatzT`. -/
theorem checkPrunedMod16_sound (loopFuel qFuel qLen : ℕ) :
    ∀ (rem d r : ℕ), 1 ≤ d → d + rem = 16 → r < 2 ^ d → r % 2 = 1 →
      checkPrunedMod16 loopFuel qFuel qLen rem d r = true →
      ∀ n : ℕ, 1 < n → n % 2 ^ d = r → n < 65536 * qLen →
        ∃ s : ℕ, collatzT^[s] n < n := by
  intro rem
  induction rem with
  | zero =>
    intro d r _ hd_eq hr_lt hr_odd hchk n hn1 hn_mod hn_lt
    have hd16 : d = 16 := by omega
    subst hd16
    simp only [checkPrunedMod16] at hchk
    by_cases hcert : certifiesDescent 14 16 r = true
    · have hn_odd : n % 2 = 1 := by
        have h2d : 2 ∣ 2 ^ 16 := dvd_pow_self 2 (by omega)
        have hm2 := congrArg (· % 2) hn_mod
        rw [Nat.mod_mod_of_dvd _ h2d] at hm2
        omega
      exact exists_collatzT_descent_of_hasDescent hn_odd
        (hasDescent_of_certifiesDescent hcert hn_mod hn1)
    · simp only [hcert, Bool.false_eq_true, ↓reduceIte] at hchk
      have h216 : 2 ^ 16 = 65536 := by norm_num
      rw [h216] at hn_mod hr_lt
      set q := n / 65536
      have hdecomp : 65536 * q + r = n := by
        have := (Nat.div_add_mod n 65536).symm
        omega
      have hq_lt : q < 0 + qLen := by omega
      have hn1' : 1 < 65536 * q + r := by omega
      rw [← hdecomp]
      exact checkAllQuots65536_sound loopFuel r qFuel 0 qLen hchk q (by omega) hq_lt hn1'
  | succ rem ih =>
    intro d r hd1 hd_sum hr_lt hr_odd hchk n hn1 hn_mod hn_lt
    simp only [checkPrunedMod16] at hchk
    by_cases hcert : certifiesDescent 14 d r = true
    · have hn_odd : n % 2 = 1 := by
        have h2d : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
        have hm2 := congrArg (· % 2) hn_mod
        rw [Nat.mod_mod_of_dvd _ h2d] at hm2
        omega
      exact exists_collatzT_descent_of_hasDescent hn_odd
        (hasDescent_of_certifiesDescent hcert hn_mod hn1)
    · simp only [hcert, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
      have hpow_succ : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
      have h2d_even : (2 ^ d) % 2 = 0 := by
        have h2d : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
        omega
      have hsplit : n % 2 ^ (d + 1) = r ∨ n % 2 ^ (d + 1) = r + 2 ^ d := by
        have hdiv := (Nat.div_add_mod (n / 2 ^ d) 2).symm
        have hndiv := (Nat.div_add_mod n (2 ^ d)).symm
        set q := n / 2 ^ d
        have hqmod : q % 2 = 0 ∨ q % 2 = 1 := by omega
        rcases hqmod with hq0 | hq1
        · left
          have heq : n = 2 ^ (d + 1) * (q / 2) + r := by
            calc
              n = 2 ^ d * q + n % 2 ^ d := hndiv
              _ = 2 ^ d * (2 * (q / 2) + q % 2) + r := by rw [← hdiv, hn_mod]
              _ = (2 * 2 ^ d) * (q / 2) + r := by rw [hq0]; ring
              _ = 2 ^ (d + 1) * (q / 2) + r := by rw [hpow_succ]
          have hr_lt2 : r < 2 ^ (d + 1) := by omega
          rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt2]
        · right
          have heq : n = 2 ^ (d + 1) * (q / 2) + (r + 2 ^ d) := by
            calc
              n = 2 ^ d * q + n % 2 ^ d := hndiv
              _ = 2 ^ d * (2 * (q / 2) + q % 2) + r := by rw [← hdiv, hn_mod]
              _ = (2 * 2 ^ d) * (q / 2) + (r + 2 ^ d) := by rw [hq1]; ring
              _ = 2 ^ (d + 1) * (q / 2) + (r + 2 ^ d) := by rw [hpow_succ]
          have hr_lt2 : r + 2 ^ d < 2 ^ (d + 1) := by omega
          rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt2]
      rcases hsplit with hn_l | hn_r
      · exact ih (d + 1) r (by omega) (by omega) (by omega) hr_odd hchk.1 n hn1 hn_l hn_lt
      · exact ih (d + 1) (r + 2 ^ d) (by omega) (by omega) (by omega) (by omega) hchk.2
          n hn1 hn_r hn_lt

/-- Combining two depth-`(d + 1)` verified children verifies their parent at depth `d`. -/
theorem checkPrunedMod16_step {loopFuel qFuel qLen rem d r : ℕ}
    (h1 : checkPrunedMod16 loopFuel qFuel qLen rem (d + 1) r = true)
    (h2 : checkPrunedMod16 loopFuel qFuel qLen rem (d + 1) (r + 2 ^ d) = true) :
    checkPrunedMod16 loopFuel qFuel qLen (rem + 1) d r = true := by
  simp only [checkPrunedMod16]
  split_ifs
  · rfl
  · simp [h1, h2]

end CollatzLab

end
