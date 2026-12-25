/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import CollatzLab.ConditionalABC.Core.CycleEquation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Linear-Form Lower Bound Interface and Valley Bounds for `qx + d` `m`-Cycles

This module provides:
1. `BakerLog2qBound q C_B D`: pure `Prop` interface for a Baker lower bound
   `C_B / N ^ D ≤ L * log 2 - N * log q` whenever `2 ≤ N` and `q ^ N < 2 ^ L`.
2. `qx_mcycle_prod_bounds` and `qx_mcycle_linear_form_lt`: exact exponential product and
   logarithmic linear-form upper bounds for `qx + d` `m`-cycles.
3. `qx_mcycle_x_lt_two_pow`: elementary Baker-free bound
   `xmin < m * d * 2 ^ L` (for all odd `q ≥ 3`, odd `d ≥ 1`, `gcd(q, d) = 1`).
4. `qx_mcycle_x_lt_baker_poly`: Baker-combined polynomial valley bound
   `xmin < m * d * N ^ D / C_B`.
-/

@[expose] public section

set_option autoImplicit false

namespace CollatzLab.ConditionalABC.Core

/-- Pure `Prop` interface for a polynomial Baker lower bound on `|L log 2 - N log q|`:
for all `N ≥ 2` and `L` with `q ^ N < 2 ^ L`, `C_B / N ^ D ≤ L * log 2 - N * log q`. -/
def BakerLog2qBound (q : ℕ) (C_B : ℝ) (D : ℕ) : Prop :=
  ∀ N L : ℕ, 2 ≤ N → q ^ N < 2 ^ L →
    C_B / (N : ℝ) ^ D ≤ (L : ℝ) * Real.log 2 - (N : ℝ) * Real.log q

private lemma prod_x_next_eq {m : ℕ} (hm : 1 ≤ m) (x : Fin m → ℕ) :
    ∏ i : Fin m, x ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ = ∏ i : Fin m, x i := by
  refine Finset.prod_bij (fun i _ => (⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ : Fin m))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a _ b _ hab
    simp only [Fin.mk.injEq] at hab
    ext
    have ha := a.isLt
    have hb := b.isLt
    by_cases ha1 : a.val + 1 = m <;> by_cases hb1 : b.val + 1 = m
    · omega
    · rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hab; omega
    · rw [hb1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hab; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hab; omega
  · intro b _
    by_cases hb0 : b.val = 0
    · refine ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      ext; simp [hb0, Nat.sub_add_cancel hm]
    · refine ⟨⟨b.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      ext; simp [Nat.sub_add_cancel (by omega : 1 ≤ b.val), Nat.mod_eq_of_lt b.isLt]

/-- Generalized exponential product inequalities for any `qx + d` `m`-cycle whose valleys satisfy
`∀ i, xmin ≤ x i` (`1 ≤ xmin`). -/
theorem qx_mcycle_prod_bounds {q d m : ℕ} {x ks bs : Fin m → ℕ}
    (hc : IsQxMCycle q d m x ks bs) {xmin : ℕ} (hxmin : 1 ≤ xmin) (hmin : ∀ i, xmin ≤ x i) :
    q ^ qxMCycleN ks < 2 ^ qxMCycleL ks bs ∧
      2 ^ qxMCycleL ks bs * xmin ^ m < q ^ qxMCycleN ks * (xmin + d) ^ m := by
  have hm := hc.hm
  have hd_pos : 1 ≤ d := by have := hc.hd_odd; omega
  have hqm2 : 1 ≤ q - 2 := by have := hc.hq3; omega
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let next : Fin m → Fin m := fun i => ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩
  have hblk_lo : ∀ i : Fin m, q ^ (ks i) * x i < 2 ^ (ks i + bs i) * x (next i) := by
    intro i
    have heq := qx_mcycle_block_eq hc i
    have hki := hc.hk i
    have h2q : 2 ^ (ks i) < q ^ (ks i) :=
      Nat.pow_lt_pow_left (by have := hc.hq3; omega) (by omega)
    have hd2q : d * 2 ^ (ks i) < d * q ^ (ks i) := Nat.mul_lt_mul_of_pos_left h2q hd_pos
    have hstrict : (q - 2) * q ^ (ks i) * x i < (q - 2) * (2 ^ (ks i + bs i) * x (next i)) := by
      dsimp [next]; nlinarith
    have h1 : (q - 2) * (q ^ (ks i) * x i) < (q - 2) * (2 ^ (ks i + bs i) * x (next i)) := by
      linarith
    exact Nat.lt_of_mul_lt_mul_left h1
  have hblk_hi : ∀ i : Fin m,
      2 ^ (ks i + bs i) * x (next i) * xmin < q ^ (ks i) * x i * (xmin + d) := by
    intro i
    have heq := qx_mcycle_block_eq hc i
    have hxi := hmin i
    have hd2_pos : 0 < d * 2 ^ (ks i) := Nat.mul_pos hd_pos (by positivity)
    have hstep0 : (q - 2) * 2 ^ (ks i + bs i) * x (next i) <
        (q - 2) * q ^ (ks i) * x i + d * q ^ (ks i) := by
      dsimp [next]; omega
    have hqm2_d : d * q ^ (ks i) ≤ (q - 2) * d * q ^ (ks i) := by
      have := Nat.mul_le_mul_right (d * q ^ (ks i)) hqm2
      linarith
    have hstep1' : (q - 2) * (2 ^ (ks i + bs i) * x (next i)) <
        (q - 2) * (q ^ (ks i) * (x i + d)) := by
      have hmid : (q - 2) * q ^ (ks i) * x i + d * q ^ (ks i) ≤
          (q - 2) * q ^ (ks i) * x i + (q - 2) * d * q ^ (ks i) := by omega
      have hlt := lt_of_lt_of_le hstep0 hmid
      linarith
    have hstep1 : 2 ^ (ks i + bs i) * x (next i) < q ^ (ks i) * (x i + d) :=
      Nat.lt_of_mul_lt_mul_left hstep1'
    have hmul1 := Nat.mul_lt_mul_of_pos_right hstep1 hxmin
    have hcross : (x i + d) * xmin ≤ x i * (xmin + d) := by nlinarith
    have hmul2 : q ^ (ks i) * ((x i + d) * xmin) ≤ q ^ (ks i) * (x i * (xmin + d)) :=
      Nat.mul_le_mul_left _ hcross
    nlinarith
  have hprod_x_pos : 0 < ∏ i : Fin m, x i := Finset.prod_pos fun i _ => hc.hx i
  have hprod_lo := Finset.prod_lt_prod_of_nonempty₀
    (fun i _ => Nat.mul_pos (by have := hc.hq3; positivity) (hc.hx i))
    (fun i _ => hblk_lo i) hne
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, prod_x_next_eq hm x] at hprod_lo
  have hq_lt_2 : q ^ qxMCycleN ks < 2 ^ qxMCycleL ks bs :=
    (Nat.mul_lt_mul_right hprod_x_pos).mp hprod_lo
  have hprod_hi := Finset.prod_lt_prod_of_nonempty₀
    (fun i _ => Nat.mul_pos (Nat.mul_pos (by positivity) (hc.hx (next i))) hxmin)
    (fun i _ => hblk_hi i) hne
  have hlhs : ∏ i : Fin m, (2 ^ (ks i + bs i) * x (next i) * xmin) =
      (2 ^ qxMCycleL ks bs * xmin ^ m) * ∏ i : Fin m, x i := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      prod_x_next_eq hm x, Finset.prod_const, Finset.card_fin]
    dsimp [qxMCycleL]; ring
  have hrhs : ∏ i : Fin m, (q ^ (ks i) * x i * (xmin + d)) =
      (q ^ qxMCycleN ks * (xmin + d) ^ m) * ∏ i : Fin m, x i := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.prod_const, Finset.card_fin]
    dsimp [qxMCycleN]; ring
  rw [hlhs, hrhs] at hprod_hi
  exact ⟨hq_lt_2, (Nat.mul_lt_mul_right hprod_x_pos).mp hprod_hi⟩

/-- Real logarithmic linear-form upper bound for any `qx + d` `m`-cycle:
`L * log 2 - N * log q < m * d / xmin`. -/
theorem qx_mcycle_linear_form_lt {q d m : ℕ} {x ks bs : Fin m → ℕ}
    (hc : IsQxMCycle q d m x ks bs) {xmin : ℕ} (hxmin : 1 ≤ xmin) (hmin : ∀ i, xmin ≤ x i) :
    (qxMCycleL ks bs : ℝ) * Real.log 2 - (qxMCycleN ks : ℝ) * Real.log q <
      (m * d : ℝ) / (xmin : ℝ) := by
  have hprod := (qx_mcycle_prod_bounds hc hxmin hmin).2
  have hR : ((2 ^ qxMCycleL ks bs * xmin ^ m : ℕ) : ℝ) <
      ((q ^ qxMCycleN ks * (xmin + d) ^ m : ℕ) : ℝ) := by exact_mod_cast hprod
  push_cast at hR
  have hxmin_pos : (0 : ℝ) < (xmin : ℝ) := by exact_mod_cast hxmin
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by have := hc.hq3; omega : 1 ≤ q)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by have := hc.hd_odd; omega : 1 ≤ d)
  have hlog := Real.log_lt_log (by positivity) hR
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hratio : Real.log ((xmin : ℝ) + d) - Real.log xmin ≤ (d : ℝ) / xmin := by
    rw [← Real.log_div (by positivity) (by positivity)]
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((xmin : ℝ) + d) / xmin)
    have h2 : ((xmin : ℝ) + d) / xmin - 1 = (d : ℝ) / xmin := by field_simp; ring
    linarith
  have hmul : (m : ℝ) * (Real.log ((xmin : ℝ) + d) - Real.log (xmin : ℝ)) ≤
      (m * d : ℝ) / (xmin : ℝ) := by
    calc
      (m : ℝ) * (Real.log ((xmin : ℝ) + d) - Real.log (xmin : ℝ))
        ≤ (m : ℝ) * ((d : ℝ) / xmin) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (m * d : ℝ) / xmin := by ring
  linarith

/-- Elementary Baker-free valley upper bound for any `qx + d` `m`-cycle:
`xmin < m * d * 2 ^ L`. -/
theorem qx_mcycle_x_lt_two_pow {q d m : ℕ} {x ks bs : Fin m → ℕ}
    (hc : IsQxMCycle q d m x ks bs) {xmin : ℕ} (hxmin : 1 ≤ xmin) (hmin : ∀ i, xmin ≤ x i) :
    (xmin : ℝ) < (m * d : ℝ) * (2 : ℝ) ^ qxMCycleL ks bs := by
  set N := qxMCycleN ks
  set L := qxMCycleL ks bs
  have hq_lt_2 : q ^ N < 2 ^ L := (qx_mcycle_prod_bounds hc hxmin hmin).1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by have := hc.hq3; omega : 1 ≤ q)
  have hgap : (1 : ℝ) / (2 : ℝ) ^ L ≤ (L : ℝ) * Real.log 2 - (N : ℝ) * Real.log q := by
    have hratio_pos : (0 : ℝ) < (2 : ℝ) ^ L / (q : ℝ) ^ N := by positivity
    have hsub : (1 : ℝ) / (2 : ℝ) ^ L ≤ 1 - (q : ℝ) ^ N / (2 : ℝ) ^ L := by
      have hle : (q : ℝ) ^ N + 1 ≤ (2 : ℝ) ^ L := by exact_mod_cast hq_lt_2
      rw [one_sub_div (by positivity)]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hlog_inv : 1 - (q : ℝ) ^ N / (2 : ℝ) ^ L ≤
        Real.log ((2 : ℝ) ^ L / (q : ℝ) ^ N) := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hratio_pos)
      rw [Real.log_inv, inv_div] at h1
      linarith
    have hlog_eq : Real.log ((2 : ℝ) ^ L / (q : ℝ) ^ N) =
        (L : ℝ) * Real.log 2 - (N : ℝ) * Real.log q := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    linarith
  have hup := qx_mcycle_linear_form_lt hc hxmin hmin
  have hlt : (1 : ℝ) / (2 : ℝ) ^ L < (m * d : ℝ) / (xmin : ℝ) := lt_of_le_of_lt hgap hup
  have hxmin_pos : (0 : ℝ) < (xmin : ℝ) := by exact_mod_cast hxmin
  have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have := (div_lt_div_iff₀ h2L_pos hxmin_pos).mp hlt
  linarith

/-- Baker-combined polynomial valley upper bound for any `qx + d` `m`-cycle:
`xmin < m * d * N ^ D / C_B`. -/
theorem qx_mcycle_x_lt_baker_poly {C_B : ℝ} {D q d m : ℕ} {x ks bs : Fin m → ℕ}
    (hc : IsQxMCycle q d m x ks bs) (hCB : 0 < C_B) (hbaker : BakerLog2qBound q C_B D)
    (hN2 : 2 ≤ qxMCycleN ks) {xmin : ℕ} (hxmin : 1 ≤ xmin) (hmin : ∀ i, xmin ≤ x i) :
    (xmin : ℝ) < (m * d : ℝ) * (qxMCycleN ks : ℝ) ^ D / C_B := by
  set N := qxMCycleN ks
  set L := qxMCycleL ks bs
  have hq_lt_2 : q ^ N < 2 ^ L := (qx_mcycle_prod_bounds hc hxmin hmin).1
  have hlin_lo := hbaker N L hN2 hq_lt_2
  have hlin_hi := qx_mcycle_linear_form_lt hc hxmin hmin
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hxmin_pos : (0 : ℝ) < (xmin : ℝ) := by exact_mod_cast hxmin
  have hlt : C_B / (N : ℝ) ^ D < (m * d : ℝ) / (xmin : ℝ) := lt_of_le_of_lt hlin_lo hlin_hi
  rw [lt_div_iff₀ hCB]
  have hmul2 := mul_lt_mul_of_pos_right hlt
    (by positivity : (0 : ℝ) < (N : ℝ) ^ D * (xmin : ℝ))
  have hl : C_B / (N : ℝ) ^ D * ((N : ℝ) ^ D * (xmin : ℝ)) = (xmin : ℝ) * C_B := by field_simp
  have hr : (m * d : ℝ) / (xmin : ℝ) * ((N : ℝ) ^ D * (xmin : ℝ)) =
      (m * d : ℝ) * (N : ℝ) ^ D := by field_simp
  linarith

end CollatzLab.ConditionalABC.Core
