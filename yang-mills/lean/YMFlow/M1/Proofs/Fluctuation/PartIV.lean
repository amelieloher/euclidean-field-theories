module

public import YMFlow.M1.Proofs.Fluctuation.Poly
public import Mathlib.Data.Int.Lemmas
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.OneStep.OneStep05
public import YMFlow.Lib.Resolvent.Resolvent01

/-!
# Statement 4.9(iv): `J∇φ = ∇φ̄` (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow

theorem succ_ediv {a b : ℤ} (hb : 0 < b) (h : a % b + 1 < b) : (a + 1) / b = a / b := by
  have := (Int.ediv_emod_unique'' (a := a + 1) (b := b) (r := a % b + 1) (q := a / b) hb.ne').2
    ⟨by have := Int.emod_add_mul_ediv a b; linarith, by have := Int.emod_nonneg a hb.ne'; linarith,
      by rw [abs_of_pos hb]; exact h⟩
  exact this.1

theorem grad_bar_tree {b : ℕ} (hb : 1 ≤ b) (φ : Pt ℤ → ℝ) {e : Link ℤ} (he : inTree b e) :
    grad (Lib.Misc.bar b φ) e = 0 := by
  unfold grad Lib.Misc.bar Link.tgt
  rw [sub_eq_zero]
  congr 1
  funext α
  by_cases h : α = e.2
  · subst h
    simp only [Pi.add_apply, unit, Pi.single_eq_same]
    exact succ_ediv (by exact_mod_cast hb) he.1
  · simp [unit, h]

theorem bar_coarse {b : ℕ} (hb : 1 ≤ b) (φ : Pt ℤ → ℝ) (y : Pt ℤ) : Lib.Misc.bar b φ (coarseZ b y) = φ y := by
  unfold Lib.Misc.bar coarseZ
  congr 1
  funext α
  exact Int.mul_ediv_cancel_left _ (by exact_mod_cast (show b ≠ 0 by omega))

theorem pdist_unit_le (x : Pt ℤ) (i : Dir) : pdist (x + unit i) 0 ≤ pdist x 0 + 1 :=
  (pdist_triangle _ x _).trans (by
    rw [add_comm]
    exact add_le_add le_rfl (Lib.LatticeSym.pdist_le_of fun j => by
      simp only [Pi.add_apply, add_sub_cancel_left]; exact_mod_cast Lib.Misc.abs_unit_le i j))

theorem pdist_ediv_le {b : ℕ} (x : Pt ℤ) : pdist (fun α => x α / (b : ℤ)) 0 ≤ pdist x 0 :=
  Lib.LatticeSym.pdist_le_of fun j => by
    simp only [Pi.zero_apply, sub_zero]
    refine (Int.abs_ediv_le_abs _ _).trans ?_
    have := Lib.LatticeSym.abs_le_of_pdist_le (le_refl (pdist x 0)) j
    simpa using this

/-- The gradient of a polynomially growing function grows polynomially. -/
theorem grad_poly {φ : Pt ℤ → ℝ} {C : ℝ} {q : ℕ} (hφ : ∀ x, |φ x| ≤ C * pw q x) (e : Link ℤ) :
    |grad φ e| ≤ 2 * C * 2 ^ q * pw q e.1 := by
  unfold grad Link.tgt
  have hC : 0 ≤ C := le_trans (abs_nonneg _) ((hφ 0).trans (le_of_eq (by simp [pw, Lib.LatticeSym.pdist_self'])))
  have h1 := hφ (e.1 + unit e.2)
  have h2 := hφ e.1
  have h3 : pw q (e.1 + unit e.2) ≤ (1 + ((1 : ℕ) : ℝ)) ^ q * pw q e.1 :=
    pw_le_of (pdist_unit_le e.1 e.2)
  have hp := pw_pos q e.1
  have h4 : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
  norm_num at h3
  calc |φ (e.1 + unit e.2) - φ e.1| ≤ |φ (e.1 + unit e.2)| + |φ e.1| := abs_sub _ _
    _ ≤ C * (2 ^ q * pw q e.1) + C * pw q e.1 :=
        add_le_add (h1.trans (mul_le_mul_of_nonneg_left h3 hC)) h2
    _ ≤ 2 * C * 2 ^ q * pw q e.1 := by nlinarith [mul_nonneg hC hp.le]

theorem bar_poly {b : ℕ} {φ : Pt ℤ → ℝ} {C : ℝ} {q : ℕ} (hφ : ∀ x, |φ x| ≤ C * pw q x) (x : Pt ℤ) :
    |Lib.Misc.bar b φ x| ≤ C * pw q x := by
  have hC : 0 ≤ C := le_trans (abs_nonneg _) ((hφ 0).trans (le_of_eq (by simp [pw, Lib.LatticeSym.pdist_self'])))
  refine (hφ _).trans (mul_le_mul_of_nonneg_left ?_ hC)
  unfold pw
  have : (pdist (fun α => x α / (b : ℤ)) 0 : ℝ) ≤ pdist x 0 := by exact_mod_cast pdist_ediv_le x
  gcongr

/-- A kernel with weighted rows maps a polynomially bounded vector to a summable row. -/
theorem poly_summable {X : Kern} {β S Bv : ℝ} {q : ℕ} (hβ : 0 < β) (hX : Lib.OneStep.WRow X β S)
    {v : Link ℤ → ℝ} (hv : ∀ e, |v e| ≤ Bv * pw q e.1) (e : Link ℤ) :
    Summable (fun e' => |X e e' * v e'|) ∧ ∑' e', |X e e' * v e'| ≤ Bv * (S * Pq q β * pw q e.1) := by
  obtain ⟨hs, hle⟩ := poly_row q hβ hX e
  have hpt : ∀ e', |X e e' * v e'| ≤ Bv * (|X e e'| * pw q e'.1) := fun e' => by
    rw [abs_mul]
    calc |X e e'| * |v e'| ≤ |X e e'| * (Bv * pw q e'.1) := mul_le_mul_of_nonneg_left (hv e') (abs_nonneg _)
      _ = _ := by ring
  have hBv : 0 ≤ Bv := by
    have := (abs_nonneg _).trans (hv e)
    exact nonneg_of_mul_nonneg_left this (pw_pos q e.1)
  have h1 := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpt (hs.mul_left Bv)
  refine ⟨h1, (Summable.tsum_le_tsum hpt h1 (hs.mul_left Bv)).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hle hBv

theorem ttk_wrow (p : BlockParams) (hb : 1 ≤ p.b) : Lib.OneStep.WRow (ttk p) 1 (Real.exp (2 * Lib.Resolvent.RT p) * SttB p) :=
  fun e => by
    have hpt : ∀ e', Real.exp (1 * ldist e e') * |ttk p e e'| ≤ Real.exp (2 * Lib.Resolvent.RT p) * |ttk p e e'| :=
      fun e' => by
        by_cases h : ttk p e e' = 0
        · rw [h]; simp
        · have hr : (ldist e e' : ℝ) ≤ 2 * Lib.Resolvent.RT p := by exact_mod_cast ttk_range p h
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (abs_nonneg _)
    have hs := (ttk_row p hb e).1.mul_left (Real.exp (2 * Lib.Resolvent.RT p))
    have h1 := Summable.of_nonneg_of_le (fun _ => by positivity) hpt hs
    refine ⟨h1, (Summable.tsum_le_tsum hpt h1 hs).trans ?_⟩
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (ttk_row p hb e).2 (Real.exp_pos _).le

end YMFlow.M1.Fluctuation
