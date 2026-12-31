module

public import YMFlow.M1.Proofs.Taylor.Lik2
public import YMFlow.M1.Defs.Derivs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Dimension.Finite
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Taylor.Taylor03

/-!
# Bounds for the likelihood function (for Statement 6.5)

For `‖s w‖ ≤ δ₀/8`: `likFun_i(s, ·)` is `C²` near `w`, with `|D likFun (w) u| ≤ C s ‖w‖²` and
`|D² likFun (w)(u', u)| ≤ C s ‖w‖`, `C` depending on `K` only.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Taylor

variable {N : ℕ} {ε : ℝ}

theorem sqDiff_contDiffAt {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ι : Type*} [Fintype ι] (φ : ι → W → ℝ) {v : W} (hd : ∀ j, ContDiffAt ℝ 2 (φ j) v) :
    ContDiffAt ℝ 2 (sqDiff φ) v := by
  unfold sqDiff
  exact ContDiffAt.sum fun j _ =>
    ((hd j).pow 2).sub ((fderiv ℝ (φ j) 0).contDiff.contDiffAt.pow 2)

variable {K : Construction N ε}

theorem likFun_contDiffAt (hSU : Facts.SU.Stmt N) (hEB : Facts.Calc.ExpBoundsStmt N) (i : Dir) (s : ℝ)
    {w : Wp K} (hw : ‖s • w‖ < K.δ₀ / 4) : ContDiffAt ℝ 2 (likFun K i s) w := by
  have hn : ‖(s • w).1‖ < K.δ₀ / 4 := lt_of_le_of_lt (norm_fst_le _) hw
  have h1 : ContDiffAt ℝ 2 (sqDiff (phi K i)) (s • w) :=
    sqDiff_contDiffAt _ fun j => phi_contDiffAt K hSU hEB i j hn
  have h2 : ContDiffAt ℝ 2 (fun y : Wp K => sqDiff (phi K i) (s • y)) w :=
    ContDiffAt.comp (g := sqDiff (phi K i)) (f := fun y : Wp K => s • y) w h1
      ((contDiff_const_smul s).contDiffAt)
  unfold likFun
  exact contDiffAt_const.mul (contDiffAt_const.mul h2)

theorem likFun_eq (i : Dir) (s : ℝ) :
    likFun K i s = fun y => (s⁻¹ ^ 2 * (2 * (N : ℝ))⁻¹) * sqDiff (phi K i) (s • y) := by
  funext y; unfold likFun; ring

theorem ar1 {s r a Nn P Q T : ℝ} (hs : 0 < s) (hN : 0 < Nn) (ha0 : 0 ≤ a) (ha : a ≤ r)
    (hQP : Q ≤ P) (hQ0 : 0 ≤ Q) (hT : T ≤ Q * (s * a) ^ 2) :
    s⁻¹ ^ 2 * (2 * Nn)⁻¹ * s * T ≤ (2 * Nn)⁻¹ * P * s * r ^ 2 := by
  have h1 : s⁻¹ ^ 2 * (2 * Nn)⁻¹ * s * T ≤ s⁻¹ ^ 2 * (2 * Nn)⁻¹ * s * (Q * (s * a) ^ 2) := by
    gcongr
  have h2 : s⁻¹ ^ 2 * (2 * Nn)⁻¹ * s * (Q * (s * a) ^ 2) = (2 * Nn)⁻¹ * Q * s * a ^ 2 := by
    field_simp
  have h3 : a ^ 2 ≤ r ^ 2 := by gcongr
  rw [h2] at h1
  refine h1.trans ?_
  have : 0 ≤ (2 * Nn)⁻¹ * s := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hQP this, mul_le_mul_of_nonneg_left h3 (mul_nonneg this hQ0)]

theorem ar2 {s r a Nn P T : ℝ} (hs : 0 < s) (hN : 0 < Nn) (hr : 1 ≤ r) (ha : a ≤ r)
    (hP : 0 ≤ P) (hT : T ≤ P * (s * a)) :
    s⁻¹ ^ 2 * (2 * Nn)⁻¹ * s ^ 2 * T ≤ (2 * Nn)⁻¹ * P * s * r ^ 2 := by
  have h1 : s⁻¹ ^ 2 * (2 * Nn)⁻¹ * s ^ 2 * T ≤ s⁻¹ ^ 2 * (2 * Nn)⁻¹ * s ^ 2 * (P * (s * a)) := by
    gcongr
  have h2 : s⁻¹ ^ 2 * (2 * Nn)⁻¹ * s ^ 2 * (P * (s * a)) = (2 * Nn)⁻¹ * P * s * a := by
    field_simp
  rw [h2] at h1
  refine h1.trans ?_
  have : 0 ≤ (2 * Nn)⁻¹ * P * s := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (ha.trans (by nlinarith : r ≤ r ^ 2)) this]

/-- The bounds of the first two derivatives of the likelihood function. -/
theorem likFun_bounds (hSU : Facts.SU.Stmt N) (hEB : Facts.Calc.ExpBoundsStmt N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Dir) (s r : ℝ) (w : Wp K), 0 < s → 1 ≤ r → ‖w‖ ≤ r → s * r ≤ K.δ₀ / 8 →
      (∀ u : Wp K, ‖u‖ ≤ 1 → |iteratedFDeriv ℝ 1 (likFun K i s) w ![u]| ≤ C * s * r ^ 2) ∧
      (∀ u u' : Wp K, ‖u‖ ≤ 1 → ‖u'‖ ≤ 1 →
        |iteratedFDeriv ℝ 2 (likFun K i s) w ![u, u']| ≤ C * s * r ^ 2) := by
  obtain ⟨M1, M2, hM1, hM2, hB⟩ := phi_bounds_exist K hSU hEB
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (by have := K.two_le_N; omega)
  refine ⟨(2 * (N : ℝ))⁻¹ * (Fintype.card (Lib.Misc.Idx N) * (6 * M1 * M2)), by positivity, ?_⟩
  intro i s r w hs hr hw hsr
  have hsw : ‖s • w‖ ≤ s * r := by
    rw [norm_smul, Real.norm_of_nonneg hs.le]; exact mul_le_mul_of_nonneg_left hw hs.le
  have hR : ‖s • w‖ ≤ K.δ₀ / 8 := hsw.trans hsr
  have hd : ∀ j, ∀ x ∈ Metric.closedBall (0 : Wp K) (K.δ₀ / 8), ContDiffAt ℝ 2 (phi K i j) x :=
    fun j x hx => phi_contDiffAt K hSU hEB i j (by
      have : ‖x.1‖ ≤ K.δ₀ / 8 := (norm_fst_le x).trans (by simpa using hx)
      linarith [K.δ₀_pos])
  have hg2 : ContDiffAt ℝ 2 (sqDiff (phi K i)) (s • w) :=
    sqDiff_contDiffAt _ fun j => hd j _ (by simpa using hR)
  have hg1 : ContDiffAt ℝ 1 (sqDiff (phi K i)) (s • w) := hg2.of_le (by norm_num)
  have h0 : ∀ j, phi K i j 0 = 0 := phi_zero K i
  have hB' : ∀ j, Bounded2 (phi K i j) (K.δ₀ / 8) M1 M2 := fun j => hB i j
  have hcs : 0 < s⁻¹ ^ 2 * (2 * (N : ℝ))⁻¹ := by positivity
  have hr0 : 0 < r := by linarith
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg _
  have hsw' : ‖s • w‖ = s * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le]
  have hcd : (0 : ℝ) ≤ Fintype.card (Lib.Misc.Idx N) := Nat.cast_nonneg _
  have hQP : (Fintype.card (Lib.Misc.Idx N) : ℝ) * (4 * M1 * M2) ≤ Fintype.card (Lib.Misc.Idx N) * (6 * M1 * M2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hM1 hM2]) hcd
  have hQ0 : 0 ≤ (Fintype.card (Lib.Misc.Idx N) : ℝ) * (4 * M1 * M2) := by positivity
  have hP0 : 0 ≤ (Fintype.card (Lib.Misc.Idx N) : ℝ) * (6 * M1 * M2) := by positivity
  constructor
  · intro u hu
    rw [likFun_eq, Lib.Taylor.iter_scale _ _ _ hg1, pow_one, iteratedFDeriv_one_apply]
    have h := sqDiff_first' (phi K i) hd h0 hB' (v := s • w) (by simpa using hR) hu
    simp only [Matrix.cons_val_zero]
    rw [abs_mul, abs_mul, abs_of_pos hcs, abs_of_pos hs]
    have hT : |fderiv ℝ (sqDiff (phi K i)) (s • w) u| ≤
        (Fintype.card (Lib.Misc.Idx N) * (4 * M1 * M2)) * (s * ‖w‖) ^ 2 := by
      refine h.trans (le_of_eq ?_)
      rw [hsw']; ring
    have := ar1 (s := s) (r := r) (a := ‖w‖) (Nn := (N : ℝ)) hs hN hw0 hw hQP hQ0 hT
    calc _ ≤ _ := this
      _ = _ := by ring
  · intro u u' hu hu'
    rw [likFun_eq, Lib.Taylor.iter_scale _ _ _ hg2]
    have h := sqDiff_second' (phi K i) hd h0 hB' (v := s • w) (by simpa using hR) (u := u')
      (u' := u) hu' hu
    rw [abs_mul, abs_mul, abs_of_pos hcs, abs_pow, abs_of_pos hs]
    have hT : |iteratedFDeriv ℝ 2 (sqDiff (phi K i)) (s • w) ![u, u']| ≤
        (Fintype.card (Lib.Misc.Idx N) * (6 * M1 * M2)) * (s * ‖w‖) := by
      refine h.trans (le_of_eq ?_)
      rw [hsw']; ring
    have := ar2 (s := s) (r := r) (a := ‖w‖) (Nn := (N : ℝ)) hs hN hr hw hP0 hT
    calc _ ≤ _ := this
      _ = _ := by ring

end YMFlow.M1.Taylor
