module

public import SigmaModel.Statements.Obs.Scalar
public import SigmaModel.Proofs.Obs.Fold.KernelAlgebra
public import SigmaModel.Proofs.Obs.Fold.BlockSupport
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Ring

/-! The normal equations and block translation covariance (L780, L815-L818). -/

public section

namespace SigmaModel.ObsFold

open scoped Matrix

variable {g : StepGrid} {A : ℕ → ℝ} {F : FormClass} {κ : Lattice → ℝ}
  {C : Lattice → Lattice → ℝ}

theorem conv_abs (h : IsForm F κ) : AbsBound (convKer κ) := by
  have hb (s : Finset Lattice) : ∑ x ∈ s, ‖κ x‖ ≤ F.upper := by
    refine (Finset.sum_le_sum fun x (_ : x ∈ s) => ?_).trans (h.decay s)
    rw [Real.norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (by
      exact mul_nonneg F.rate_pos.le (Real.sqrt_nonneg _)))
  have hs := summable_of_sum_le (fun x => norm_nonneg (κ x)) hb
  have hu := Real.tsum_le_of_sum_le (fun x => norm_nonneg (κ x)) hb
  refine ⟨max F.upper 0, max F.upper 0, le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · intro x
    let e : Lattice ≃ Lattice := Equiv.subRight x
    simpa only [zero_mul, Real.exp_zero, one_mul, convKer, Function.comp_def, e,
      Equiv.subRight_apply] using
      And.intro (e.summable_iff.mpr hs) ((e.tsum_eq _).le.trans (hu.trans (le_max_left _ _)))
  · intro y
    let e : Lattice ≃ Lattice := (Equiv.neg Lattice).trans (Equiv.addLeft y)
    have he (x : Lattice) : e x = y - x := by simp [e, sub_eq_add_neg]
    simpa only [zero_mul, Real.exp_zero, one_mul, convKer, Function.comp_def, he] using
      And.intro (e.summable_iff.mpr hs) ((e.tsum_eq _).le.trans (hu.trans (le_max_left _ _)))

theorem cov_abs (hc : g.IsCovariance κ C) : AbsBound C := by
  obtain ⟨a, B, ha, hb⟩ := hc.decay
  exact AbsBound.of_weighted ha.le (fun _ _ => Real.sqrt_nonneg _) hb

private theorem avg_row_sum (hg : g.IsLawful) (Y : Lattice) (f : Lattice → ℝ) :
    (∑' x, f x * g.avg Y x) =
      ∑ k ∈ g.block, f (g.mat *ᵥ Y + k) * g.weight k := by
  let e : Lattice ≃ Lattice := Equiv.addLeft (g.mat *ᵥ Y)
  rw [← e.tsum_eq (fun x => f x * g.avg Y x)]
  have h (k : Lattice) : g.avg Y (e k) = g.weight k := by
    have hd : e k - g.mat *ᵥ Y = k := by simp [e]
    rw [StepGrid.avg, hd]
  simp only [h]
  refine tsum_eq_sum (fun k hk => ?_)
  have hi : g.index k ≠ 0 := fun hz => hk ((mem_block hg k).mpr hz)
  simp [StepGrid.weight, StepGrid.rawWeight, hi]

theorem avg_abs (hg : g.IsRegular A) : AbsBound g.avg := by
  let r := max (A 0) 0
  have hb (k : Lattice) (hk : k ∉ g.block) : g.weight k = 0 := by
    have hi : g.index k ≠ 0 := fun hz => hk ((mem_block hg.lawful k).mpr hz)
    simp [StepGrid.weight, StepGrid.rawWeight, hi]
  have hs : Summable (fun x => ‖g.weight x‖) :=
    summable_of_ne_finset_zero (s := g.block) fun k hk => by rw [hb k hk, norm_zero]
  have hsum : (∑' x, ‖g.weight x‖) ≤ r := by
    rw [tsum_eq_sum (s := g.block) (fun k hk => by rw [hb k hk, norm_zero])]
    exact (by simpa [latticeDiff, Real.norm_eq_abs] using hg.diff_le [] g.block :
      ∑ x ∈ g.block, ‖g.weight x‖ ≤ A 0).trans (le_max_left _ _)
  refine ⟨r, r, le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · intro Y
    let e : Lattice ≃ Lattice := Equiv.subRight (g.mat *ᵥ Y)
    simpa only [zero_mul, Real.exp_zero, one_mul, StepGrid.avg, Function.comp_def, e,
      Equiv.subRight_apply] using
      And.intro (e.summable_iff.mpr hs) ((e.tsum_eq _).le.trans hsum)
  · intro x
    have ho (Y : Lattice) (hY : Y ≠ g.index x) : ‖g.avg Y x‖ = 0 := by
      rw [avg_eq_zero_of_index_ne hg.lawful hY.symm, norm_zero]
    simp only [zero_mul, Real.exp_zero, one_mul]
    refine ⟨summable_of_ne_finset_zero (s := {g.index x}) (by simpa using ho), ?_⟩
    rw [tsum_eq_single (g.index x) ho]
    exact (hs.le_tsum _ (fun y _ => norm_nonneg (g.weight y))).trans hsum

theorem precision_eq (hg : g.IsLawful) :
    g.precision κ = fun x y => convKer κ x y + kerMul (kerT g.avg) g.avg x y := by
  funext x y
  simp only [StepGrid.precision, kerMul, kerT]
  rw [tsum_eq_single (g.index x)]
  · by_cases h : g.index x = g.index y
    · simp [h]
    · simp [h, avg_eq_zero_of_index_ne hg (Ne.symm h)]
  · intro Y hY
    simp [avg_eq_zero_of_index_ne hg hY.symm]

theorem precision_abs (hg : g.IsRegular A) (hκ : IsForm F κ) :
    AbsBound (g.precision κ) := by
  rw [precision_eq hg.lawful]
  exact (conv_abs hκ).add ((avg_abs hg).transpose.mul (avg_abs hg)).2

theorem pred_eq (hg : g.IsLawful) : g.pred C = kerMul C (kerT g.avg) := by
  funext x Y
  exact (avg_row_sum hg Y (C x)).symm

theorem avg_translate (g : StepGrid) (Z Y x : Lattice) :
    g.avg (Y + Z) (x + g.mat *ᵥ Z) = g.avg Y x := by
  simp [StepGrid.avg, Matrix.mulVec_add, add_sub_add_right_eq_sub]

private theorem precision_translate (hg : g.IsLawful) (Z x y : Lattice) :
    g.precision κ (x + g.mat *ᵥ Z) (y + g.mat *ᵥ Z) = g.precision κ x y := by
  simp only [StepGrid.precision, convKer, add_sub_add_right_eq_sub, hg.index_add,
    add_left_inj, avg_translate]

private theorem shift_mul (t : Lattice) (K J : Lattice → Lattice → ℝ) (x z : Lattice) :
    kerMul (fun x y => K (x + t) (y + t)) (fun y z => J (y + t) (z + t)) x z =
      kerMul K J (x + t) (z + t) :=
  (Equiv.addRight t).tsum_eq fun y => K (x + t) y * J y (z + t)

private theorem shift_abs (C : Lattice → Lattice → ℝ) (t : Lattice) (h : AbsBound C) :
    AbsBound (fun x y => C (x + t) (y + t)) := by
  obtain ⟨r, c, hr, hc, hb⟩ := h
  refine ⟨r, c, hr, hc, ?_⟩
  simp only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul] at hb ⊢
  let e : Lattice ≃ Lattice := Equiv.addRight t
  constructor
  · intro x
    have he : Summable ((fun y => ‖C (x + t) y‖) ∘ e) :=
      e.summable_iff.mpr (hb.1 (x + t)).1
    exact ⟨he, (e.tsum_eq (fun y => ‖C (x + t) y‖)).le.trans (hb.1 (x + t)).2⟩
  · intro y
    have he : Summable ((fun x => ‖C x (y + t)‖) ∘ e) :=
      e.summable_iff.mpr (hb.2 (y + t)).1
    exact ⟨he, (e.tsum_eq (fun x => ‖C x (y + t)‖)).le.trans (hb.2 (y + t)).2⟩

theorem cov_translate (hg : g.IsRegular A) (hκ : IsForm F κ) (hc : g.IsCovariance κ C)
    (Z x y : Lattice) : C (x + g.mat *ᵥ Z) (y + g.mat *ᵥ Z) = C x y := by
  classical
  let t := g.mat *ᵥ Z
  let D (x y : Lattice) := C (x + t) (y + t)
  have hD : AbsBound D := shift_abs C t (cov_abs hc)
  have hleft : kerMul D (g.precision κ) = kerOne := by
    funext x y
    have he : (fun u v => g.precision κ (u + t) (v + t)) = g.precision κ :=
      funext fun u => funext fun v => precision_translate hg.lawful Z u v
    rw [← he]
    change kerMul (fun u v => C (u + t) (v + t))
      (fun u v => g.precision κ (u + t) (v + t)) x y = _
    rw [shift_mul]
    simp [hc.left, kerOne]
  have he : D = C := calc
    D = kerMul D kerOne := (kerMul_one_right D).symm
    _ = kerMul D (kerMul (g.precision κ) C) := by rw [hc.right]
    _ = kerMul (kerMul D (g.precision κ)) C :=
      (kerMul_assoc hD (precision_abs hg hκ) (cov_abs hc)).symm
    _ = C := by rw [hleft, kerMul_one_left]
  exact congrFun (congrFun he x) y

theorem next_eq (hg : g.IsRegular A) (hκ : IsForm F κ) (hc : g.IsCovariance κ C)
    (Y Z : Lattice) : kerMul g.avg (g.pred C) Y Z =
      kerOne Y Z - convKer (g.nextForm C) Y Z := by
  classical
  have hP (k : Lattice) : g.pred C (g.mat *ᵥ Y + k) Z = g.pred C k (Z - Y) := by
    unfold StepGrid.pred
    apply Finset.sum_congr rfl
    intro u _
    rw [Matrix.mulVec_sub]
    have h := cov_translate hg hκ hc Y k ((g.mat *ᵥ Z - g.mat *ᵥ Y) + u)
    have he : g.mat *ᵥ Z - g.mat *ᵥ Y + u + g.mat *ᵥ Y = g.mat *ᵥ Z + u := by abel
    rw [he, add_comm k] at h
    exact congrArg (· * g.weight u) h
  have hh := avg_row_sum (g := g) hg.lawful Y (fun x => g.pred C x Z)
  simp only [mul_comm (g.pred C _ _), hP] at hh
  change kerMul g.avg (g.pred C) Y Z = _ at hh
  rw [hh]
  have he : (Z - Y = 0) ↔ Y = Z := by rw [sub_eq_zero, eq_comm]
  simp only [convKer, StepGrid.nextForm, kerOne, he]
  by_cases h : Y = Z <;> simp [h]

end SigmaModel.ObsFold

namespace SigmaModel

open ObsFold

theorem NormalEquations.proof : NormalEquations.Stmt := by
  intro A F g hg κ C hκ hc
  let K := convKer κ
  let P := g.pred C
  let Q := g.avg
  let Q' := kerT Q
  let R := kerMul Q' Q
  let H := g.precision κ
  let K' := convKer (g.nextForm C)
  have hK : AbsBound K := conv_abs hκ
  have hQ : AbsBound Q := avg_abs hg
  have hQ' : AbsBound Q' := hQ.transpose
  have hR : AbsBound R := (hQ'.mul hQ).2
  have hC : AbsBound C := cov_abs hc
  have hH : AbsBound H := precision_abs hg hκ
  have hp : P = kerMul C Q' := pred_eq hg.lawful
  have hP : AbsBound P := by rw [hp]; exact (hC.mul hQ').2
  have hK' : AbsBound K' := by
    have hQP := (hQ.mul hP).2
    have hNeg : AbsBound (fun x y => -kerMul Q P x y) := by
      obtain ⟨r, c, hr, hc', h⟩ := hQP
      exact ⟨r, c, hr, hc', by simpa only [Bg.KernelBound, norm_neg] using h⟩
    have hEq : K' = fun x y => kerOne x y + -kerMul Q P x y := by
      funext x y
      have h := next_eq hg hκ hc x y
      change kerMul Q P x y = kerOne x y - K' x y at h
      linarith
    rw [hEq]
    exact absBound_one.add hNeg
  have hprec : H = fun x y => K x y + R x y := precision_eq hg.lawful
  have hsplit : kerOne = fun x y => K' x y + kerMul Q P x y := by
    funext x y
    have h := next_eq hg hκ hc x y
    change kerMul Q P x y = kerOne x y - K' x y at h
    linarith
  have hHP : kerMul H P = Q' := by
    rw [hp, ← kerMul_assoc hH hC hQ', hc.right, kerMul_one_left]
  have hHC : kerMul C H = kerOne := hc.left
  have h₁ : kerMul K P = kerMul Q' K' := by
    funext x y
    have hL := congrFun (congrFun (kerMul_add_left hK hR hP) x) y
    rw [← hprec, hHP] at hL
    have hR' := congrFun (congrFun (kerMul_add_right hQ' hK' (hQ.mul hP).2) x) y
    rw [← hsplit, kerMul_one_right, ← kerMul_assoc hQ' hQ hP] at hR'
    linarith
  have h₂ : kerMul K' Q = kerMul (kerMul Q C) K := by
    have h := calc
      Q = kerMul Q kerOne := (kerMul_one_right Q).symm
      _ = kerMul (kerMul Q C) H := by rw [kerMul_assoc hQ hC hH, hHC]
    funext x y
    have hL := congrFun (congrFun (kerMul_add_left hK' (hQ.mul hP).2 hQ) x) y
    rw [← hsplit, kerMul_one_left] at hL
    have hR' := congrFun (congrFun (kerMul_add_right (hQ.mul hC).2 hK hR) x) y
    rw [← hprec, ← h] at hR'
    change Q x y = kerMul (kerMul Q C) K x y +
      kerMul (kerMul Q C) (kerMul Q' Q) x y at hR'
    rw [← kerMul_assoc (hQ.mul hC).2 hQ' hQ, kerMul_assoc hQ hC hQ', ← hp] at hR'
    linarith
  exact ⟨h₁, h₂, next_eq hg hκ hc, hHP, hp⟩

end SigmaModel

