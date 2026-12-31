module

public import SigmaModel.Proofs.Spin.Linear.Selected
public import SigmaModel.Proofs.Spin.Contraction.HarmonicReadout
public import SigmaModel.Proofs.Spin.Contraction.ChartAction
public import SigmaModel.Proofs.Spin.SameAncestor.Sharp
public import SigmaModel.Proofs.Spin.Prediction.Coordinates
public import SigmaModel.Proofs.Spin.SameAncestor.Transfer

/-! L3673–L3675: bounded differentiable scalar tests of the signed companion
and its squared norm for the weak divergence transfer. -/

public section

namespace SigmaModel.SpinSameAncestor

open Bg SpinLinearBounds MeasureTheory SpinContraction
open scoped ENNReal RealInnerProductSpace

private noncomputable def rowMean {X : Type} [Fintype X] {n : ℕ} (p : X → ℝ) :
    (X → Amb n) →L[ℝ] Amb n := ∑ x, p x • ContinuousLinearMap.proj x

private theorem rowMean_apply {X : Type} [Fintype X] {n : ℕ} (p : X → ℝ) (v : X → Amb n) :
    rowMean p v = ∑ x, p x • v x := by simp [rowMean]

private theorem rowMean_norm {X : Type} [Fintype X] {n : ℕ} (p : X → ℝ) :
    ‖(rowMean (n := n) p)‖ ≤ ∑ x, |p x| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [rowMean_apply,Finset.sum_mul]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro x _
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v x) (abs_nonneg _)

private theorem uniform_linear_test {X : Type} [Fintype X] {n l : ℕ} (hn : 2 ≤ n)
    (B K : ℝ) (_hB : 0 ≤ B) (hK : 0 ≤ K)
    (hD : ∀ v : Amb n, ‖v‖ ≤ B → ‖fderiv ℝ (selectedHarmonic l) v‖ ≤ K)
    (p : X → ℝ) (hp : ∑ x, |p x| ≤ B) (q : Config X n) :
    ‖fderiv ℝ (spinLinear l p) (ambientConfig q)‖ ≤ K*B := by
  have h : spinLinear (n := n) l p = selectedHarmonic l ∘ rowMean p := by
    funext z
    simp [Function.comp_apply,rowMean_apply,selectedHarmonic,spinLinear]
  have hm : ‖rowMean p (ambientConfig q)‖ ≤ B := by
    rw [rowMean_apply]
    refine (norm_sum_le _ _).trans ?_
    simpa [norm_smul,Real.norm_eq_abs,ambientConfig] using hp
  rw [h,fderiv_comp _ ((selected_smooth l hn).differentiable one_ne_zero _)
    (rowMean p).differentiableAt,
    ContinuousLinearMap.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hD _ hm) ((rowMean_norm p).trans hp) (norm_nonneg _) hK)

/-- The signed companion and its first derivative are bounded independently
of the number of rows and sites. -/
theorem signed_companion_bounds (n l : ℕ) (hn : 2 ≤ n) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X U : Type} [Fintype X] (s : Finset U) (u : U → ℝ)
      (p : U → X → ℝ), (∑ x ∈ s, |u x|) ≤ 1 →
      (∀ x ∈ s, (∑ y, |p x y|) ≤ B) →
      let F := fun q : X → Amb n => ∑ x ∈ s, u x • spinLinear l (p x) q
      ContDiff ℝ 1 F ∧ ∀ q : Config X n, ‖F (ambientConfig q)‖ ≤ C ∧
        ‖fderiv ℝ F (ambientConfig q)‖ ≤ C := by
  obtain ⟨K,hK,hD⟩ := selected_deriv_bound (n := n) l hn B
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0 : Amb n) B).exists_bound_of_continuousOn
    (selected_smooth (n := n) l hn).continuous.continuousOn
  let C := 1+max 0 A+K*B
  have hC : 0 < C := by dsimp [C]; linarith [le_max_left 0 A,mul_nonneg hK.le hB]
  refine ⟨C,hC,?_⟩
  intro X U _ s u p hu hp F
  have hsmooth (x : U) : ContDiff ℝ 1 (fun q : X → Amb n => u x • spinLinear l (p x) q) := by
    have hm := spinLinear_smooth (n := n) (l := l) hn (p x)
    fun_prop
  have hF : ContDiff ℝ 1 F := by
    simpa only [F,Finset.sum_apply] using
      (ContDiff.sum (s := s) (fun x _ => hsmooth x))
  refine ⟨hF,fun q => ⟨?_,?_⟩⟩
  · have hbound (x : U) (hx : x ∈ s) : ‖spinLinear l (p x) (ambientConfig q)‖ ≤ max 0 A := by
      have hmem : rowMean (p x) (ambientConfig q) ∈ Metric.closedBall (0 : Amb n) B := by
        rw [Metric.mem_closedBall,dist_zero_right,rowMean_apply]
        exact (norm_sum_le _ _).trans (by
          simpa [norm_smul,Real.norm_eq_abs,ambientConfig] using hp x hx)
      simpa [rowMean_apply,selectedHarmonic,spinLinear] using
        (hA _ hmem).trans (le_max_right 0 A)
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ x ∈ s, |u x| * max 0 A := Finset.sum_le_sum fun x hx => by
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hbound x hx) (abs_nonneg _)
      _ ≤ C := by
        rw [← Finset.sum_mul]
        refine (mul_le_of_le_one_left (le_max_left _ _) hu).trans ?_
        dsimp [C]
        linarith [mul_nonneg hK.le hB]
  · have hd : fderiv ℝ F (ambientConfig q) =
        ∑ x ∈ s, u x • fderiv ℝ (spinLinear l (p x)) (ambientConfig q) := by
      change fderiv ℝ (fun z => ∑ x ∈ s, u x • spinLinear l (p x) z) _ = _
      rw [fderiv_fun_sum]
      · apply Finset.sum_congr rfl
        intro x hx
        change fderiv ℝ (u x • spinLinear l (p x)) _ = _
        rw [fderiv_const_smul ((spinLinear_smooth hn (p x)).differentiable (by norm_num) _)]
      · exact fun x _ => (hsmooth x).differentiable (by norm_num) _
    rw [hd]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ x ∈ s, |u x| * (K*B) := Finset.sum_le_sum fun x hx => by
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (uniform_linear_test hn B K hB hK.le hD (p x) (hp x hx) q) (abs_nonneg _)
      _ ≤ C := by
        rw [← Finset.sum_mul]
        refine (mul_le_of_le_one_left (by positivity) hu).trans ?_
        dsimp [C]
        linarith [le_max_left 0 A]

/-- A globally differentiable test with bounded values and derivatives
gives the same scalar bounds on every coordinate and on the squared norm. -/
theorem companion_scalar_tests {S : Finset Lattice} {n l : ℕ}
    (F : (S → Amb n) → Tensor n l) (hF : ContDiff ℝ 1 F)
    (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ q : Config S n, ‖F (ambientConfig q)‖ ≤ B ∧
      ‖fderiv ℝ F (ambientConfig q)‖ ≤ B) :
    (∀ j : Fin l → Fin n, SpinCOne (fun q => F q j) ∧
      (∀ q : Config S n, |F (ambientConfig q) j| ≤ B) ∧
      ∀ (q : Config S n) y, spinSiteDeriv (fun q => F q j) q y ≤ ENNReal.ofReal B) ∧
    SpinCOne (fun q => ‖F q‖^2) ∧
      (∀ q : Config S n, |‖F (ambientConfig q)‖^2| ≤ B^2) ∧
      ∀ (q : Config S n) y, spinSiteDeriv (fun q => ‖F q‖^2) q y ≤ ENNReal.ofReal (2*B^2) := by
  have hC : SpinCOne F := ⟨Set.univ,isOpen_univ,hF.contDiffOn,fun _ => Set.mem_univ _⟩
  have hb (q : Config S n) (y : S) : spinSiteDeriv F q y ≤ ENNReal.ofReal B := by
    unfold spinSiteDeriv
    refine iSup_le fun v => iSup_le fun hv => iSup_le fun _ => ENNReal.ofReal_le_ofReal ?_
    refine ((fderiv ℝ F (ambientConfig q)).le_opNorm _).trans ?_
    rw [Pi.norm_single]
    exact (mul_le_mul_of_nonneg_right (h q).2 (norm_nonneg _)).trans
      (mul_le_of_le_one_right hB hv)
  constructor
  · intro j
    have H := SpinPredictionBounds.coordinate_test F hC j
    exact ⟨H.1,fun q => (PiLp.norm_apply_le _ j).trans (h q).1,
      fun q y => (H.2 q y).trans (hb q y)⟩
  · have hs : ContDiff ℝ 1 (fun q => ‖F q‖^2) := by
      simpa only [real_inner_self_eq_norm_sq] using hF.inner ℝ hF
    refine ⟨⟨Set.univ,isOpen_univ,hs.contDiffOn,fun _ => Set.mem_univ _⟩,
      fun q => by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (h q).1 2,?_⟩
    intro q y
    unfold spinSiteDeriv
    refine iSup_le fun v => iSup_le fun hv => iSup_le fun _ => ENNReal.ofReal_le_ofReal ?_
    rw [show (fun q => ‖F q‖^2) = fun q => inner ℝ (F q) (F q) by
      funext q; exact (real_inner_self_eq_norm_sq _).symm]
    rw [fderiv_inner_apply ℝ (hF.differentiable (by norm_num) _)
      (hF.differentiable (by norm_num) _)]
    have hd : ‖fderiv ℝ F (ambientConfig q) (Pi.single y v)‖ ≤ B := by
      refine ((fderiv ℝ F (ambientConfig q)).le_opNorm _).trans ?_
      rw [Pi.norm_single]
      exact (mul_le_mul_of_nonneg_right (h q).2 (norm_nonneg _)).trans
        (mul_le_of_le_one_right hB hv)
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    have h₁ := (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hd (h q).1 (norm_nonneg _) hB)
    have h₂ := (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (h q).1 hd (norm_nonneg _) hB)
    calc
      _ ≤ B*B+B*B := add_le_add h₂ h₁
      _ = 2*B^2 := by ring

end SigmaModel.SpinSameAncestor
