module

public import SigmaModel.Proofs.Pin.RotationSource.DirectionDerivative
import SigmaModel.Proofs.Bg.Process.Polynomial.LinearHeatDeriv

/-! Quantitative first-order approximation of the differentiated kernel, using
the one physical derivative in L4425–L4427. -/

@[expose] public section

namespace SigmaModel.PinRotationSource

open LiftSource MvPolynomial ContinuousLinearMap
open scoped Matrix

noncomputable section

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L}

def argsLinear (D : LiftStepData n L) : D.CommonCoords →L[ℝ] (Arg D → ℝ) :=
  ContinuousLinearMap.pi (Sum.elim (fun i => (ContinuousLinearMap.proj i).comp (snd ℝ _ _))
    (fun i => (ContinuousLinearMap.proj i).comp (fst ℝ _ _)))

theorem argsLinear_apply (p : D.CommonCoords) : argsLinear D p = args D p := by
  funext i
  cases i <;> rfl

variable {e : Sph n} {a B E M : ℝ} (H : SourceData D e a B E M)

theorem derivative_unweighted (x : FineLabel D) (β : CoarseLabel D) (i : Arg D) :
    (derivativeFactor H x β i).budget (fun _ => 1) ≤ 3*B := by
  have hf := H.kernel.poly_bound H.rate.le x β
  have h (P : Poly D) (k : ℕ) (hd : P.totalDegree ≤ k)
      (hb : liftPolyNorm (fun _ => 1) P ≤ B) :
      liftPolyNorm (fun _ => 1) (pderiv i P) ≤ k*B := by
    have hh := polyNorm_pderiv_sum (fun _ : Arg D => 1) (fun _ => zero_le_one) P
    simp only [one_mul] at hh
    refine ((Finset.single_le_sum (f := fun j => liftPolyNorm (fun _ => 1) (pderiv j P))
      (fun _ _ => LiftFlat.polyNorm_nonneg _ (fun _ => zero_le_one) _)
      (Finset.mem_univ i)).trans hh).trans
      (mul_le_mul (by exact_mod_cast hd) hb (LiftFlat.polyNorm_nonneg _ (fun _ => zero_le_one) _)
        (Nat.cast_nonneg _))
  have h₁ := h _ 1 (H.kernel.degree₁ x β) hf.1
  have h₂ := h _ 2 (H.kernel.degree₂ x β) hf.2
  norm_num at h₁ h₂
  exact (derivativeFactor_budget H x β i _ (fun _ => zero_le_one)).trans
    (by linarith only [h₁,h₂])

theorem direction_unweighted {φ : ℝ → ℝ} {A : ℕ → ℝ}
    (hg : D.grid = ordinaryGrid φ L) (hr : D.grid.IsRegular A) (α : CoarseLabel D) (i : Arg D) :
    (directionModel H α i).budget (fun _ => 1) ≤ fieldBound n L a B M := by
  exact ((directionModel H α i).budget_mono (fun _ => zero_le_one)
    (weight_one D (by linarith [H.rate]) _)).trans
      ((direction_model_budget H hg hr α i).trans
        (mul_le_of_le_one_right (fieldBound_nonneg H) (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (by linarith [H.rate])
            (sourceDist_nonneg _ _ _ _ _)))))

/-- Numerical budget for differentiating a polynomial of the second order. -/
def SourceData.derivBudget := (26+3*fieldBound n L a B M)*H.T^7

theorem derivBudget_bounds :
    1 ≤ H.derivBudget ∧ 3*H.T^2 ≤ H.derivBudget ∧
      fieldBound n L a B M * H.T ≤ H.derivBudget ∧ 25*H.T^7 ≤ H.derivBudget := by
  have hT := H.T_bounds.1
  have hF := fieldBound_nonneg H
  have h₁ := pow_le_pow_right₀ hT (by decide : 2 ≤ 7)
  have h₂ := le_self_pow₀ hT (by decide : 7 ≠ 0)
  have h₃ : 1 ≤ H.T^7 := one_le_pow₀ hT
  have hFT := mul_le_mul_of_nonneg_left h₂ hF
  unfold SourceData.derivBudget
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [h₁,h₂,h₃,hFT,
    mul_nonneg hF (pow_nonneg (by linarith : 0 ≤ H.T) 7)]

theorem factor_product_error {φ : ℝ → ℝ} {A : ℕ → ℝ}
    (hg : D.grid = ordinaryGrid φ L) (hr : D.grid.IsRegular A)
    (α β : CoarseLabel D) (x : FineLabel D) (i : Arg D)
    (p : D.CommonCoords) (hp : p ∈ D.commonBox 55) :
    |(derivativeFactor H x β i).eval H.g (args D p) *
      args D (scaledDirection e α p) i -
        ((derivativeFactor H x β i).mul (directionModel H α i)).eval H.g (args D p)| ≤
        6*H.derivBudget^2*H.g^2 := by
  let A := derivativeFactor H x β i
  let C := directionModel H α i
  have hT := H.T_bounds.1
  obtain ⟨hZ,hZ₁,hZ₂,hZ₃⟩ := derivBudget_bounds H
  have hA := (derivative_unweighted H x β i).trans
    (mul_le_mul_of_nonneg_left H.T_bounds.2.1 (by norm_num : (0:ℝ)≤3))
  have hC := direction_unweighted H hg hr α i
  have hlinA := affine_linear_eval_bound D A H.R (3*H.T) H.R_one hA p (H.norm_box hp)
  have hlinC := affine_linear_eval_bound D C H.R (fieldBound n L a B M) H.R_one hC p (H.norm_box hp)
  have hRT : H.R ≤ H.T := H.T_bounds.2.2.2.2.1
  have hA' : 3*H.T ≤ H.derivBudget := (mul_le_mul_of_nonneg_left
    (le_self_pow₀ hT (by decide : 2 ≠ 0)) (by norm_num)).trans hZ₁
  have hC' : fieldBound n L a B M ≤ H.derivBudget :=
    (le_mul_of_one_le_right (fieldBound_nonneg H) hT).trans hZ₂
  refine A.mul_error C H.g H.derivBudget (A.eval H.g (args D p))
    (args D (scaledDirection e α p) i) (args D p) H.box.noise_pos.le H.box.noise_le_one
    (by linarith) (by rw [sub_self,abs_zero]; positivity) ?_
    (((A.const_le (fun _ => zero_le_one)).trans hA).trans hA') ?_
    (((C.const_le (fun _ => zero_le_one)).trans hC).trans hC') ?_
  · exact (direction_model_error H α i p hp).trans (mul_le_mul_of_nonneg_right hZ₃ (sq_nonneg _))
  · exact hlinA.trans ((mul_le_mul_of_nonneg_right hRT (by positivity)).trans
      (by linarith only [hZ₁]))
  · exact hlinC.trans ((mul_le_mul_of_nonneg_right hRT (fieldBound_nonneg H)).trans
      (by linarith only [hZ₂]))

theorem scaledDirection_norm {φ : ℝ → ℝ} {A : ℕ → ℝ}
    (hg : D.grid = ordinaryGrid φ L) (hr : D.grid.IsRegular A) (α : CoarseLabel D)
    (p : D.CommonCoords) (hp : p ∈ D.commonBox 55) :
    ‖scaledDirection e α p‖ ≤ 3*H.derivBudget := by
  obtain ⟨hZ,_,hZ₂,hZ₃⟩ := derivBudget_bounds H
  have hT := H.T_bounds.1
  have hZ₀ : 0 ≤ H.derivBudget := by linarith
  have hi (i : Arg D) : |args D (scaledDirection e α p) i| ≤ 3*H.derivBudget := by
    let C := directionModel H α i
    have hC := direction_unweighted H hg hr α i
    have hc := ((C.const_le (fun _ => zero_le_one)).trans hC).trans
      ((le_mul_of_one_le_right (fieldBound_nonneg H) hT).trans hZ₂)
    have hl := (affine_linear_eval_bound D C H.R (fieldBound n L a B M) H.R_one
      hC p (H.norm_box hp)).trans
      ((mul_le_mul_of_nonneg_right H.T_bounds.2.2.2.2.1 (fieldBound_nonneg H)).trans
        (show H.T * fieldBound n L a B M ≤ H.derivBudget by
          rw [mul_comm]; exact hZ₂))
    have hval : |C.eval H.g (args D p)| ≤ 2*H.derivBudget := by
      unfold AffineModel.eval
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg H.box.noise_pos.le]
      exact add_le_add hc ((mul_le_of_le_one_left (abs_nonneg _) H.box.noise_le_one).trans hl)
        |>.trans_eq (by ring)
    have herr := direction_model_error H α i p hp
    have hg₂ := pow_le_one₀ H.box.noise_pos.le H.box.noise_le_one (n := 2)
    calc
      _ ≤ |args D (scaledDirection e α p) i - C.eval H.g (args D p)| +
          |C.eval H.g (args D p)| := by
        simpa only [sub_add_cancel] using abs_add_le
          (args D (scaledDirection e α p) i - C.eval H.g (args D p)) (C.eval H.g (args D p))
      _ ≤ H.derivBudget + 2*H.derivBudget :=
        add_le_add ((herr.trans (mul_le_mul_of_nonneg_right hZ₃ (sq_nonneg _))).trans
          (mul_le_of_le_one_right hZ₀ hg₂)) hval
      _ = _ := by ring
  exact max_le ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => hi (Sum.inr j))
    ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => hi (Sum.inl j))

/-- Differentiate the kernel expansion once, retaining the scaled joint velocity. -/
theorem chain_error {φ : ℝ → ℝ} {A : ℕ → ℝ}
    (hg : D.grid = ordinaryGrid φ L) (hr : D.grid.IsRegular A)
    (α β : CoarseLabel D) (x : FineLabel D) (p : D.CommonCoords)
    (hp : p ∈ D.commonBox 55) (T : KernelTrace D e p x β) :
    |liftAlong D.uncut (pinBasis α) (fun q V => (D.uncut q V *ᵥ pinBasis β) x)
        (D.commonRead e p).1 (D.commonRead e p).2 -
      ∑ i : Arg D, (derivativeFactor H x β i).eval H.g (args D p) *
        args D (scaledDirection e α p) i| ≤ 3*E*H.derivBudget*H.g^2 := by
  let f := fun t : D.CommonCoords =>
    D.uncutCorrection (D.commonRead e t).1 (D.commonRead e t).2 x β
  let P := H.kernel.first x β
  let Q := H.kernel.second x β
  let r := fun t : D.CommonCoords => f t - H.g*D.evalCommon P t - H.g^2*D.evalCommon Q t
  let v := scaledDirection e α p
  have herr := (H.kernel.error x β).2 1 (by decide) p hp
  rw [norm_iteratedFDeriv_one] at herr
  change ‖fderiv ℝ r p‖ ≤ E*H.g^3 at herr
  have hgerm := graphRead_germ D e p H.box.ready.hs H.box.wide H.box.small (H.box.box58 hp)
  have ht := small_tangent D e p H.box.ready.hs H.box.small
    (LiftFlat.commonBox_subset_open D H.box.ready.hs (H.box.box58 hp))
  have hd := (graphRead_deriv_field e H.box.noise_pos.ne' D.chart.parent
    (0 : Amb n →L[ℝ] Amb n) (by simp [Bg.SpinSkew]) (fun _ => 0) (fun _ => 0)
    p ht.1 ht.2).1
  have hs := T.smooth.differentiableAt (by simp)
  rw [← hgerm.eq_of_nhds] at hs
  have hf' := (hs.comp p hd).congr_of_eventuallyEq (T.graph_germ H.box hp).symm
  have hfe : (fun t => D.uncut (D.commonRead e t).1 (D.commonRead e t).2 x β) =
      fun t => predEntry D x β + f t := rfl
  rw [hfe] at hf'
  have hf : DifferentiableAt ℝ f p := by
    have h := hf'.sub_const (predEntry D x β)
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp)
  have hA : Differentiable ℝ (args D) := by
    rw [show (args D) = argsLinear D from funext fun t => (argsLinear_apply t).symm]
    exact (argsLinear D).differentiable
  have hP : DifferentiableAt ℝ (D.evalCommon P) p :=
    ((Bg.PolynomialHeat.hasFDerivAt_eval P (args D p)).comp p (hA p).hasFDerivAt).differentiableAt
  have hQ : DifferentiableAt ℝ (D.evalCommon Q) p :=
    ((Bg.PolynomialHeat.hasFDerivAt_eval Q (args D p)).comp p (hA p).hasFDerivAt).differentiableAt
  have he := (((hf.hasFDerivAt.sub (hP.hasFDerivAt.const_mul H.g)).sub
    (hQ.hasFDerivAt.const_mul (H.g^2))).fderiv)
  have hv := congrArg (fun A : D.CommonCoords →L[ℝ] ℝ => A v) he
  simp only [sub_apply, smul_apply, smul_eq_mul] at hv
  change fderiv ℝ r p v = fderiv ℝ f p v -
    H.g * fderiv ℝ (D.evalCommon P) p v - H.g^2 * fderiv ℝ (D.evalCommon Q) p v at hv
  have hargs : fderiv ℝ (args D) p = argsLinear D := by
    rw [show args D = argsLinear D from funext fun t => (argsLinear_apply t).symm]
    exact (argsLinear D).fderiv
  have hP' := eval_derivative P (args D) p v (hA p)
  have hQ' := eval_derivative Q (args D) p v (hA p)
  rw [hargs, argsLinear_apply] at hP' hQ'
  change fderiv ℝ (D.evalCommon P) p v = _ at hP'
  change fderiv ℝ (D.evalCommon Q) p v = _ at hQ'
  rw [hP',hQ', ← T.along_eq H.box hp α] at hv
  have hscaled : fderiv ℝ r p v = H.g *
      (liftAlong D.uncut (pinBasis α) (fun q V => (D.uncut q V *ᵥ pinBasis β) x)
        (D.commonRead e p).1 (D.commonRead e p).2 -
      ∑ i : Arg D, (derivativeFactor H x β i).eval H.g (args D p) * args D v i) := by
    rw [hv]
    simp only [derivativeFactor_eval, P, Q, add_mul, Finset.sum_add_distrib]
    have he' : (∑ i : Arg D, H.g * (pderiv i Q).eval (args D p) * args D v i) =
        H.g * ∑ i : Arg D, (pderiv i Q).eval (args D p) * args D v i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    dsimp only [Q] at he'
    rw [he']
    change H.g * _ - H.g * _ - H.g^2 * _ = _
    ring
  have hnorm := ((fderiv ℝ r p).le_opNorm v).trans
    (mul_le_mul herr (scaledDirection_norm H hg hr α p hp) (norm_nonneg _) (by positivity
      [H.error,H.box.noise_pos]))
  rw [Real.norm_eq_abs,hscaled,abs_mul,abs_of_pos H.box.noise_pos] at hnorm
  apply le_of_mul_le_mul_left _ H.box.noise_pos
  convert hnorm using 1
  ring

/-- Affine approximation of one differentiated term of the bracket. -/
theorem along_model_error {φ : ℝ → ℝ} {A : ℕ → ℝ}
    (hg : D.grid = ordinaryGrid φ L) (hr : D.grid.IsRegular A)
    (α β : CoarseLabel D) (x : FineLabel D) (p : D.CommonCoords)
    (hp : p ∈ D.commonBox 55) (T : KernelTrace D e p x β) :
    |liftAlong D.uncut (pinBasis α) (fun q V => (D.uncut q V *ᵥ pinBasis β) x)
        (D.commonRead e p).1 (D.commonRead e p).2 -
      (alongModel H α β x).eval H.g (args D p)| ≤
        9*(26+3*fieldBound n L a B M)^2 * H.T^15*H.g^2 := by
  let S := ∑ i : Arg D, (derivativeFactor H x β i).eval H.g (args D p) *
    args D (scaledDirection e α p) i
  have h₁ := chain_error H hg hr α β x p hp T
  have h₂ : |S - (alongModel H α β x).eval H.g (args D p)| ≤
      6*H.T*H.derivBudget^2*H.g^2 := by
    unfold alongModel S
    refine (AffineModel.sum_error _ _ _ _ _ (fun _ => 6*H.derivBudget^2*H.g^2)
      (fun i _ => factor_product_error H hg hr α β x i p hp)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc
      _ ≤ H.T*(6*H.derivBudget^2*H.g^2) :=
        mul_le_mul_of_nonneg_right H.T_bounds.2.2.2.2.2.2 (by positivity)
      _ = _ := by ring
  have he : 3*E*H.derivBudget*H.g^2 ≤ 3*H.T*H.derivBudget^2*H.g^2 := by
    have hz := (derivBudget_bounds H).1
    have h := mul_le_mul H.T_bounds.2.2.1 (le_self_pow₀ hz (by decide : 2 ≠ 0))
      (by linarith) (by linarith [H.T_bounds.1])
    nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg H.g)]
  have h := abs_sub_le
    (liftAlong D.uncut (pinBasis α) (fun q V => (D.uncut q V *ᵥ pinBasis β) x)
        (D.commonRead e p).1 (D.commonRead e p).2) S
    ((alongModel H α β x).eval H.g (args D p))
  change |_ - S| ≤ _ at h₁
  refine (h.trans (add_le_add h₁ h₂)).trans ?_
  calc
    _ ≤ 9*H.T*H.derivBudget^2*H.g^2 := by linarith only [he]
    _ = _ := by unfold SourceData.derivBudget; ring

end

end SigmaModel.PinRotationSource
