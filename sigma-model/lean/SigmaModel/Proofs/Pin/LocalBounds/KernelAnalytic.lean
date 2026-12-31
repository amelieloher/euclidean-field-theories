module

public import SigmaModel.Proofs.Pin.LocalBounds.KernelChart
public import SigmaModel.Proofs.Pin.LocalBounds.Polynomial
public import SigmaModel.Proofs.Lift.Edge.Correction

/-! Leading derivative bounds for the lift velocity expansion in PinLocalBounds,
L4495–L4502 and L4539–L4543. -/

@[expose] public section

namespace SigmaModel.PinLocalBoundsAux

open LiftEdge LiftOneProof LiftUncutSmoothProof LiftOneSmoothProof
open LiftFlatScore Tools ObsTorus Bg
open scoped Matrix

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}
    {H : Patch D X i}

def joinCoords (D : LiftStepData n L) : D.CommonCoords →L[ℝ] ((D.InputCoord ⊕ D.OutputCoord) → ℝ) :=
  ContinuousLinearMap.pi (coordLinear D)

theorem joinCoords_apply (D : LiftStepData n L) (p : D.CommonCoords) :
    joinCoords D p = Sum.elim p.2 p.1 := by
  funext j
  cases j <;> rfl

private theorem eval_differentiable {I : Type*} [Fintype I]
    (P : MvPolynomial I ℝ) : Differentiable ℝ (fun p : I → ℝ => P.eval p) := by
  intro p
  have hp : ∀ j : I, ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) j‖ ≤ 1 := by
    intro j
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]
      exact norm_le_pi_norm v j
  exact (LiftVelocity.eval_jet P (fun j => ContinuousLinearMap.proj j) hp
    P.totalDegree le_rfl p (le_max_left 1 ‖p‖) (le_max_right 1 ‖p‖)).1.differentiableAt
      (by norm_num)

theorem evalCommon_differentiable (D : LiftStepData n L)
    (P : MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ) :
    Differentiable ℝ (D.evalCommon P) := by
  have he : D.evalCommon P = (fun p => P.eval p) ∘ joinCoords D := by
    funext p
    simp only [Function.comp_apply, joinCoords_apply, LiftStepData.evalCommon]
  rw [he]
  exact (eval_differentiable P).comp (joinCoords D).differentiable

theorem evalCommon_direction (D : LiftStepData n L)
    (P : MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ) (hP : P.totalDegree ≤ 1)
    (w : D.InputCoord ⊕ D.OutputCoord → ℝ) (p v : D.CommonCoords) (M : ℝ) (hM : 0 ≤ M)
    (hv : ∀ j, |coordLinear D j v| ≤ M*w j) :
    |fderiv ℝ (D.evalCommon P) p v| ≤ M*liftPolyNorm w P := by
  have he : D.evalCommon P = (fun p => P.eval p) ∘ joinCoords D := by
    funext p
    simp only [Function.comp_apply, joinCoords_apply, LiftStepData.evalCommon]
  rw [he, fderiv_comp p (eval_differentiable P).differentiableAt
    (joinCoords D).differentiableAt, (joinCoords D).fderiv]
  exact affine_direction P hP w (joinCoords D p) (joinCoords D v) M hM hv

/-- A velocity expansion specialized to a single auxiliary row and column. -/
structure VelocityEntry (R : Receiver H) (τ η : Bg.RotPlane n) (j : AuxCoarse D)
    (a B K : ℝ) (r : ℕ) where
  P₁ : MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ
  P₂ : MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ
  degree₁ : P₁.totalDegree ≤ 1
  degree₂ : P₂.totalDegree ≤ 2
  budget₁ : liftPolyNorm (D.polyWeight a j) P₁ ≤
    B * Real.exp (-a * (liftAux L D.strength).liftParentDist D.grid 0 (auxAnchor D X i R.x) j)
  budget₂ : liftPolyNorm (D.polyWeight a j) P₂ ≤ B
  jet : LiftJetLe 2 (D.commonBox 55) (K * spinNoise D.strength^3 * H.s^r)
    (fun p => Receiver.commonCorrection R τ η j p -
      spinNoise D.strength * D.evalCommon P₁ p - spinNoise D.strength^2 * D.evalCommon P₂ p)

namespace VelocityEntry

variable {R : Receiver H} {τ η : Bg.RotPlane n} {j : AuxCoarse D} {a B K : ℝ} {r : ℕ}
    (E : VelocityEntry R τ η j a B K r)

include E

theorem residual_diff : DifferentiableAt ℝ
    (fun p => Receiver.commonCorrection R τ η j p -
      spinNoise D.strength * D.evalCommon E.P₁ p - spinNoise D.strength^2 * D.evalCommon E.P₂ p)
    (Receiver.common R) :=
  (E.jet.1.contDiffAt (mem_interior_iff_mem_nhds.mp (Receiver.common_interior R))).differentiableAt
    (by norm_num)

theorem differentiable : DifferentiableAt ℝ (Receiver.commonCorrection R τ η j)
    (Receiver.common R) := by
  have hh := ((E.residual_diff).add ((evalCommon_differentiable D E.P₁).differentiableAt.const_mul
    (spinNoise D.strength))).add ((evalCommon_differentiable D E.P₂).differentiableAt.const_mul
      (spinNoise D.strength^2))
  convert hh using 1
  funext p
  simp only [Pi.add_apply]
  ring

theorem fderiv_bound_rem (C : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (ha : 0 ≤ a) (v : D.CommonCoords) (hv : ‖v‖ ≤ C*(spinNoise D.strength)⁻¹) :
    |fderiv ℝ (Receiver.commonCorrection R τ η j) (Receiver.common R) v -
        spinNoise D.strength * fderiv ℝ (D.evalCommon E.P₁) (Receiver.common R) v| ≤
      C*(K+64*B)*spinNoise D.strength*H.s^(max 110 r) := by
  let g := spinNoise D.strength
  let p := Receiver.common R
  let F := Receiver.commonCorrection R τ η j
  let f₁ := D.evalCommon E.P₁
  let f₂ := D.evalCommon E.P₂
  let h := fun p => F p - g*f₁ p - g^2*f₂ p
  have hg : 0 < g := inv_pos.mpr (Real.sqrt_pos.2 H.strength_pos)
  have hb : 1 ≤ D.strength := (by norm_num : (1:ℝ) ≤ Real.exp 1).trans
    ((Real.le_log_iff_exp_le H.strength_pos).mp (by linarith [H.log]))
  have hg1 : g ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hb)
  have hs : 1 ≤ H.s := by linarith [H.log]
  have hp : p ∈ D.commonBox 55 := interior_subset (Receiver.common_interior R)
  have hnorm : ‖p‖ ≤ H.s^55 := by
    change max ‖p.1‖ ‖p.2‖ ≤ _
    have h' : ‖p.1‖ ≤ H.s^45 ∧ ‖p.2‖ ≤ H.s^(55:ℝ) := hp
    rw [Real.rpow_ofNat] at h'
    exact max_le (h'.1.trans (pow_le_pow_right₀ hs (by decide))) h'.2
  have hjet₂ := LiftVelocity.eval_jet E.P₂ (coordLinear D) (coordLinear_norm D)
    2 E.degree₂ p (one_le_pow₀ hs) hnorm
  have hnorm₂ : liftPolyNorm (fun _ => 1) E.P₂ ≤ B :=
    (LiftFlat.polyNorm_mono (fun _ => zero_le_one) (LiftVelocity.weight_one_le D a ha j) _).trans
      E.budget₂
  have hd₂ : ‖fderiv ℝ f₂ p‖ ≤ 64*B*H.s^110 := by
    have he : (fun y => E.P₂.eval (fun j => coordLinear D j y)) = f₂ := by
      funext y
      change E.P₂.eval (joinCoords D y) = D.evalCommon E.P₂ y
      rw [joinCoords_apply]; rfl
    rw [he] at hjet₂
    have hh := hjet₂.2 1 (by decide)
    rw [norm_iteratedFDeriv_one] at hh
    norm_num only [Nat.cast_ofNat, max_eq_right (by norm_num : (1:ℝ) ≤ 2)] at hh
    refine hh.trans ?_
    rw [mul_pow, ← pow_mul]
    norm_num
    exact (mul_le_mul_of_nonneg_left hnorm₂ (by positivity)).trans_eq (by ring)
  have hdr := E.jet.2 1 (by decide) p hp
  change ‖iteratedFDeriv ℝ 1 h p‖ ≤ _ at hdr
  rw [norm_iteratedFDeriv_one] at hdr
  have hdF : DifferentiableAt ℝ F p := E.differentiable
  have h₁ : DifferentiableAt ℝ f₁ p := (evalCommon_differentiable D E.P₁).differentiableAt
  have h₂ : DifferentiableAt ℝ f₂ p := (evalCommon_differentiable D E.P₂).differentiableAt
  have he : fderiv ℝ h p v = fderiv ℝ F p v - g*fderiv ℝ f₁ p v -
      g^2*fderiv ℝ f₂ p v := by
    change fderiv ℝ (F - (fun x => g*f₁ x) - (fun x => g^2*f₂ x)) p v = _
    rw [fderiv_sub (hdF.sub (h₁.const_mul _)) (h₂.const_mul _),
      fderiv_sub hdF (h₁.const_mul _), fderiv_const_mul h₁, fderiv_const_mul h₂]
    rfl
  have hrem : |fderiv ℝ h p v| ≤ K*g^3*H.s^r*(C*g⁻¹) :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hdr hv (norm_nonneg _) (by positivity))
  have hquad : |fderiv ℝ f₂ p v| ≤ 64*B*H.s^110*(C*g⁻¹) :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hd₂ hv (norm_nonneg _) (by positivity))
  change |fderiv ℝ F p v - g*fderiv ℝ f₁ p v| ≤ _
  calc
    _ = |fderiv ℝ h p v + g^2*fderiv ℝ f₂ p v| := by rw [he]; ring_nf
    _ ≤ |fderiv ℝ h p v| + |g^2*fderiv ℝ f₂ p v| := abs_add_le _ _
    _ ≤ K*g^3*H.s^r*(C*g⁻¹) + g^2*(64*B*H.s^110*(C*g⁻¹)) := by
      rw [abs_mul (g^2) _, abs_of_nonneg (sq_nonneg g)]
      exact add_le_add hrem (mul_le_mul_of_nonneg_left hquad (sq_nonneg _))
    _ = C*K*g^2*H.s^r + C*(64*B)*g*H.s^110 := by
      field_simp
    _ ≤ _ := by
      have hgr : g^2 ≤ g := by nlinarith only [mul_nonneg hg.le (sub_nonneg.mpr hg1)]
      calc
        _ ≤ C*K*g*H.s^(max 110 r) + C*(64*B)*g*H.s^(max 110 r) :=
          add_le_add
            (mul_le_mul (mul_le_mul_of_nonneg_left hgr (by positivity))
              (pow_le_pow_right₀ hs (le_max_right _ _)) (by positivity) (by positivity))
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (le_max_left _ _)) (by positivity))
        _ = _ := by ring

omit E in
theorem commonDir_norm (C : ℝ) (hC : 0 ≤ C)
    (hc : LiftFlatScore.JetAt 1 (ambientCoords D R.pole) (ambientConfig (Receiver.completed R))
      (C*(spinNoise D.strength)⁻¹))
    (z : LiftLabel (Sites X i) n) :
    ‖Receiver.commonDir R z‖ ≤ C*(spinNoise D.strength)⁻¹ := by
  have hd := hc.2 1 le_rfl
  rw [norm_iteratedFDeriv_one] at hd
  have hg : 0 ≤ (spinNoise D.strength)⁻¹ := inv_nonneg.mpr
    (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hcopy : ‖copyLin D X i R.x (Receiver.rotationDir R z)‖ ≤ 1 :=
    (ContinuousLinearMap.le_opNorm _ _).trans (by
      simpa only [one_mul] using mul_le_mul (copyLin_norm D X i R.x)
        (Receiver.rotationDir_norm R z) (norm_nonneg _) (zero_le_one : (0:ℝ) ≤ 1))
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans
      (mul_le_of_le_one_right (mul_nonneg hC hg) hcopy))

theorem leading_deriv (C : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B) (ha : 0 ≤ a)
    (hc : LiftFlatScore.JetAt 1 (ambientCoords D R.pole) (ambientConfig (Receiver.completed R))
      (C*(spinNoise D.strength)⁻¹)) (z : LiftLabel (Sites X i) n) :
    |spinNoise D.strength *
      fderiv ℝ (D.evalCommon E.P₁) (Receiver.common R) (Receiver.commonDir R z)| ≤
      C*B*Real.exp (3*a*L/2) *
        Real.exp (-(a/2)*(H.B.dist 0 j +
          H.U.dist (H.T.blockOf D.grid H.U R.x) (actualParent H z.1))) := by
  let g := spinNoise D.strength
  let d := H.B.dist 0 j
  let u := H.U.dist (H.T.blockOf D.grid H.U R.x) (actualParent H z.1)
  let r₀ := (liftAux L D.strength).liftParentDist D.grid 0 (auxAnchor D X i R.x) j
  let M := C*g⁻¹*Real.exp (a/2*(d+L-u))
  have hg : 0 < g := inv_pos.mpr (Real.sqrt_pos.2 H.strength_pos)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hanti (j : AuxCoarse D) : 0 < inner ℝ (R.pole : Amb n)
      (Receiver.completed R (Sum.inr j) : Amb n) := by
    change 0 < inner ℝ (R.pole : Amb n) ((Receiver.completed R ∘ Sum.inr) j : Amb n)
    rw [Receiver.completed_output]
    exact R.output_positive j
  have hdir := weighted_direction H R.x z.1 (Receiver.rotationDir R z)
    (Receiver.rotationDir_support R z) (Receiver.rotationDir_norm R z)
    R.pole (Receiver.completed R) hanti a C ha hC hc j
  have h := evalCommon_direction D E.P₁ E.degree₁ (D.polyWeight a j) (Receiver.common R)
    (Receiver.commonDir R z) M hM hdir
  have hd := R.source_dist j
  have hd' : d ≤ r₀ + L := by
    change L * d ≤ r₀ + L at hd
    exact (le_mul_of_one_le_left (dist_nonneg H.B 0 j) H.side).trans hd
  calc
    _ ≤ g * (M * (B*Real.exp (-a*r₀))) := by
      rw [abs_mul, abs_of_pos hg]
      exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left E.budget₁ hM)) hg.le
    _ = C*B*Real.exp (a/2*(d+L-u)-a*r₀) := by
      dsimp only [M]
      rw [Real.exp_sub, show -a*r₀ = -(a*r₀) by ring, Real.exp_neg]
      field_simp
    _ ≤ C*B*Real.exp (3*a*L/2 - (a/2)*(d+u)) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hC hB)
      nlinarith only [mul_le_mul_of_nonneg_left hd' ha]
    _ = _ := by
      rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, ← mul_assoc]
      congr 1
      congr 1
      ring

theorem derivative (C : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B) (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hc : LiftFlatScore.JetAt 1 (ambientCoords D R.pole) (ambientConfig (Receiver.completed R))
      (C*(spinNoise D.strength)⁻¹)) (z : LiftLabel (Sites X i) n) :
    |fderiv ℝ (Receiver.commonCorrection R τ η j) (Receiver.common R) (Receiver.commonDir R z)| ≤
      C*B*Real.exp (3*a*L/2) *
        Real.exp (-(a/2)*(H.B.dist 0 j +
          H.U.dist (H.T.blockOf D.grid H.U R.x) (actualParent H z.1))) +
        C*(K+64*B)*spinNoise D.strength*H.s^(max 110 r) := by
  have h := E.leading_deriv C hC hB ha hc z
  have hh := E.fderiv_bound_rem C hC hB hK ha _ (commonDir_norm C hC hc z)
  let f := fderiv ℝ (Receiver.commonCorrection R τ η j) (Receiver.common R)
    (Receiver.commonDir R z)
  let p := spinNoise D.strength *
    fderiv ℝ (D.evalCommon E.P₁) (Receiver.common R) (Receiver.commonDir R z)
  change |f| ≤ _
  rw [show f = p + (f-p) by ring]
  exact (abs_add_le _ _).trans (add_le_add h hh)

theorem value_bound (hB : 0 ≤ B) (hK : 0 ≤ K) (ha : 0 ≤ a) :
    |D.uncutCorrection R.Q R.W (auxAnchor D X i R.x,τ) (j,η)| ≤
      (K+128*B)*spinNoise D.strength*H.s^(max 110 r) := by
  let g := spinNoise D.strength
  let p := Receiver.common R
  have hg : 0 < g := inv_pos.mpr (Real.sqrt_pos.2 H.strength_pos)
  have hs : 1 ≤ H.s := by linarith [H.log]
  have hb : 1 ≤ D.strength := (by norm_num : (1:ℝ) ≤ Real.exp 1).trans
    ((Real.le_log_iff_exp_le H.strength_pos).mp (by linarith [H.log]))
  have hg1 : g ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hb)
  have hp : p ∈ D.commonBox 55 := interior_subset (Receiver.common_interior R)
  have hnorm : ‖p‖ ≤ H.s^55 := by
    change max ‖p.1‖ ‖p.2‖ ≤ _
    have h' : ‖p.1‖ ≤ H.s^45 ∧ ‖p.2‖ ≤ H.s^(55:ℝ) := hp
    rw [Real.rpow_ofNat] at h'
    exact max_le (h'.1.trans (pow_le_pow_right₀ hs (by decide))) h'.2
  have hN₁ : liftPolyNorm (D.polyWeight a j) E.P₁ ≤ B :=
    E.budget₁.trans (mul_le_of_le_one_right hB (Real.exp_le_one_iff.mpr
      (by have := parentDist_nonneg (liftAux L D.strength) D.grid 0
            (auxAnchor D X i R.x) j
          nlinarith only [mul_nonneg ha this])))
  have hvalue (P : MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ)
      (hd : P.totalDegree ≤ 2) (hN : liftPolyNorm (D.polyWeight a j) P ≤ B) :
      |D.evalCommon P p| ≤ 64*B*H.s^110 := by
    have h := LiftVelocity.eval_jet P (coordLinear D) (coordLinear_norm D)
      2 hd p (one_le_pow₀ hs) hnorm
    have he : (fun y => P.eval (fun j => coordLinear D j y)) = D.evalCommon P := by
      funext y
      change P.eval (joinCoords D y) = D.evalCommon P y
      rw [joinCoords_apply]; rfl
    rw [he] at h
    have hh := h.2 0 (by decide)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hh
    norm_num only [Nat.cast_ofNat, max_eq_right (by norm_num : (1:ℝ) ≤ 2)] at hh
    have hN' := (LiftFlat.polyNorm_mono (fun _ => zero_le_one)
      (LiftVelocity.weight_one_le D a ha j) P).trans hN
    refine hh.trans ?_
    rw [mul_pow, ← pow_mul]
    norm_num
    exact (mul_le_mul_of_nonneg_left hN' (by positivity)).trans_eq (by ring)
  have h₁ := hvalue E.P₁ (E.degree₁.trans (by decide)) hN₁
  have h₂ := hvalue E.P₂ E.degree₂ E.budget₂
  have he := E.jet.2 0 (by decide) p hp
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at he
  have hr := (Receiver.read_eventually R).self_of_nhds
  rw [copyLin_trace] at hr
  change D.commonRead R.pole p = (R.Q,R.W) at hr
  unfold Receiver.commonCorrection at he
  rw [hr] at he
  let f := D.uncutCorrection R.Q R.W (auxAnchor D X i R.x,τ) (j,η)
  let b₁ := D.evalCommon E.P₁ p
  let b₂ := D.evalCommon E.P₂ p
  change |f-g*b₁-g^2*b₂| ≤ K*g^3*H.s^r at he
  have hg2 : g^2 ≤ g := by nlinarith only [mul_nonneg hg.le (sub_nonneg.mpr hg1)]
  have hg3 : g^3 ≤ g := by
    calc
      g^3 = g*g^2 := by ring
      _ ≤ g*g := mul_le_mul_of_nonneg_left hg2 hg.le
      _ ≤ g := by simpa only [pow_two] using hg2
  -- Both polynomial degrees have the same bound; retain a common budget.
  calc
    _ = |(f-g*b₁-g^2*b₂) + (g*b₁+g^2*b₂)| := by rw [show
        f-g*b₁-g^2*b₂+(g*b₁+g^2*b₂) = f by ring]
    _ ≤ K*g^3*H.s^r + (g*|b₁|+g^2*|b₂|) := by
      refine (abs_add_le _ _).trans (add_le_add he ?_)
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_pos hg,
        abs_of_nonneg (sq_nonneg g)])
    _ ≤ K*g*H.s^(max 110 r) + (g*(64*B*H.s^110)+g*(64*B*H.s^110)) := by
      exact add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left hg3 hK)
          (pow_le_pow_right₀ hs (le_max_right _ _)) (by positivity) (by positivity))
        (add_le_add (mul_le_mul_of_nonneg_left h₁ hg.le)
          (mul_le_mul hg2 h₂ (abs_nonneg _) hg.le))
    _ ≤ (K+128*B)*g*H.s^(max 110 r) := by
      have hpow := pow_le_pow_right₀ hs (le_max_left 110 r)
      calc
        _ ≤ K*g*H.s^(max 110 r) + (g*(64*B*H.s^(max 110 r))+
          g*(64*B*H.s^(max 110 r))) := by gcongr
        _ = _ := by ring

end VelocityEntry

/-- The expansion at a fixed step. All these data are supplied by LiftVelocityExpansion. -/
structure VelocityEstimate (D : LiftStepData n L) (a B K : ℝ) (r : ℕ) : Prop where
  expansion : ∀ e (α : LiftLabel (AuxCoarse D) n),
    ∃ P₁ P₂ : LiftLabel (AuxFine D) n → MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ,
      (∀ x, (P₁ x).totalDegree ≤ 1 ∧ (P₂ x).totalDegree ≤ 2) ∧
      (∑ x, Real.exp (a * (liftAux L D.strength).liftParentDist D.grid 0 x.1 α.1) *
        (liftPolyNorm (D.polyWeight a α.1) (P₁ x) +
          liftPolyNorm (D.polyWeight a α.1) (P₂ x))) ≤ B ∧
      ∀ x, LiftJetLe 2 (D.commonBox 55) (K*spinNoise D.strength^3*Real.log D.strength^r)
        (fun p => (let v := D.commonRead e p; D.uncutCorrection v.1 v.2 x α) -
          spinNoise D.strength * D.evalCommon (P₁ x) p -
          spinNoise D.strength^2 * D.evalCommon (P₂ x) p)

theorem velocity_entry (R : Receiver H) {a B K : ℝ} {r : ℕ}
    (h : VelocityEstimate D a B K r) (ha : 0 ≤ a)
    (τ η : Bg.RotPlane n) (j : AuxCoarse D) :
    Nonempty (VelocityEntry R τ η j a B K r) := by
  classical
  obtain ⟨P₁,P₂,hd,hs,hjet⟩ := h.expansion R.pole (j,η)
  let x := (auxAnchor D X i R.x,τ)
  let w := D.polyWeight a j
  let b := a*(liftAux L D.strength).liftParentDist D.grid 0 x.1 j
  have hnon (Q : MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ) :
      0 ≤ liftPolyNorm w Q :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _)
      (Finset.prod_nonneg fun i _ => pow_nonneg
        ((LiftVelocity.weight_one_le D a ha j i).trans' zero_le_one) _)
  have hrow : Real.exp b * (liftPolyNorm w (P₁ x)+liftPolyNorm w (P₂ x)) ≤ B :=
    (Finset.single_le_sum (f := fun x => Real.exp
      (a*(liftAux L D.strength).liftParentDist D.grid 0 x.1 j) *
      (liftPolyNorm w (P₁ x)+liftPolyNorm w (P₂ x)))
      (fun y _ => mul_nonneg (Real.exp_nonneg _) (add_nonneg (hnon _) (hnon _)))
      (Finset.mem_univ x)).trans hs
  have hbudget : liftPolyNorm w (P₁ x)+liftPolyNorm w (P₂ x) ≤ B*Real.exp (-b) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using hrow)
  refine ⟨⟨P₁ x,P₂ x,(hd x).1,(hd x).2,?_,?_,hjet x⟩⟩
  · have h := (le_add_of_nonneg_right (a := liftPolyNorm w (P₁ x))
        (hnon (P₂ x))).trans hbudget
    simpa only [b, x, neg_mul] using h
  · refine (le_add_of_nonneg_left (hnon _)).trans (hbudget.trans ?_)
    have hb : 0 ≤ b := mul_nonneg ha (parentDist_nonneg _ _ _ _ _)
    have hB := (mul_nonneg (Real.exp_nonneg b) (add_nonneg (hnon _) (hnon _))).trans hrow
    exact mul_le_of_le_one_right hB (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb))

end SigmaModel.PinLocalBoundsAux
