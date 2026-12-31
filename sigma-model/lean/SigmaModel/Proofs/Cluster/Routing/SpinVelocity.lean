module

public import SigmaModel.Proofs.Cluster.Routing.Contraction
public import SigmaModel.Proofs.Bg.Sphere.Quaternion.Action
import Mathlib.Tactic.FinCases

/-!
# The skew velocity for ScreenHomotopy
The first-three-coordinate action and its time derivative in L6147–L6155.
-/

public section

namespace SigmaModel.ScreenRouting

noncomputable section

local notation "ℍ" => Quaternion ℝ

local instance : StarModule ℝ ℍ :=
  ⟨fun r q => by simpa only [star_trivial] using Quaternion.star_smul r q⟩

variable {n : ℕ}

private def i₀ (hn : 3 ≤ n) : Fin n := ⟨0, by omega⟩
private def i₁ (hn : 3 ≤ n) : Fin n := ⟨1, by omega⟩
private def i₂ (hn : 3 ≤ n) : Fin n := ⟨2, by omega⟩

@[expose] def velocityCoeff (q : ℍ) : Fin 3 → ℝ := ![q.imI, q.imJ, q.imK]

theorem velocityCoeff_sub_le (u v : ℍ) (i : Fin 3) :
    |velocityCoeff u i - velocityCoeff v i| ≤ ‖u - v‖ := by
  let k : Fin 4 := i.succ
  have h := PiLp.norm_apply_le (WithLp.toLp 2 (Quaternion.equivTuple ℝ (u - v))) k
  rw [Quaternion.norm_toLp_equivTuple] at h
  fin_cases i <;> exact h

private def generatorPlane (hn : 3 ≤ n) (i : Fin 3) : Amb n →L[ℝ] Amb n :=
  let e (j : Fin n) := EuclideanSpace.single j (1 : ℝ)
  if i = 0 then Bg.spinGenerator (e (i₁ hn)) (e (i₂ hn))
  else if i = 1 then Bg.spinGenerator (e (i₂ hn)) (e (i₀ hn))
  else Bg.spinGenerator (e (i₀ hn)) (e (i₁ hn))

private theorem generatorPlane_zero (hn : 3 ≤ n) :
    generatorPlane hn 0 = Bg.spinGenerator (EuclideanSpace.single (i₁ hn) 1)
      (EuclideanSpace.single (i₂ hn) 1) := rfl

private theorem generatorPlane_one (hn : 3 ≤ n) :
    generatorPlane hn 1 = Bg.spinGenerator (EuclideanSpace.single (i₂ hn) 1)
      (EuclideanSpace.single (i₀ hn) 1) := rfl

private theorem generatorPlane_two (hn : 3 ≤ n) :
    generatorPlane hn 2 = Bg.spinGenerator (EuclideanSpace.single (i₀ hn) 1)
      (EuclideanSpace.single (i₁ hn) 1) := rfl

@[simp] theorem velocityCoeff_zero (i : Fin 3) : velocityCoeff 0 i = 0 := by
  fin_cases i <;> rfl

def spinVelocity (hn : 3 ≤ n) (c : Fin 3 → ℝ) : Amb n →L[ℝ] Amb n :=
  ∑ i, (2 * c i) • generatorPlane hn i

theorem spinVelocity_zero (hn : 3 ≤ n) : spinVelocity hn 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [spinVelocity, sum_apply, smul_apply, Pi.zero_apply, mul_zero, zero_smul,
    Finset.sum_const_zero, zero_apply]

private theorem spinGenerator_apply (e f v : Amb n) :
    Bg.spinGenerator e f v = inner ℝ e v • f - inner ℝ f v • e := rfl

private theorem spinGenerator_bound (e f : Amb n) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) :
    ‖Bg.spinGenerator e f‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  rw [spinGenerator_apply]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, he, hf, mul_one]
  have h₁ := norm_inner_le_norm (𝕜 := ℝ) e v
  have h₂ := norm_inner_le_norm (𝕜 := ℝ) f v
  simp only [he, hf, one_mul, Real.norm_eq_abs] at h₁ h₂
  linarith

private theorem generatorPlane_bound (hn : 3 ≤ n) (i : Fin 3) :
    ‖generatorPlane hn i‖ ≤ 2 := by
  fin_cases i <;> simp [generatorPlane, spinGenerator_bound]

theorem spinVelocity_sub_bound (hn : 3 ≤ n) (c d : Fin 3 → ℝ) (M : ℝ)
    (h : ∀ i, |c i - d i| ≤ M) :
    ‖spinVelocity hn c - spinVelocity hn d‖ ≤ 12 * M := by
  unfold spinVelocity
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le Finset.univ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 3, 4 * M := by
      apply Finset.sum_le_sum
      intro i _
      have hs : (2 * c i) • generatorPlane hn i - (2 * d i) • generatorPlane hn i =
          (2 * (c i - d i)) • generatorPlane hn i := by
        apply ContinuousLinearMap.ext
        intro v
        simp only [sub_apply, smul_apply, mul_sub, sub_smul]
      rw [hs, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hi := mul_le_mul (mul_le_mul_of_nonneg_left (h i) (by norm_num : (0 : ℝ) ≤ 2))
        (generatorPlane_bound hn i) (norm_nonneg _)
        (mul_nonneg (by norm_num) ((abs_nonneg _).trans (h i)))
      linarith
    _ = _ := by simp; ring

private theorem spinGenerator_skew (e f : Amb n) : Bg.SpinSkew (Bg.spinGenerator e f) := by
  intro u v
  rw [spinGenerator_apply, spinGenerator_apply, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm u e, real_inner_comm u f]
  ring

theorem spinVelocity_skew (hn : 3 ≤ n) (c : Fin 3 → ℝ) : Bg.SpinSkew (spinVelocity hn c) := by
  intro u v
  unfold spinVelocity
  simp only [sum_apply, sum_inner, inner_sum, smul_apply,
    real_inner_smul_left, real_inner_smul_right, ← Finset.sum_neg_distrib, ← mul_neg]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  fin_cases i <;> exact spinGenerator_skew _ _ u v

private def toImag (hn : 3 ≤ n) : Amb n →L[ℝ] ℍ :=
  ({ toFun := Bg.spinImaginary hn
     map_add' := by intro u v; ext <;> simp [Bg.spinImaginary]
     map_smul' := by intro r u; ext <;> simp [Bg.spinImaginary] } :
    Amb n →ₗ[ℝ] ℍ).toContinuousLinearMap

private def fromImag (n : ℕ) : ℍ →L[ℝ] Amb n :=
  ({ toFun := fun q => WithLp.toLp 2 fun i : Fin n =>
      if i.val = 0 then q.imI else if i.val = 1 then q.imJ else if i.val = 2 then q.imK else 0
     map_add' := by
      intro q r
      apply PiLp.ext
      intro i
      change (if i.val = 0 then (q + r).imI else if i.val = 1 then (q + r).imJ
        else if i.val = 2 then (q + r).imK else 0) = _
      simp only [PiLp.add_apply, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add]
      split_ifs <;> simp
     map_smul' := by
      intro c q
      apply PiLp.ext
      intro i
      change (if i.val = 0 then (c • q).imI else if i.val = 1 then (c • q).imJ
        else if i.val = 2 then (c • q).imK else 0) = _
      simp only [PiLp.smul_apply, RingHom.id_apply, Quaternion.imI_smul, Quaternion.imJ_smul,
        Quaternion.imK_smul]
      split_ifs <;> simp } : ℍ →ₗ[ℝ] Amb n).toContinuousLinearMap

private theorem fromImag_apply (q : ℍ) (i : Fin n) :
    fromImag n q i =
      if i.val = 0 then q.imI else if i.val = 1 then q.imJ else if i.val = 2 then q.imK else 0 :=
  rfl

private abbrev qMul := ContinuousLinearMap.mul ℝ ℍ

private def spinOp (hn : 3 ≤ n) (q : ℍ) : Amb n →L[ℝ] Amb n :=
  (fromImag n).comp (((qMul.flip (star q)).comp (qMul q)).comp (toImag hn)) +
    (ContinuousLinearMap.id ℝ _ - (fromImag n).comp (toImag hn))

private theorem spinOp_apply (hn : 3 ≤ n) (q : ℍ) (v : Amb n) :
    spinOp hn q v = Bg.quaternionSpin hn q v := by
  apply PiLp.ext
  intro i
  change fromImag n (q * Bg.spinImaginary hn v * star q) i +
    (v i - fromImag n (Bg.spinImaginary hn v) i) = _
  change _ = if i.val = 0 then _ else if i.val = 1 then _ else if i.val = 2 then _ else _
  rw [fromImag_apply, fromImag_apply]
  split_ifs with h₀ h₁ h₂
  · rw [show i = i₀ hn from Fin.ext h₀]
    change _ + (v (i₀ hn) - v (i₀ hn)) = _
    rw [sub_self, add_zero]
  · rw [show i = i₁ hn from Fin.ext h₁]
    change _ + (v (i₁ hn) - v (i₁ hn)) = _
    rw [sub_self, add_zero]
  · rw [show i = i₂ hn from Fin.ext h₂]
    change _ + (v (i₂ hn) - v (i₂ hn)) = _
    rw [sub_self, add_zero]
  · rw [sub_zero, zero_add]

theorem quaternionSpin_one (hn : 3 ≤ n) (v : Amb n) : Bg.quaternionSpin hn 1 v = v := by
  rw [← spinOp_apply]
  change fromImag n (1 * Bg.spinImaginary hn v * star 1) +
    (v - fromImag n (Bg.spinImaginary hn v)) = _
  simp [add_sub_cancel]

def contractRotation (hn : 3 ≤ n) (u : ℍ) (hu : ∀ τ, ‖screenContractArc τ u‖ = 1)
    (τ : ℝ) : Amb n ≃ₗᵢ[ℝ] Amb n :=
  ((Bg.Quaternion.proof.2.2 n hn).1 (screenContractArc τ u) (hu τ)).choose

theorem contractRotation_apply (hn : 3 ≤ n) (u : ℍ) (hu : ∀ τ, ‖screenContractArc τ u‖ = 1)
    (τ : ℝ) (v : Amb n) : contractRotation hn u hu τ v = Bg.quaternionSpin hn
      (screenContractArc τ u) v :=
  (((Bg.Quaternion.proof.2.2 n hn).1 (screenContractArc τ u) (hu τ)).choose_spec).1 v

private theorem contractRotation_op (hn : 3 ≤ n) (u : ℍ)
    (hu : ∀ τ, ‖screenContractArc τ u‖ = 1) (τ : ℝ) :
    (contractRotation hn u hu τ).toContinuousLinearEquiv.toContinuousLinearMap =
      spinOp hn (screenContractArc τ u) := by
  apply ContinuousLinearMap.ext
  intro v
  exact (contractRotation_apply hn u hu τ v).trans (spinOp_apply hn _ v).symm

theorem contractRotation_smooth (hn : 3 ≤ n) (u : ℍ)
    (hu : ∀ τ, ‖screenContractArc τ u‖ = 1) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun τ =>
      (contractRotation hn u hu τ).toContinuousLinearEquiv.toContinuousLinearMap) := by
  simp only [contractRotation_op]
  have hc : ContDiff ℝ k (fun τ => screenContractArc τ u) := contDiff_contract u
  have hl := qMul.contDiff.comp hc
  have hr := qMul.flip.contDiff.comp ((starL' ℝ).contDiff.comp hc)
  exact (contDiff_const.clm_comp ((hr.clm_comp hl).clm_comp contDiff_const)).add contDiff_const

private theorem generator_apply (hn : 3 ≤ n) (c : Fin 3 → ℝ) (v : Amb n) (j : Fin n) :
    spinVelocity hn c v j =
      if j.val = 0 then 2 * (c 1 * v (i₂ hn) - c 2 * v (i₁ hn))
      else if j.val = 1 then 2 * (c 2 * v (i₀ hn) - c 0 * v (i₂ hn))
      else if j.val = 2 then 2 * (c 0 * v (i₁ hn) - c 1 * v (i₀ hn)) else 0 := by
  rw [spinVelocity, Fin.sum_univ_three]
  simp only [generatorPlane_zero, generatorPlane_one, generatorPlane_two,
    add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply, spinGenerator_apply,
    EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.sub_apply, smul_eq_mul,
    PiLp.single_apply, Fin.ext_iff, i₀, i₁, i₂]
  split_ifs <;> first | omega | ring

private theorem velocity_eq_commutator (hn : 3 ≤ n) (d : ℍ) (hd : star d = -d)
    (v : Amb n) :
    fromImag n (Bg.spinImaginary hn v * star d + d * Bg.spinImaginary hn v) =
      spinVelocity hn (velocityCoeff d) v := by
  apply PiLp.ext
  intro j
  rw [fromImag_apply, generator_apply, hd]
  simp only [velocityCoeff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Bg.spinImaginary, i₀, i₁, i₂]
  split_ifs <;> simp <;> ring

private theorem spinOp_deriv_one (hn : 3 ≤ n) {c : ℝ → ℍ} {d : ℍ} {τ : ℝ}
    (hc : HasDerivAt c d τ) (h₁ : c τ = 1) (hd : star d = -d) :
    HasDerivAt (fun r => spinOp hn (c r)) (spinVelocity hn (velocityCoeff d)) τ := by
  have hl := qMul.hasFDerivAt.comp_hasDerivAt τ hc
  have hr := qMul.flip.hasFDerivAt.comp_hasDerivAt τ hc.star
  have h := ((hasDerivAt_const τ (fromImag n)).clm_comp
    ((hr.clm_comp hl).clm_comp (hasDerivAt_const τ (toImag hn)))).add
    (hasDerivAt_const τ (ContinuousLinearMap.id ℝ _ - (fromImag n).comp (toImag hn)))
  simp only [Function.comp_apply, h₁, star_one, ContinuousLinearMap.zero_comp,
    ContinuousLinearMap.comp_zero, zero_add, add_zero] at h
  convert h using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro v
    change spinVelocity hn (velocityCoeff d) v =
      fromImag n ((1 * Bg.spinImaginary hn v) * star d +
        (d * Bg.spinImaginary hn v) * 1)
    rw [one_mul, mul_one]
    exact (velocity_eq_commutator hn d hd v).symm

private theorem contractRotation_hasDeriv (hn : 3 ≤ n) (θ τ : ℝ) :
    HasDerivAt (fun r => spinOp hn (screenContractArc r (screenAxisArc θ)))
      ((spinVelocity hn (velocityCoeff (contractionVelocity (screenAxisArc θ) τ))).comp
        (spinOp hn (screenContractArc τ (screenAxisArc θ)))) τ := by
  let u := screenAxisArc θ
  let a := screenContractArc τ u
  let c (r : ℝ) := screenContractArc r u * star a
  have ha : ‖a‖ = 1 := contract_norm θ τ
  have hstar : ‖star a‖ = 1 := by simpa using ha
  have h₁ : star a * a = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, ha, mul_one,
      Quaternion.coe_one]
  have h₂ : c τ = 1 := by
    change a * star a = 1
    rw [Quaternion.self_mul_star,
      Quaternion.normSq_eq_norm_mul_self, ha, mul_one, Quaternion.coe_one]
  have hc : HasDerivAt c (contractionVelocity u τ) τ :=
    (hasDeriv_contract u τ).mul_const (star a)
  have hs := spinOp_deriv_one hn (c := c) hc h₂ (contractionVelocity_star θ τ)
  have h := hs.clm_comp (hasDerivAt_const τ (spinOp hn a))
  simp only [ContinuousLinearMap.comp_zero, add_zero] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
  have hcn : ‖c r‖ = 1 := by simp [c, u, norm_mul, hstar, contract_norm]
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply, spinOp_apply]
  rw [← (Bg.Quaternion.proof.2.2 n hn).2.1 _ _ hcn ha]
  change Bg.quaternionSpin hn (screenContractArc r u) v =
    Bg.quaternionSpin hn ((screenContractArc r u * star a) * a) v
  rw [mul_assoc, h₁, mul_one]

theorem contractRotation_deriv (hn : 3 ≤ n) (θ τ : ℝ) :
    let R := contractRotation hn (screenAxisArc θ) (contract_norm θ)
    let L := fun r => (R r).toContinuousLinearEquiv.toContinuousLinearMap
    deriv L τ = (spinVelocity hn (velocityCoeff (contractionVelocity (screenAxisArc θ) τ))).comp
      (L τ) := by
  simp only [contractRotation_op]
  exact (contractRotation_hasDeriv hn θ τ).deriv

end

end SigmaModel.ScreenRouting
