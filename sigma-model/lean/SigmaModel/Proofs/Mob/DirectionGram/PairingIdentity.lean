module

public import SigmaModel.Proofs.Mob.Residual.Gradient
public import SigmaModel.Proofs.Mob.TrialGradient.Energy

/-! The gradient projection and equivariant rotation pairing at L5553–L5557. -/

public section

open MeasureTheory Matrix SigmaModel.FormCalc
open scoped InnerProductSpace ComplexConjugate

namespace SigmaModel.MobTrialPairing

noncomputable section

private theorem gradient_class {ι : Type} [Fintype ι] {n : ℕ}
    (ν : Measure (Config ι n)) [IsFiniteMeasure ν] (F : (ι → Amb n) → ℂ)
    (hF : ContDiff ℝ Bg.FiniteGap.SmoothOrder F) :
    IsClass (mobTrialGradient ν F) (fun q I =>
      fderiv ℝ F (ambient q) (frame q (I 0))) ∧
    ∃ Z, WithLp.toLp 2 (Z, mobTrialGradient ν F) ∈ extGraph ℂ ν (fun _ => 1) 0 := by
  let S := Bg.FiniteGap.scalarTest F hF
  obtain ⟨_, hc, hg⟩ := (Bg.SmoothFormClass.proof ℂ ι n 0 S (fun _ => 1)).2.2 ν
  have he : S.ext (fun _ => 1) =
      fun q I => fderiv ℝ F (ambient q) (frame q (I 0)) := by
    funext q I
    exact Bg.FiniteGap.scalarTest_ext F hF q I
  rw [he] at hc hg
  exact ⟨hc, _, hg⟩

/-- Orthogonally projecting a one-form onto gradients preserves its pairing
against any smooth scalar gradient. -/
theorem project_inner_gradient {ι : Type} [Fintype ι] {n : ℕ}
    (ν : Measure (Config ι n)) [IsFiniteMeasure ν] (U : FormSp ℂ ν 1)
    (F : (ι → Amb n) → ℂ) (hF : ContDiff ℝ Bg.FiniteGap.SmoothOrder F) :
    ⟪mobProjectGradient ν U, mobTrialGradient ν F⟫_ℂ = ⟪U, mobTrialGradient ν F⟫_ℂ := by
  let G := extGraph ℂ ν (fun _ => 1) 0
  let E := (G.map (WithLp.sndL 2 ℂ _ _).toLinearMap).topologicalClosure
  let : CompleteSpace E := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨Z, hZ⟩ := (gradient_class ν F hF).2
  have hm : mobTrialGradient ν F ∈ E :=
    Submodule.le_topologicalClosure _ ⟨WithLp.toLp 2 (Z, mobTrialGradient ν F), hZ, rfl⟩
  have h := E.starProjection_inner_eq_zero U _ hm
  rw [inner_sub_left, sub_eq_zero] at h
  exact h.symm

private theorem rotation_class {ι : Type} [Fintype ι] {n : ℕ}
    (ν : Measure (Config ι n)) [IsFiniteMeasure ν] (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (b : ι → ℂ) :
    IsClass (cls ν (rotArr b fun _ => A)) (rotArr b fun _ => A) := by
  let H := ObsJets.matrixEnd n A
  have hH : Bg.SpinSkew H := by
    apply ObsJets.matrixEnd_skew (⟨A, ?_⟩ : Skew n)
    change A ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℝ)
    rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, hA]
  have hcont : Continuous (fun q : Config ι n => arr (rotArr b (fun _ => A) q)) := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro I
    change Continuous (fun q : Config ι n => ((Real.sqrt (1 : ℕ).factorial)⁻¹ : ℝ) •
      (b (I 0).1 * ((Matrix.toEuclideanLin A (q (I 0).1 : Amb n) (I 0).2 : ℝ) : ℂ)))
    simp_rw [← ObsJets.matrixEnd_apply]
    have hc : Continuous (fun q : Config ι n =>
        ((ObsJets.matrixEnd n) A) (q (I 0).1 : Amb n)) :=
      ((ObsJets.matrixEnd n) A).continuous.comp
        (continuous_subtype_val.comp (continuous_apply _))
    exact (continuous_const (y := (Real.sqrt (1 : ℕ).factorial)⁻¹)).smul
      (continuous_const.mul (Complex.continuous_ofReal.comp
      ((PiLp.continuous_apply 2 _ _).comp hc)))
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  apply (Bg.FieldClass.proof ℂ ι n 1 ν).1 _ (hcont.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) 
  filter_upwards [] with q
  change (∀ (I : Idx ι n 1) (k l : Fin 1), k ≠ l → _) ∧ _
  refine ⟨fun I k l h => (h (Subsingleton.elim _ _)).elim, ?_⟩
  intro I k x
  have hk : k = 0 := Subsingleton.elim _ _
  subst k
  simp only [arr, rotArr, oneArr, Nat.factorial_one, Nat.cast_one, Real.sqrt_one,
    inv_one, RCLike.ofReal_one, one_mul, WithLp.ofLp_toLp, Function.update_self]
  simp_rw [← ObsJets.matrixEnd_apply]
  have hzero : inner ℝ (q x : Amb n) (H (q x : Amb n)) = 0 := by
    have h := hH (q x : Amb n) (q x : Amb n)
    linarith [real_inner_comm (H (q x : Amb n)) (q x : Amb n)]
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hzero
  have he : ∑ i, ((q x : Amb n) i : ℂ) * (b x * (H (q x : Amb n) i : ℂ)) =
      b x * ((∑ i, (H (q x : Amb n) i) * (q x : Amb n) i : ℝ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change (∑ i, ((q x : Amb n) i : ℂ) * (b x * (H (q x : Amb n) i : ℂ))) = 0
  rw [he]
  change b x * (((H (q x : Amb n)).ofLp ⬝ᵥ (q x : Amb n).ofLp : ℝ) : ℂ) = 0
  rw [hzero, Complex.ofReal_zero, mul_zero]

private theorem rotation_sum_derivative {ι D X : Type} [Fintype ι] [Fintype D] [Fintype X]
    {n : ℕ} (hn : 0 < n) (e : D × X ≃ ι)
    (y : (X → Amb n) → Amb n) (hy : ContDiff ℝ Bg.FiniteGap.SmoothOrder y)
    (he : ∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config X n),
      y (ambient (rotConfig g q)) = g (y (ambient q)))
    (H : Amb n →L[ℝ] Amb n) (hH : Bg.SpinSkew H) (b c : D → ℂ) (q : Config ι n) :
    let F := fun u : ι → Amb n => ∑ d, c d *
      (firstCoord (y (MobTrialGradientProof.cellRead e d u)) : ℂ)
    (∑ I : Idx ι n 1, conj (b (e.symm (I 0).1).1 * (H (q (I 0).1 : Amb n) (I 0).2 : ℂ)) *
      fderiv ℝ F (ambient q) (frame q (I 0))) =
      ∑ d, conj (b d) * c d *
        (firstCoord (H (y (ambient (fun x => q (e (d,x)))))) : ℂ) := by
  classical
  dsimp only
  let v : Amb n →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj ⟨0, hn⟩)
  have hv (u : Amb n) : v u = (firstCoord u : ℂ) := by simp [v, firstCoord, hn]
  let f (d : D) := fun u : ι → Amb n => c d * v (y (MobTrialGradientProof.cellRead e d u))
  have hf (d : D) : ContDiff ℝ Bg.FiniteGap.SmoothOrder (f d) :=
    contDiff_const.mul (v.contDiff.comp (hy.comp (MobTrialGradientProof.cellRead e d).contDiff))
  simp_rw [← hv]
  change (∑ I : Idx ι n 1, conj (b (e.symm (I 0).1).1 *
      (H (q (I 0).1 : Amb n) (I 0).2 : ℂ)) *
        fderiv ℝ (fun u => ∑ d, f d u) (ambient q) (frame q (I 0))) = _
  rw [fderiv_fun_sum (fun d _ => (hf d).differentiable (by simp) _)]
  let E := (Equiv.prodAssoc D X (Fin n)).symm.trans (Equiv.prodCongr e (Equiv.refl _))
  let E' := E.trans (Equiv.funUnique (Fin 1) (ι × Fin n)).symm
  rw [← E'.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro d _
  have hfd (a : X × Fin n) (d' : D) : fderiv ℝ (f d') (ambient q)
      (frame q (e (d,a.1), a.2)) =
      if d' = d then c d * v (fderiv ℝ y (ambient (fun x => q (e (d,x))))
        (frame (fun x => q (e (d,x))) a)) else 0 := by
    have h₁ := (hy.differentiable (by simp) (MobTrialGradientProof.cellRead e d' (ambient q)))
      |>.hasFDerivAt.comp (ambient q) (MobTrialGradientProof.cellRead e d').hasFDerivAt
    have h₂ := (v.hasFDerivAt.comp (ambient q) h₁).const_mul (c d')
    have hder := h₂.fderiv
    change fderiv ℝ (f d') (ambient q) = _ at hder
    rw [hder]
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      MobTrialGradientProof.cellRead_frame]
    split_ifs with hd
    · subst d'
      rfl
    · simp
  change (∑ a : X × Fin n, conj (b (e.symm (e (d,a.1))).1 *
      (H (q (e (d,a.1)) : Amb n) a.2 : ℂ)) *
        (∑ d', fderiv ℝ (f d') (ambient q)) (frame q (e (d,a.1), a.2))) = _
  simp only [Equiv.symm_apply_apply, map_mul, Complex.conj_ofReal, _root_.sum_apply, hfd,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let K := (v.comp (fderiv ℝ y (ambient (fun x => q (e (d,x))))))
  change ∑ a : X × Fin n, (conj (b d) * (H (q (e (d,a.1)) : Amb n) a.2 : ℂ)) *
      (c d * K (frame (fun x => q (e (d,x))) a)) = _
  simp_rw [show ∀ (r z : ℂ) (u : ℝ) (w : ℂ), (r * (u : ℂ)) * (z*w) =
    (r*z) * (u • w) by intros; simp [Complex.real_smul]; ring, ← map_smul,
    ← Finset.mul_sum, ← map_sum]
  have hvel := MobResidualProof.frame_rotation_velocity H hH (fun x => q (e (d,x)))
  rw [← (Equiv.funUnique (Fin 1) (X × Fin n)).symm.sum_comp] at hvel
  change (∑ a : X × Fin n, H (q (e (d,a.1)) : Amb n) a.2 •
    frame (fun x => q (e (d,x))) a) = _ at hvel
  rw [hvel]
  unfold K
  rw [ContinuousLinearMap.comp_apply, MobResidualProof.equivariant_derivative y hy he H hH]

/-- Exact conditional pairing for a rotation constant on each cell of a finite partition. -/
theorem partition_pairing {ι D X : Type} [Fintype ι] [Fintype D] [Fintype X] {n : ℕ}
    (hn : 0 < n) (e : D × X ≃ ι) (ν : Measure (Config ι n)) [IsFiniteMeasure ν]
    (y : (X → Amb n) → Amb n) (hy : ContDiff ℝ Bg.FiniteGap.SmoothOrder y)
    (he : ∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config X n),
      y (ambient (rotConfig g q)) = g (y (ambient q)))
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) (b c : D → ℂ) :
    let U := cls ν (rotArr (fun x => b (e.symm x).1) (fun _ => A))
    let F := fun u : ι → Amb n => ∑ d, c d *
      (firstCoord (y (MobTrialGradientProof.cellRead e d u)) : ℂ)
    ⟪mobProjectGradient ν U, mobTrialGradient ν F⟫_ℂ =
      ∫ q, ∑ d, conj (b d) * c d *
        (firstCoord (Matrix.toEuclideanLin A (y (ambient (fun x => q (e (d,x)))))) : ℂ) ∂ν := by
  dsimp only
  let F := fun u : ι → Amb n => ∑ d, c d *
      (firstCoord (y (MobTrialGradientProof.cellRead e d u)) : ℂ)
  have hF : ContDiff ℝ Bg.FiniteGap.SmoothOrder F := by
    apply ContDiff.sum
    intro d _
    have hc : ContDiff ℝ Bg.FiniteGap.SmoothOrder (fun v : Amb n => (firstCoord v : ℂ)) := by
      simp only [firstCoord, hn, dite_eq_left]
      exact Complex.ofRealCLM.contDiff.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (⟨0,hn⟩ : Fin n)).contDiff
    exact contDiff_const.mul (hc.comp (hy.comp (MobTrialGradientProof.cellRead e d).contDiff))
  rw [project_inner_gradient _ _ F hF]
  have hpair := ((Bg.FieldClass.proof ℂ ι n 1 ν).2.1 _ _ _ _
    (rotation_class ν A hA (fun x => b (e.symm x).1)) (gradient_class ν F hF).1).2
  change ⟪_, mobTrialGradient ν F⟫_ℂ = _ at hpair
  rw [hpair]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, RCLike.ofReal_one, one_mul]
  apply integral_congr_ae
  filter_upwards [] with q
  let H := ObsJets.matrixEnd n A
  have hH : Bg.SpinSkew H := by
    apply ObsJets.matrixEnd_skew (⟨A, ?_⟩ : Skew n)
    change A ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℝ)
    rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, hA]
  simpa [rotArr, oneArr, ← ObsJets.matrixEnd_apply, F, H] using
    rotation_sum_derivative hn e y hy he H hH b c q

end

end SigmaModel.MobTrialPairing
