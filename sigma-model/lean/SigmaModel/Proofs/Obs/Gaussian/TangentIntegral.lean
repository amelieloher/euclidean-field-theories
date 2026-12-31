module

public import SigmaModel.Proofs.Obs.Gaussian.TangentGaussian
public import SigmaModel.Proofs.Bg.Gauss.Measure.Affine
public import SigmaModel.Proofs.Bg.Gauss.Measure.Density
public import SigmaModel.Proofs.Bg.Gauss.Measure.Quadratic

/-! # `TangentIntegral` (L1114–L1124 and L1137–L1142)

Use Lebesgue measure in the orthonormal tangent coordinates and transport
the resulting Gaussian integral by the affine projection.
-/

public section

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal Kronecker

namespace SigmaModel.GaussianCoordinates

noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem curry_volume :
    MeasurePreserving (MeasurableEquiv.curry ι κ ℝ) volume volume := by
  let e := MeasurableEquiv.curry ι κ ℝ
  apply MeasurePreserving.symm e.symm
  refine ⟨e.symm.measurable,
    (Measure.pi_eq (μ := fun _ : ι × κ => volume) fun s _ => ?_).symm⟩
  rw [e.symm.map_apply]
  have he : e.symm ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i : ι => Set.univ.pi (fun j : κ => s (i, j))) := by
    ext f
    simp [e, Prod.forall]
  rw [he]
  change Measure.pi (fun _ : ι => volume) _ = _
  rw [Measure.pi_pi, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  exact Measure.pi_pi _ _


private def fieldEquiv {n : ℕ} (T : ι → Sph n) :
    (TangentIndex ι n → ℝ) ≃ᵐ TangentFields T :=
  (MeasurableEquiv.curry ι (Fin (n - 1)) ℝ).trans <|
    MeasurableEquiv.piCongrRight fun x =>
      (MeasurableEquiv.toLp 2 (Fin (n - 1) → ℝ)).trans
        (tangentBasis (T x)).repr.symm.toMeasurableEquiv

omit [Fintype ι] in
private theorem fieldEquiv_apply {n : ℕ} (T : ι → Sph n) (u : TangentIndex ι n → ℝ) :
    fieldEquiv T u = tangentFields T u := rfl

omit [Fintype κ] in
private theorem fieldEquiv_volume {n : ℕ} (T : ι → Sph n) :
    MeasurePreserving (fieldEquiv T) := by
  let E (x : ι) := (MeasurableEquiv.toLp 2 (Fin (n - 1) → ℝ)).trans
    (tangentBasis (T x)).repr.symm.toMeasurableEquiv
  have h (x : ι) : MeasurePreserving (E x) :=
    (PiLp.volume_preserving_toLp _).trans (tangentBasis (T x)).measurePreserving_repr_symm
  have hp : MeasurePreserving (MeasurableEquiv.piCongrRight E) := volume_preserving_pi h
  exact (curry_volume (ι := ι) (κ := Fin (n - 1))).trans hp

variable [DecidableEq ι]

private theorem scaled_inverse (G : Matrix ι ι ℝ) (b : ℝ) (hb : 0 < b) (hG : G.PosDef) :
    ((b⁻¹ : ℝ) • G)⁻¹ = b • G⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit), smul_smul, inv_mul_cancel₀ hb.ne', one_smul]

private theorem affine_exponential_integrable (B : Matrix κ ι ℝ) (f : κ → ℝ) (b : ℝ)
    (hb : 0 < b) (hB : (Bᵀ * B).PosDef) :
    Integrable (fun u : ι → ℝ =>
      Real.exp (-b * ((B *ᵥ u + f) ⬝ᵥ (B *ᵥ u + f)) / 2)) := by
  have h := (Bg.GaussianQuadraticIntegral.proof (b • (Bᵀ * B))
    ((-b) • (Bᵀ *ᵥ f)) (hB.smul hb)).1
  have hq (u : ι → ℝ) :
      Real.exp (-b * ((B *ᵥ u + f) ⬝ᵥ (B *ᵥ u + f)) / 2) =
        Real.exp (-b * (f ⬝ᵥ f) / 2) *
          Real.exp (-(u ⬝ᵥ ((b • (Bᵀ * B)) *ᵥ u)) / 2 + ((-b) • (Bᵀ *ᵥ f)) ⬝ᵥ u) := by
    rw [← Real.exp_add]
    congr 1
    simp only [add_dotProduct, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
    rw [dotProduct_comm (B *ᵥ u) f, dotProduct_comm (Bᵀ *ᵥ f) u,
      Matrix.dotProduct_transpose_mulVec]
    ring
  simpa only [hq] using h.const_mul (Real.exp (-b * (f ⬝ᵥ f) / 2))

private theorem coordinate_integral (B : Matrix κ ι ℝ) (G : Matrix ι ι ℝ) (f : κ → ℝ)
    (m : ι → ℝ) (b : ℝ) (ψ : (ι → ℝ) → ℝ) (hB : (Bᵀ * B).PosDef) (hG : G.PosDef)
    (hb : 0 < b) (hψ : Measurable ψ) (hbound : ∃ M, ∀ u, |ψ u| ≤ M)
    (hm : G⁻¹ *ᵥ m = -(Bᵀ *ᵥ f)) :
    let E := G⁻¹ - Bᵀ * B
    let lhs := fun u => Real.exp (-b * ((B *ᵥ u + f) ⬝ᵥ (B *ᵥ u + f)) / 2) * ψ u
    let rhs := fun u => ψ u * Real.exp (b * (u ⬝ᵥ (E *ᵥ u) - m ⬝ᵥ (E *ᵥ m)) / 2)
    let S := b⁻¹ • G
    let k := √S.det * (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2)
    Integrable lhs ∧ Integrable rhs (Bg.gaussianCoords m S) ∧
      (∫ u, lhs u) = k * Real.exp (-b * ((B *ᵥ m + f) ⬝ᵥ (B *ᵥ m + f)) / 2) *
        ∫ u, rhs u ∂Bg.gaussianCoords m S := by
  intro E lhs rhs S k
  have hS : S.PosDef := hG.smul (inv_pos.mpr hb)
  have hk : 0 < k := mul_pos (Real.sqrt_pos.2 hS.det_pos)
    (Real.rpow_pos_of_pos (by positivity) _)
  let offset := Real.exp (-b * ((B *ᵥ m + f) ⬝ᵥ (B *ᵥ m + f)) / 2)
  have ho : 0 < offset := Real.exp_pos _
  obtain ⟨M, hM⟩ := hbound
  have hL : Integrable lhs := by
    have h := (affine_exponential_integrable B f b hb hB).bdd_mul hψ.aestronglyMeasurable
      (ae_of_all _ fun u => (Real.norm_eq_abs _).symm ▸ hM u)
    simpa only [lhs, mul_comm] using h
  let p (u : ι → ℝ) := k⁻¹ * Real.exp (-((u - m) ⬝ᵥ (S⁻¹ *ᵥ (u - m))) / 2)
  have hp : Measurable (fun u => ENNReal.ofReal (p u)) := by
    unfold p dotProduct Matrix.mulVec
    fun_prop
  have hp0 (u) : 0 ≤ p u := by dsimp [p]; positivity
  have htop : ∀ᵐ u ∂volume, ENNReal.ofReal (p u) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hν : Bg.gaussianCoords m S = volume.withDensity (fun u => ENNReal.ofReal (p u)) :=
    Bg.GaussianDensity.proof m S hS
  have he (u) : (k * offset) * (p u * rhs u) = lhs u := by
    have hq := Bg.GaussianStationarySquare.proof B G⁻¹ f m u hG.inv.isHermitian hm
    dsimp only at hq
    have hs : S⁻¹ = b • G⁻¹ := scaled_inverse G b hb hG
    have hx :
        -b * ((B *ᵥ m + f) ⬝ᵥ (B *ᵥ m + f)) / 2 +
          (-((u - m) ⬝ᵥ (S⁻¹ *ᵥ (u - m))) / 2) +
          b * (u ⬝ᵥ (E *ᵥ u) - m ⬝ᵥ (E *ᵥ m)) / 2 =
        -b * ((B *ᵥ u + f) ⬝ᵥ (B *ᵥ u + f)) / 2 := by
      rw [hs, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      dsimp only [E]
      linear_combination -(b / 2) * hq
    simp only [p, lhs, rhs, offset, ← hx, Real.exp_add]
    field_simp

  refine ⟨hL, ?_, ?_⟩
  · rw [hν, integrable_withDensity_iff_integrable_smul' hp htop]
    simp only [ENNReal.toReal_ofReal (hp0 _), smul_eq_mul]
    have hf (u) : p u * rhs u = (k * offset)⁻¹ * lhs u := by
      have h := congrArg (fun t : ℝ => (k * offset)⁻¹ * t) (he u)
      simpa only [← mul_assoc, inv_mul_cancel₀ (mul_pos hk ho).ne', one_mul] using h
    simpa only [hf] using hL.const_mul (k * offset)⁻¹
  · rw [hν, integral_withDensity_eq_integral_toReal_smul hp htop]
    simp only [ENNReal.toReal_ofReal (hp0 _), smul_eq_mul]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun u => (he u).symm)

variable [DecidableEq κ]

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
private theorem measurable_affine (A : Matrix κ ι ℝ) (m : κ → ℝ) :
    Measurable (fun z : ι → ℝ => m + A *ᵥ z) := by
  unfold Matrix.mulVec dotProduct
  fun_prop

private theorem gaussian_affine_coords (A : Matrix κ ι ℝ) (m : κ → ℝ)
    (S : Matrix ι ι ℝ) (hS : S.PosSemidef) :
    (Bg.gaussianCoords 0 S).map (fun z => m + A *ᵥ z) =
      Bg.gaussianCoords m (A * S * Aᵀ) := by
  let L := (Matrix.toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap
  let f (v : EuclideanSpace ℝ ι) := WithLp.toLp 2 m + L v
  have hf : Measurable f := measurable_const.add L.continuous.measurable
  have ho {α : Type} [Fintype α] : Measurable (@WithLp.ofLp 2 (α → ℝ)) :=
    (PiLp.continuous_ofLp 2 (fun _ : α => ℝ)).measurable
  have he : (fun z => m + A *ᵥ z) ∘ WithLp.ofLp = WithLp.ofLp ∘ f := rfl
  rw [Bg.gaussianCoords, Measure.map_map (measurable_affine A m) ho, he,
    ← Measure.map_map ho hf]
  have h := Bg.GaussianAffineImage.proof (0 : EuclideanSpace ℝ ι)
    (WithLp.toLp 2 m) S A hS
  change (multivariateGaussian 0 S).map f = _ at h
  rw [WithLp.toLp_zero, h, map_zero, add_zero]
  rfl

private theorem tangent_sample_coords {n : ℕ} (T : ι → Sph n) (m : TangentIndex ι n → ℝ)
    (g : ℝ) (Z : AmbientIndex ι n → ℝ) (x : ι) :
    (tangentFields T (m + (g • tangentRows T) *ᵥ Z) x : Amb n) =
      tangentSample T (fun y => (tangentFields T m y : Amb n)) g Z x := by
  rw [field_add, Matrix.smul_mulVec, field_smul, tangentRows_project]
  rfl

private theorem tangent_sample_law {n : ℕ} (T : ι → Sph n) (C : Matrix ι ι ℝ)
    (m : TangentIndex ι n → ℝ) {b : ℝ} (hb : 0 < b) (hC : C.PosDef) :
    (Bg.gaussianCoords 0 (componentwise n C)).map
        (fun Z => m + ((√b)⁻¹ • tangentRows T) *ᵥ Z) =
      Bg.gaussianCoords m (b⁻¹ • covariance C T) := by
  rw [gaussian_affine_coords _ _ _ (componentwise_posDef hC).posSemidef]
  have h : (√b)⁻¹ * (√b)⁻¹ = b⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hb.le]
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h,
    covariance]

omit [DecidableEq ι] in
private theorem card_tangent_index {n : ℕ} (T : ι → Sph n) :
    (Fintype.card (TangentIndex ι n) : ℝ) = ((n : ℝ) - 1) * Fintype.card ι := by
  cases n with
  | zero =>
    have he : IsEmpty ι := ⟨fun x => by
      have h := Bg.HarmonicsZonal.tangent_finrank (T x)
      omega⟩
    simp
  | succ n =>
    simp [Fintype.card_prod, Nat.cast_succ, mul_comm]

private theorem tangent_normalizer {n : ℕ} (T : ι → Sph n) {C : Matrix ι ι ℝ}
    (hC : C.PosDef) {b : ℝ} (hb : 0 < b) :
    √((b⁻¹ : ℝ) • covariance C T).det *
      (2 * Real.pi) ^ ((Fintype.card (TangentIndex ι n) : ℝ) / 2) =
    (2 * Real.pi / b) ^ (((n : ℝ) - 1) * Fintype.card ι / 2) *
      C.det ^ (((n : ℝ) - 1) / 2) * √(1 + C * radialError C T).det := by
  have hCpow : √(C.det ^ (n - 1)) = C.det ^ (((n : ℝ) - 1) / 2) := by
    cases n with
    | zero =>
      have he : IsEmpty ι := ⟨fun x => by
        have h := Bg.HarmonicsZonal.tangent_finrank (T x)
        omega⟩
      simp
    | succ n =>
      rw [Nat.succ_sub_one, Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hC.det_pos.le]
      push_cast
      congr 1
      ring
  rw [Matrix.det_smul, covariance_det T hC, Real.sqrt_mul (pow_nonneg (inv_nonneg.mpr hb.le) _),
    Real.sqrt_mul (pow_nonneg hC.det_pos.le _), hCpow, Real.sqrt_eq_rpow (b⁻¹ ^ _),
    ← Real.rpow_natCast_mul (inv_nonneg.mpr hb.le), Real.inv_rpow hb.le,
    card_tangent_index T, Real.div_rpow (by positivity) hb.le]
  ring

end

end SigmaModel.GaussianCoordinates

namespace SigmaModel

open GaussianCoordinates

theorem TangentIntegral.proof : TangentIntegral.Stmt := by
  intro ι ρ _ _ _ n T D C F b φ hC hD hb hφ hbound μ ν lhs rhs
  let B := design D T
  let G := covariance C T
  let m := meanCoords D C T F
  let f := flatten F
  let S : Matrix (TangentIndex ι n) (TangentIndex ι n) ℝ := b⁻¹ • G
  let g := (√b)⁻¹
  let Q (Z : AmbientIndex ι n → ℝ) := m + (g • tangentRows T) *ᵥ Z
  let ψ (u : TangentIndex ι n → ℝ) := φ (fun x => (tangentFields T u x : Amb n))
  let E : Matrix (TangentIndex ι n) (TangentIndex ι n) ℝ := G⁻¹ - Bᵀ * B
  let L (u : TangentIndex ι n → ℝ) :=
    Real.exp (-b * ((B *ᵥ u + f) ⬝ᵥ (B *ᵥ u + f)) / 2) * ψ u
  let R (u : TangentIndex ι n → ℝ) :=
    ψ u * Real.exp (b * (u ⬝ᵥ (E *ᵥ u) - m ⬝ᵥ (E *ᵥ m)) / 2)
  have hm (x : ι) : (tangentFields T m x : Amb n) = μ x := mean_field D C T F x
  have hsample (Z) (x : ι) : (tangentFields T (Q Z) x : Amb n) =
      tangentSample T μ g Z x := by
    simpa only [Q, hm] using tangent_sample_coords T m g Z x
  have hψ : Measurable ψ := by
    change Measurable (φ ∘ (fun z : TangentFields T => fun x => (z x : Amb n)) ∘ fieldEquiv T)
    have hc : Measurable (fun z : TangentFields T => fun x => (z x : Amb n)) :=
      Measurable.of_eval fun x => measurable_subtype_coe.comp (measurable_pi_apply x)
    exact hφ.comp (hc.comp (fieldEquiv T).measurable)
  have hψb : ∃ M, ∀ u, |ψ u| ≤ M := by
    obtain ⟨M, hM⟩ := hbound
    exact ⟨M, fun u => hM _⟩
  have hstation : G⁻¹ *ᵥ m = -(Bᵀ *ᵥ f) := by
    change (covariance C T)⁻¹ *ᵥ meanCoords D C T F = _
    rw [meanCoords, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul,
      Matrix.one_mulVec]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (covariance_posDef T hC).isUnit
  obtain ⟨hL, hR, hI⟩ := coordinate_integral B G f m b ψ (design_gram_posDef D T hD)
    (covariance_posDef T hC) hb hψ hψb hstation
  have hle : lhs ∘ fieldEquiv T = L := by
    funext u
    change Real.exp (-b * (∑ r, ‖affineField D F (fun x => (fieldEquiv T u x : Amb n)) r‖ ^ 2)
      / 2) * _ = _
    rw [fieldEquiv_apply, affine_norm D T F]
  have hre : R ∘ Q = rhs := by
    funext Z
    dsimp only [Function.comp_apply, R, ψ, E, g]
    rw [← error_form D T hC, ← error_form D T hC]
    simp only [hsample, hm, rhs]
    rfl
  have hmap : ν.map Q = Bg.gaussianCoords m S := tangent_sample_law T C m hb hC
  have hQ : Measurable Q := measurable_affine _ _
  have hRm : Measurable R := by
    dsimp only [R, dotProduct, Matrix.mulVec]
    fun_prop
  have hRmap : Integrable R (ν.map Q) := hmap.symm ▸ hR
  let mp := fieldEquiv_volume T
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Z x
    have hmean := ((TangentGaussian.proof ι ρ n T D C hC).2.2.2 F (0 : TangentFields T)).1
    have hμ : μ x ∈ Bg.SpinTangent (T x) :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hmean x)
    exact (Bg.SpinTangent (T x)).add_mem hμ
      ((Bg.SpinTangent (T x)).smul_mem _ (tang_mem (T x) _))
  · apply (mp.integrable_comp_emb (fieldEquiv T).measurableEmbedding).mp
    rwa [hle]
  · rw [← hre]
    exact (integrable_map_measure hRm.aestronglyMeasurable hQ.aemeasurable).mp hRmap
  · rw [← mp.integral_comp (fieldEquiv T).measurableEmbedding lhs]
    change (∫ u, (lhs ∘ fieldEquiv T) u) = _
    rw [hle]
    change (∫ u, L u) = _ at hI
    rw [hI]
    have hIR : (∫ u, R u ∂Bg.gaussianCoords m S) = ∫ Z, rhs Z ∂ν := by
      rw [← hmap, integral_map hQ.aemeasurable hRm.aestronglyMeasurable, ← hre]
      rfl
    have hnorm := tangent_normalizer T hC hb
    have hcost := affine_norm D T F m
    dsimp only at hcost
    simp only [hm] at hcost
    rw [hIR, ← hcost, hnorm]

end SigmaModel
