module

public import SigmaModel.Proofs.FormCalc.Additive.Separated
public import SigmaModel.Proofs.FormCalc.Additive.Measurable

/-!
# The fibre response bound over separated regions (L5633–L5644)
-/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Bg
open scoped InnerProductSpace ComplexConjugate

namespace SigmaModel.FormCalc.Additive

variable {I : Type} [Fintype I] {n t w : ℕ}
    {D : Regions I n t w}

structure Fibre (D : Regions I n t w) where
  hn : 0 < n
  β : ℝ
  η : Config (Site t w) n

variable (B : Fibre D)

@[expose] noncomputable def Fibre.law : Measure (Config (Site t w) n) :=
  condUpdate B.β D.union B.η

@[expose] noncomputable def Fibre.regionLaw (i : I) : Measure (Config (D.Q i) n) :=
  condLaw B.β (D.Q i) B.η

instance : IsProbabilityMeasure B.law := by
  unfold Fibre.law condUpdate
  let := isProbabilityMeasure_condLaw B.hn B.β D.union B.η
  infer_instance

instance (i : I) : IsProbabilityMeasure (B.regionLaw i) :=
  isProbabilityMeasure_condLaw B.hn B.β (D.Q i) B.η

private theorem Fibre.product : MeasurePreserving (fun q i => (D.Q i).restrict q)
    B.law (Measure.pi B.regionLaw) :=
  D.product_preserving B.hn B.β B.η

private theorem Fibre.marginal (i : I) :
    MeasurePreserving (D.Q i).restrict B.law (B.regionLaw i) :=
  marginal_preserving (μ := B.law) B.regionLaw
    (fun (q : Config (Site t w) n) (j : I) => (D.Q j).restrict q) B.product i

private noncomputable def liftScalar (i : I) (f : FunL2 (B.regionLaw i)) : FunL2 B.law :=
  Lp.compMeasurePreserving (D.Q i).restrict (B.marginal i) f

private theorem liftScalar_norm (i : I) (f : FunL2 (B.regionLaw i)) :
    ‖liftScalar B i f‖ = ‖f‖ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (D.Q i).restrict (B.marginal i)).norm_map f

private theorem liftScalar_ae (i : I) (f : FunL2 (B.regionLaw i)) :
    liftScalar B i f =ᵐ[B.law] fun q => f ((D.Q i).restrict q) :=
  Lp.coeFn_compMeasurePreserving f (B.marginal i)

private noncomputable def errorClass (F : LocalFun (Site t w) n) : FunL2 B.law :=
  ((PointSlow.val_memLp B.law D.X).sub (PointSlow.val_memLp B.law F)).toLp
    (fun q => D.X.val q - F.val q)

private theorem errorClass_ae (F : LocalFun (Site t w) n) :
    errorClass B F =ᵐ[B.law] fun q => D.X.val q - F.val q :=
  ((PointSlow.val_memLp B.law D.X).sub (PointSlow.val_memLp B.law F)).coeFn_toLp

private theorem Fibre.invariant (i : I) :
    B.law.bind (condUpdate B.β (D.Q i)) = B.law :=
  (CondTower.proof n t w B.hn B.β (D.Q i) D.union (D.subset_union i) B.η).1

private theorem region_pairing (F : LocalFun (Site t w) n) (i : I)
    (f : FunL2 (B.regionLaw i)) :
    let h := fun q => conj (f ((D.Q i).restrict q)) * (D.X.val q - F.val q)
    Integrable h B.law ∧ ⟪liftScalar B i f, errorClass B F⟫_ℂ = ∫ q, h q ∂B.law := by
  intro h
  have he : (fun q => ⟪liftScalar B i f q, errorClass B F q⟫_ℂ) =ᵐ[B.law] h := by
    filter_upwards [liftScalar_ae B i f, errorClass_ae B F] with q hf hF
    simp [hf, hF, RCLike.inner_apply, h, mul_comm]
  exact ⟨(L2.integrable_inner (𝕜 := ℂ) _ _).congr he,
    (L2.inner_def _ _).trans (integral_congr_ae he)⟩

private theorem region_energy_integrable (F : LocalFun (Site t w) n) (Q : Finset (Site t w)) :
    Integrable (fun q => ∑ x ∈ Q, ‖F.grad q x‖ ^ 2) B.law :=
  Continuous.integrable_of_hasCompactSupport
    (continuous_finsetSum Q fun x _ => (PointDual.continuous_grad F x).norm.pow 2)
    (HasCompactSupport.of_compactSpace _)

private theorem region_dual (F : LocalFun (Site t w) n) (i : I)
    (V : FormL2 (B.regionLaw i)) (f : FunL2 (B.regionLaw i))
    (ha : GraphAdjoint (gradGraph (B.regionLaw i)) V f) :
    let Y := PointDual.restrictTest (D.Q i) B.η (D.Y i)
    2 * (⟪(PointSlow.cylinderPair (B.regionLaw i) Y).snd, V⟫_ℂ).re - ‖V‖ ^ 2 ≤
      (∫ q, ∑ x ∈ D.Q i, ‖F.grad q x‖ ^ 2 ∂B.law) +
        2 * (⟪liftScalar B i f, errorClass B F⟫_ℂ).re := by
  classical
  intro Y
  let E := fun q : Config (Site t w) n => ∑ x ∈ D.Q i, ‖F.grad q x‖ ^ 2
  let J := fun q : Config (Site t w) n =>
    conj (f ((D.Q i).restrict q)) * (D.X.val q - F.val q)
  obtain ⟨hJ, hpair⟩ := region_pairing B F i f
  have hE : Integrable E B.law := region_energy_integrable B F (D.Q i)
  obtain ⟨_, hEi, hEeq⟩ := CondLawFubini.proof n t w B.hn B.β
    B.law (D.Q i) (B.invariant i) ℝ E hE
  obtain ⟨_, hJi, hJeq⟩ := CondLawFubini.proof n t w B.hn B.β
    B.law (D.Q i) (B.invariant i) ℂ J hJ
  let a := 2 * (⟪(PointSlow.cylinderPair (B.regionLaw i) Y).snd, V⟫_ℂ).re - ‖V‖ ^ 2
  have hpt : ∀ᵐ q ∂B.law, a ≤
      (∫ r, E (glue (D.Q i) r q) ∂condLaw B.β (D.Q i) q) +
        2 * (∫ r, J (glue (D.Q i) r q) ∂condLaw B.β (D.Q i) q).re := by
    filter_upwards [D.ae_exterior B.β B.η] with q hq
    rw [D.law_eq B.β i hq]
    let Xq := PointDual.restrictTest (D.Q i) q D.X
    let Fq := PointDual.restrictTest (D.Q i) q F
    have h := local_dual_bound (B.regionLaw i) Y Xq Fq
      (D.X.val q - (D.Y i).val q) (fun r => by
        simp only [Y, Xq, PointDual.restrictTest_val]
        exact D.input_add_const i hq r) V f ha
    have he (r : Config (D.Q i) n) : ∑ x, ‖Fq.grad r x‖ ^ 2 =
        E (glue (D.Q i) r q) := by
      simp only [Fq, PointDual.restrictTest_grad, E]
      simpa only [Finset.univ_eq_attach] using
        (Finset.sum_attach (D.Q i) (fun x => ‖F.grad (glue (D.Q i) r q) x‖ ^ 2))
    have hj (r : Config (D.Q i) n) :
        conj (f r) * (Xq.val r - Fq.val r) = J (glue (D.Q i) r q) := by
      simp only [J, Xq, Fq, PointDual.restrictTest_val]
      congr 3
      funext x
      exact (glue_of_mem _ _ x.property).symm
    simp_rw [he, hj] at h
    exact h
  have hi : Integrable (fun q =>
      (∫ r, E (glue (D.Q i) r q) ∂condLaw B.β (D.Q i) q) +
        2 * (∫ r, J (glue (D.Q i) r q) ∂condLaw B.β (D.Q i) q).re) B.law :=
    hEi.add ((Complex.reCLM.integrable_comp hJi).const_mul 2)
  have hle := integral_mono_ae (integrable_const a) hi hpt
  have hJi' : Integrable (fun q =>
      (∫ r, J (glue (D.Q i) r q) ∂condLaw B.β (D.Q i) q).re) B.law :=
    Complex.reCLM.integrable_comp hJi
  have hre : (∫ q, (∫ r, J (glue (D.Q i) r q) ∂condLaw B.β (D.Q i) q).re ∂B.law) =
      (∫ q, ∫ r, J (glue (D.Q i) r q) ∂condLaw B.β (D.Q i) q ∂B.law).re :=
    Complex.reCLM.integral_comp_comm hJi
  rw [integral_const, probReal_univ, one_smul,
    integral_add hEi (hJi'.const_mul 2), integral_const_mul, hre] at hle
  change a ≤ (∫ q, ∫ r, E (glue (D.Q i) r q) ∂condLaw B.β (D.Q i) q ∂B.law) +
    2 * (∫ q, ∫ r, J (glue (D.Q i) r q) ∂condLaw B.β (D.Q i) q ∂B.law).re at hle
  rw [hEeq, hJeq, ← hpair] at hle
  exact hle

private theorem sum_region_energy_le [NeZero t] [NeZero w]
    (F : LocalFun (Site t w) n) :
    ∑ i, (∫ q, ∑ x ∈ D.Q i, ‖F.grad q x‖ ^ 2 ∂B.law) ≤
      ∫ q, ∑ x, ‖F.grad q x‖ ^ 2 ∂B.law := by
  classical
  rw [← integral_finsetSum _ (fun i _ => region_energy_integrable B F (D.Q i))]
  refine integral_mono (integrable_finsetSum _ (fun i _ =>
    region_energy_integrable B F (D.Q i))) (region_energy_integrable B F Finset.univ) ?_
  intro q
  change ∑ i, ∑ x ∈ D.Q i, ‖F.grad q x‖ ^ 2 ≤ _
  rw [← Finset.sum_biUnion (fun i _ j _ hij => D.disjoint i j hij)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun x _ _ => sq_nonneg _)

private theorem sum_dual_le [NeZero t] [NeZero w]
    (F : LocalFun (Site t w) n) (V : ∀ i, FormL2 (B.regionLaw i))
    (f : ∀ i, FunL2 (B.regionLaw i))
    (ha : ∀ i, GraphAdjoint (gradGraph (B.regionLaw i)) (V i) (f i))
    {z : ℝ} (hz : 0 < z) :
    ∑ i, (2 * (⟪(PointSlow.cylinderPair (B.regionLaw i)
      (PointDual.restrictTest (D.Q i) B.η (D.Y i))).snd, V i⟫_ℂ).re -
      ‖V i‖ ^ 2 - z⁻¹ * ‖f i‖ ^ 2) ≤
      (∫ q, ∑ x, ‖F.grad q x‖ ^ 2 ∂B.law) +
        z * ∫ q, ‖D.X.val q - F.val q‖ ^ 2 ∂B.law := by
  let g (i : I) := liftScalar B i (f i)
  have hg : ∀ i j, i ≠ j → ⟪g i, g j⟫_ℂ = 0 := by
    intro i j hij
    exact independent_inner_zero (μ := B.law) B.regionLaw
      (fun (q : Config (Site t w) n) (k : I) => (D.Q k).restrict q) B.product f
      (fun k => adjoint_mean_zero (B.regionLaw k) (V k) (f k) (ha k)) i j hij
  have hb := orthogonal_dual_le g hg (errorClass B F) hz
  have he : ‖errorClass B F‖ ^ 2 =
      ∫ q, ‖D.X.val q - F.val q‖ ^ 2 ∂B.law :=
    PointDual.lp_norm_sq_eq_integral _ (errorClass_ae B F)
  rw [he] at hb
  calc
    _ ≤ ∑ i, ((∫ q, ∑ x ∈ D.Q i, ‖F.grad q x‖ ^ 2 ∂B.law) +
        (2 * (⟪g i, errorClass B F⟫_ℂ).re - z⁻¹ * ‖g i‖ ^ 2)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := region_dual B F i (V i) (f i) (ha i)
      have hn : ‖g i‖ = ‖f i‖ := liftScalar_norm B i (f i)
      rw [hn]
      change _ ≤ _ + (2 * (⟪liftScalar B i (f i), errorClass B F⟫_ℂ).re - _)
      linarith only [hi]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (sum_region_energy_le B F) hb

/-- The sum of the regional response minima is bounded by any smooth trial on the fibre. -/
theorem fibre_response_le [NeZero t] [NeZero w] (F : LocalFun (Site t w) n)
    {z : ℝ} (hz : 0 < z) :
    ∑ i, responseMin (B.regionLaw i) (fun q => (D.Y i).val (glue (D.Q i) q B.η)) z ≤
      (∫ q, ∑ x, ‖F.grad q x‖ ^ 2 ∂B.law) +
        z * ∫ q, ‖D.X.val q - F.val q‖ ^ 2 ∂B.law := by
  classical
  let Y i := PointDual.restrictTest (D.Q i) B.η (D.Y i)
  let M i := responseMin (B.regionLaw i) (Y i).val z
  let E := (∫ q, ∑ x, ‖F.grad q x‖ ^ 2 ∂B.law) +
    z * ∫ q, ‖D.X.val q - F.val q‖ ^ 2 ∂B.law
  have hM (i : I) : M i =
      responseMin (B.regionLaw i) (fun q => (D.Y i).val (glue (D.Q i) q B.η)) z := by
    have hv : (Y i).val = fun q => (D.Y i).val (glue (D.Q i) q B.η) :=
      funext (PointDual.restrictTest_val _ _ _)
    exact congrArg (fun X => responseMin (B.regionLaw i) X z) hv
  simp_rw [← hM]
  change ∑ i, M i ≤ E
  by_contra! hgt
  let δ := (∑ i, M i) - E
  have hδ : 0 < δ := sub_pos.mpr hgt
  let ε := δ / (Fintype.card I + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hex (i : I) : ∃ (V : FormL2 (B.regionLaw i)) (f : FunL2 (B.regionLaw i)),
      GraphAdjoint (gradGraph (B.regionLaw i)) V f ∧ M i - ε <
        2 * (⟪(PointSlow.cylinderPair (B.regionLaw i) (Y i)).snd, V⟫_ℂ).re -
          ‖V‖ ^ 2 - z⁻¹ * ‖f‖ ^ 2 := by
    by_contra! hc
    have hL := ResponseDual.proof (B.regionLaw i)
      (PointSlow.cylinderPair (B.regionLaw i) (Y i))
      (PointSlow.cylinderPair_mem _ _) (Y i).val (PointSlow.cylinderPair_val _ _) z hz
    have hle : M i ≤ M i - ε :=
      hL.2 (by rintro _ ⟨V, f, ha, rfl⟩; exact hc V f ha)
    linarith
  choose V f ha hval using hex
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hval i).le)
  have hle := hsum.trans (sum_dual_le B F V f ha hz)
  change ∑ i, (M i - ε) ≤ E at hle
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
  have hεeq : ε * (Fintype.card I + 1) = δ :=
    div_mul_cancel₀ δ (by positivity)
  dsimp only [δ] at hεeq
  linarith

end SigmaModel.FormCalc.Additive
