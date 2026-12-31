module

public import SigmaModel.Proofs.Point.FreeHeat.Pullback
public import SigmaModel.Proofs.Tools.SphereBasics.Box

/-! Crossing-bond drift for PointFreeGenerator and PointFreeHeatApprox,
L7458–L7463 and survey §3.3. -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.FreeHeat

noncomputable section

variable {n t w : ℕ}

/-- Real vectors embedded in the complex Euclidean space. -/
def complexVec (g : Amb n) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i => (g i : ℂ)

theorem complexVec_norm (g : Amb n) : ‖complexVec g‖ = ‖g‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp [complexVec]

theorem complexVec_inner (g : Amb n) (d : EuclideanSpace ℂ (Fin n)) :
    ⟪complexVec g, d⟫_ℂ = ∑ k : Fin n, (g k : ℂ) * d k := by
  simp [PiLp.inner_apply, RCLike.inner_apply, complexVec, mul_comm]

theorem continuous_exteriorField (I : Finset (Site t w)) (x : I) :
    Continuous (fun q : Config (Site t w) n => Bg.exteriorField I q x) := by
  unfold Bg.exteriorField
  apply continuous_finsetSum
  intro i _
  apply Continuous.add
  · split
    · exact continuous_const
    · exact continuous_subtype_val.comp (continuous_apply _)
  · split
    · exact continuous_const
    · exact continuous_subtype_val.comp (continuous_apply _)

theorem continuous_complexVec : Continuous (complexVec : Amb n → EuclideanSpace ℂ (Fin n)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ i))

variable (I : Finset (Site t w)) {μ : Measure (Config (Site t w) n)}
    {ν : Measure (Config I n)} [SFinite ν] {c : ENNReal}

@[expose] def driftSite (x : I) (d : FormL2 ν) (q : Config (Site t w) n) : ℂ :=
  ⟪complexVec (Bg.exteriorField I q x), d (I.restrict q, x)⟫_ℂ

omit [SFinite ν] in
theorem driftSite_bound (x : I) (d : FormL2 ν) (q : Config (Site t w) n) :
    ‖driftSite I x d q‖ ≤ 4 * ‖d (I.restrict q, x)‖ := by
  unfold driftSite
  refine (norm_inner_le_norm _ _).trans ?_
  rw [complexVec_norm]
  exact mul_le_mul_of_nonneg_right (Tools.exteriorField_norm_le_four I q x) (norm_nonneg _)

theorem driftSite_memLp (hc : c ≠ ⊤) (h : μ.map I.restrict ≤ c • ν)
    (x : I) (d : FormL2 ν) : MemLp (driftSite I x d) 2 μ := by
  let J := pullLp (E := EuclideanSpace ℂ (Fin n)) (Finset.measurable_restrict I) hc h
  let v := J (slice x d)
  have hv : v =ᵐ[μ] fun q => d (I.restrict q, x) :=
    (pullLp_ae _ hc h _).trans
      ((⟨Finset.measurable_restrict I, Measure.absolutelyContinuous_of_le_smul h⟩ :
        Measure.QuasiMeasurePreserving I.restrict μ ν).ae_eq_comp (slice_ae x d))
  have hm : Measurable (driftSite I x d) :=
    continuous_inner.measurable.comp
      ((continuous_complexVec.comp (continuous_exteriorField I x)).measurable.prodMk
        ((Lp.stronglyMeasurable d).measurable.comp
          ((Finset.measurable_restrict I).prodMk measurable_const)))
  apply ((Lp.memLp v).norm.const_mul 4).mono' hm.aestronglyMeasurable
  filter_upwards [hv] with q hq
  rw [hq]
  exact driftSite_bound I x d q

/-- Square-integrability of the total correction due to deleted bonds. -/
@[expose] def drift (hc : c ≠ ⊤) (h : μ.map I.restrict ≤ c • ν) (d : FormL2 ν) : FunL2 μ :=
  ∑ x : I, (driftSite_memLp I hc h x d).toLp _

theorem drift_ae (hc : c ≠ ⊤) (h : μ.map I.restrict ≤ c • ν) (d : FormL2 ν) :
    drift I hc h d =ᵐ[μ] fun q => ∑ x : I, ∑ k : Fin n,
      (Bg.exteriorField I q x k : ℂ) * d (I.restrict q, x) k := by
  unfold drift
  filter_upwards [Lp.coeFn_finsetSum (Finset.univ : Finset I)
      (fun x => (driftSite_memLp I hc h x d).toLp _),
    ae_all_iff.mpr (fun x => (driftSite_memLp I hc h x d).coeFn_toLp)] with q hq hx
  rw [hq]
  simp only [Finset.sum_apply, hx, driftSite, complexVec_inner]

end

end SigmaModel.FreeHeat
