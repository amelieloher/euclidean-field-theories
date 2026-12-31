module

public import KPZ.Defs.PathFunctionals
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import KPZ.Proofs.Foundations.Profile.Moments
import KPZ.Proofs.Foundations.Profile.Covariance
import Mathlib.Probability.Independence.Integration

/-!
# Weight factorization for a time step

For a fixed tuple of paths, the weights on the new slab are independent of
past-measurable random variables. Their joint mean is the exponential of
the integrated pair covariances.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations.InterpolationProof

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
/-- A fixed path's weight is exactly measurable for the noise of the slab. -/
public theorem measurable_weight_slab {Ω : Type} {ξ : NoiseSpace l → Ω → ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {I : Set ℝ} (hI : MeasurableSet I) (hIf : volume I < ⊤) (X : Path) :
    Measurable[noiseSigma ξ (I ×ˢ Set.univ)] (weight η d v ξ I X) := by
  have hloc : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ I ×ˢ (Set.univ : Set Plane) →
      pathProfile η d v l I X p = 0 := by
    filter_upwards [Profile.ae_profile_eq η hd hv hl hI hIf X] with p hp hout
    have hnot : p.1 ∉ I := fun hin => hout ⟨hin, Set.mem_univ _⟩
    rw [hp]
    simp [pathProfileFun, hnot]
  have hmeas : Measurable[noiseSigma ξ (I ×ˢ Set.univ)] (ξ (pathProfile η d v l I X)) :=
    Measurable.of_comap_le
      (le_iSup₂ (f := fun h _ => MeasurableSpace.comap (ξ h) inferInstance) _ hloc)
  unfold weight
  exact (hmeas.sub_const _).exp

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {ξ : NoiseSpace l → Ω → ℝ}

private theorem region_indep [IsProbabilityMeasure P] (hξ : IsWhiteNoise l ξ P) {S R : Set (ℝ × Plane)}
    (hSR : Disjoint S R) : Indep (noiseSigma ξ S) (noiseSigma ξ R) P := by
  let A : Bool → Set (ℝ × Plane) := fun b => if b then R else S
  have hA : Pairwise (fun i j => spaceTimeMeasure l (A i ∩ A j) = 0) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · change spaceTimeMeasure l (S ∩ R) = 0
      rw [Set.disjoint_iff_inter_eq_empty.mp hSR, measure_empty]
    · change spaceTimeMeasure l (R ∩ S) = 0
      rw [Set.disjoint_iff_inter_eq_empty.mp hSR.symm, measure_empty]
    · exact (hij rfl).elim
  change Indep (noiseSigma ξ (A false)) (noiseSigma ξ (A true)) P
  exact (noiseIndependence l Ω P ξ hξ A hA).indep Bool.false_ne_true

/-- Split the active time set at a deterministic intermediate time. -/
public theorem weight_split (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (X : Path) :
    ∀ᵐ ω ∂P, weight η d v ξ (Set.Icc 0 t) X ω =
      weight η d v ξ (Set.Icc 0 s) X ω * weight η d v ξ (Set.Ioc s t) X ω := by
  have hdis : Disjoint (Set.Icc (0 : ℝ) s) (Set.Ioc s t) :=
    Set.disjoint_left.mpr fun _ ha hb => (not_lt_of_ge ha.2) hb.1
  have he : Set.Icc (0 : ℝ) s ∪ Set.Ioc s t = Set.Icc 0 t := by
    ext x
    constructor
    · rintro (h | h)
      · exact ⟨h.1, h.2.trans hst⟩
      · exact ⟨hs.trans h.1.le, h.2⟩
    · intro h
      by_cases hx : x ≤ s
      · exact Or.inl ⟨h.1, hx⟩
      · exact Or.inr ⟨lt_of_not_ge hx, h.2⟩
  rw [← he]
  exact Additivity.weight_union_ae η hξ hd hv hl measurableSet_Icc measurableSet_Ioc
    measure_Icc_lt_top measure_Ioc_lt_top hdis X

/-- Factor the expectation of a past variable against a product of future weights. -/
public theorem fresh_product [IsProbabilityMeasure P] (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (s t : ℝ) {n : ℕ} (X : Fin n → Path) {Z : Ω → ℝ}
    (hZ : Integrable Z P) (hmZ : Measurable[noiseSigma ξ (Set.Icc 0 s ×ˢ Set.univ)] Z) :
    Integrable (fun ω => Z ω * ∏ i, weight η d v ξ (Set.Ioc s t) (X i) ω) P ∧
    ∫ ω, Z ω * ∏ i, weight η d v ξ (Set.Ioc s t) (X i) ω ∂P =
      (∫ ω, Z ω ∂P) * Real.exp (∑ i, ∑ j ∈ Finset.Ioi i,
        ∫ r in Set.Ioc s t, torusPotential η d v l (X i r - X j r)) := by
  let A := Set.Icc (0 : ℝ) s ×ˢ (Set.univ : Set Plane)
  let B := Set.Ioc s t ×ˢ (Set.univ : Set Plane)
  let W (ω : Ω) := ∏ i, weight η d v ξ (Set.Ioc s t) (X i) ω
  have hdis : Disjoint A B := Set.disjoint_left.mpr fun _ ha hb =>
    (not_lt_of_ge ha.1.2) hb.1.1
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hmW : Measurable[noiseSigma ξ B] W := by
    let : MeasurableSpace Ω := noiseSigma ξ B
    exact Finset.measurable_prod _ fun i _ =>
      measurable_weight_slab hd hv hl measurableSet_Ioc measure_Ioc_lt_top (X i)
  have hind : IndepFun Z W P :=
    indep_of_indep_of_le (region_indep hξ hdis) hmZ.comap_le hmW.comap_le
  obtain ⟨hiW, heW⟩ := moments η d v l hd hv hdl Ω P ξ hξ n (fun _ => Set.Ioc s t)
    (fun _ => measurableSet_Ioc) (fun _ => measure_Ioc_lt_top) X
  refine ⟨hind.integrable_mul hZ hiW, ?_⟩
  change (∫ ω, (Z * W) ω ∂P) = _
  rw [hind.integral_mul_eq_mul_integral hZ.aestronglyMeasurable hiW.aestronglyMeasurable]
  congr 1
  simpa only [W, Set.inter_self, torusPotential] using heW

end KPZ.Foundations.InterpolationProof
