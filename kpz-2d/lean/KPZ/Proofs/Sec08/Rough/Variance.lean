module

public import KPZ.Statements.Sec08.Removal
import KPZ.Proofs.Foundations.Projections
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Sec08.Rough.Grid
import KPZ.Proofs.Sec08.Rough.Height
import KPZ.Proofs.Sec08.Rough.Null
import KPZ.Proofs.Sec08.Rough.Projection
import KPZ.Proofs.Sec08.Rough.Ratio
import KPZ.Proofs.Sec08.Rough.Region

/-!
# Lemma 8.6: the variance bound by the Efron–Stein inequality

From the proof of Lemma 8.6: "Given the noise on all but one interval, the
conditional variance of `𝔉` equals that of the log ratio for removing this interval alone. Summing
the means of these variances bounds `Var[𝔉]` by Efron–Stein, hence by `Ck`."

The σ-algebras `𝒢_i` of the noise on the `k` cells are independent (`Foundations.NoiseIndependence`)
and `𝔉` is measurable for their join up to a null set (`Foundations.Locality`,
`Foundations.NoiseGeneration`).
By `Foundations.EfronStein`, `Var 𝔉 ≤ ∑_j E[(𝔉 - E[𝔉 | 𝒢_{≠j}])²]`. The mass with the `j`-th cell
removed is measurable for `𝒢_{≠j}`, and `E[(𝔉 - E[𝔉 | 𝒢_{≠j}])²] ≤ E[(𝔉 - log M^{I \ K_j})²]`, the
second moment of the log ratio of the removal of `K_j`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Rough

/-- **Variance bound.** Given the second moment bound `C` for the log ratio of every removal of the
middle half of an interval of length at most four, `Var 𝔉 ≤ k C`. -/
theorem variance_height_le {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    {s t : ℝ} (h : s + 2 < t) {k : ℕ} (hk : 2 ≤ k) (hkt : t - s - 2 ≤ k) (x y : Plane) {C : ℝ}
    (hC0 : 0 ≤ C)
    (hC : ∀ (I : Set ℝ) (a b : ℝ), MeasurableSet I → Bornology.IsBounded I → s ≤ a → a < b → b ≤ t → b - a ≤ 4 →
      ∫⁻ ω, ENNReal.ofReal ((Real.log (mass η d v ξ I s t
            (Kernel.const Ω (Measure.dirac (x, y))) ω).toReal -
          Real.log (mass η d v ξ (I \ middleHalf a b) s t
            (Kernel.const Ω (Measure.dirac (x, y))) ω).toReal) ^ 2) ∂P ≤ ENNReal.ofReal C) :
    variance (twoEndedHeight η d v ξ s t x y) P ≤ k * C := by
  have hξw := hξ.toIsWhiteNoise
  have hk0 : 0 < k := by omega
  have : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩
  have hst : s < t := by linarith
  let K : Fin k → Set ℝ := fun i => gridCell s t k i
  have hK : ∀ i, MeasurableSet (K i) := fun i => measurableSet_gridCell i
  let 𝒢 : Fin k → MeasurableSpace Ω := fun i => noiseSigma ξ (K i ×ˢ Set.univ)
  have h𝒢 : ∀ i, 𝒢 i ≤ mΩ := fun i => KPZ.Foundations.Regional.noiseSigma_le hξw
  have hind : iIndep 𝒢 P := by
    refine KPZ.Foundations.noiseIndependence l Ω P ξ hξw (fun i : Fin k => K i ×ˢ Set.univ)
      fun i j hij => ?_
    beta_reduce
    rw [Set.prod_inter_prod, Set.inter_self]
    refine spaceTimeMeasure_prod_univ ?_
    exact Set.Subsingleton.measure_zero
      (gridCell_inter_subsingleton h hk0 (fun e => hij (Fin.ext e))) _
  set F := twoEndedHeight η d v ξ s t x y with hFdef
  have hF2 : MemLp F 2 P :=
    KPZ.Foundations.twoEndedIntegrable η d v l hd hv hdl Ω P ξ hξw s t (by linarith) x y 2
      (by simp)
  have hFlog := height_ae_eq_log_mass (η := η) hd hv hdl hξw (by linarith : s + 2 ≤ t) x y
  -- `F` is measurable for the join, up to a null set
  have hFmeas : AEStronglyMeasurable[⨆ i, 𝒢 i] F P := by
    obtain ⟨f, hf, hff⟩ := exists_measurable_log_mass (η := η) hd hv hdl hξ K hK
      (I := Set.Icc (s + 1) (t - 1)) measurableSet_Icc (by simpa using cover h hk0) hst x y
    exact ⟨f, hf.stronglyMeasurable, hFlog.trans hff⟩
  have hES := KPZ.Foundations.efronStein Ω (Fin k) P F hF2 𝒢 h𝒢 hind hFmeas
  refine hES.trans ?_
  calc ∑ j, ∫ ω, (F ω - (condExp (⨆ i ≠ j, 𝒢 i) P F) ω) ^ 2 ∂P ≤ ∑ _j : Fin k, C := ?_
    _ = k * C := by simp
  refine Finset.sum_le_sum fun j _ => ?_
  have hm : (⨆ i ≠ j, 𝒢 i) ≤ mΩ := iSup₂_le fun i _ => h𝒢 i
  -- the log ratio of the removal of the `j`-th cell
  let I0 : Set ℝ := Set.Icc (s + 1) (t - 1)
  have hmeasI0 := det_mass_facts (η := η) hd hv hdl hξw (I := I0) measurableSet_Icc hst (x, y)
  have hmh : MeasurableSet (middleHalf (gridLeft s t k j) (gridRight s t k j)) :=
    measurableSet_Icc
  have hmeasI1 := det_mass_facts (η := η) hd hv hdl hξw (I := I0 \ middleHalf (gridLeft s t k j)
    (gridRight s t k j)) (measurableSet_Icc.diff hmh) hst (x, y)
  let L : Ω → ℝ := fun ω => Real.log (mass η d v ξ I0 s t
      (Kernel.const Ω (Measure.dirac (x, y))) ω).toReal -
    Real.log (mass η d v ξ (I0 \ middleHalf (gridLeft s t k j) (gridRight s t k j)) s t
      (Kernel.const Ω (Measure.dirac (x, y))) ω).toReal
  have hLm : Measurable L :=
    (Real.measurable_log.comp (ENNReal.measurable_toReal.comp hmeasI0.1)).sub
      (Real.measurable_log.comp (ENNReal.measurable_toReal.comp hmeasI1.1))
  obtain ⟨hL2, hLint⟩ := memLp_two_of_lintegral_le hLm hC0
    (hC I0 (gridLeft s t k j) (gridRight s t k j) measurableSet_Icc (Metric.isBounded_Icc _ _) (gridLeft_ge h hk0 hkt j)
      (gridLeft_lt h hk0 j) (gridRight_le h hk0 hkt j.2) (gridRight_sub_gridLeft hk0 hkt j))
  -- the mass with the `j`-th cell removed is measurable for the other cells
  have : Nonempty {i : Fin k // i ≠ j} := by
    by_cases hj : j.val = 0
    · exact ⟨⟨⟨1, by omega⟩, fun e => by simp [Fin.ext_iff, hj] at e⟩⟩
    · exact ⟨⟨⟨0, hk0⟩, fun e => hj (by simp [← e])⟩⟩
  have hdiff : I0 \ middleHalf (gridLeft s t k j) (gridRight s t k j) = I0 \ K j := by
    rw [middleHalf_grid]
  obtain ⟨g, hg, hgae⟩ := exists_measurable_log_mass (η := η) hd hv hdl hξ
    (ι := {i : Fin k // i ≠ j}) (fun i => K i.1) (fun i => hK i.1)
    (I := I0 \ middleHalf (gridLeft s t k j) (gridRight s t k j)) (measurableSet_Icc.diff hmh)
    (by rw [hdiff]; exact activeSet_subset_diff h hk0 j) hst x y
  have hsup : (⨆ i : {i : Fin k // i ≠ j}, noiseSigma ξ (K i.1 ×ˢ (Set.univ : Set Plane))) =
      ⨆ i ≠ j, 𝒢 i := (iSup_subtype' (p := fun i => i ≠ j) (f := fun i _ => 𝒢 i)).symm
  rw [hsup] at hg
  have hFg : (fun ω => F ω - g ω) =ᵐ[P] L := by
    filter_upwards [hFlog, hgae] with ω h1 h2
    have h1' : F ω = Real.log (mass η d v ξ I0 s t
      (Kernel.const Ω (Measure.dirac (x, y))) ω).toReal := h1
    show F ω - g ω = L ω
    rw [h1', ← h2]
  have hgmem : MemLp g 2 P := by
    refine (hF2.sub hL2).ae_eq ?_
    filter_upwards [hFlog, hgae] with ω h1 h2
    have h1' : F ω = Real.log (mass η d v ξ I0 s t
      (Kernel.const Ω (Measure.dirac (x, y))) ω).toReal := h1
    show F ω - L ω = g ω
    rw [← h2]
    simp only [L, h1']
    ring
  calc ∫ ω, (F ω - (condExp (⨆ i ≠ j, 𝒢 i) P F) ω) ^ 2 ∂P ≤ ∫ ω, (F ω - g ω) ^ 2 ∂P :=
        integral_sq_sub_condExp_le hm hF2 hgmem (hg.stronglyMeasurable.aestronglyMeasurable)
    _ = ∫ ω, L ω ^ 2 ∂P := integral_congr_ae (by filter_upwards [hFg] with ω hω; rw [hω])
    _ ≤ C := hLint

end KPZ.Rough
