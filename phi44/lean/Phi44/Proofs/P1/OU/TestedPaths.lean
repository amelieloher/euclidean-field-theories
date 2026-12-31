module

public import Phi44.Statements.S1314.DynLimit
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Regularity of tested critical paths

The space integral in the tested process (paper line 4934) is absolutely
integrable and varies continuously in time on a common full-measure set.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs

private theorem ou_measurable_floorSite (R : ℝ) : Measurable (floorSite R) := by
  apply Measurable.of_eval
  intro i
  exact Int.measurable_floor.comp
    (continuous_const.mul (PiLp.continuous_apply 2 _ i)).measurable

private theorem ou_finiteHorizon_majorant
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ → Ω → Field} (hMeas : ∀ t, 0 ≤ t → AEMeasurable (φ t) P)
    (hCont : ∀ᵐ ω ∂P, ∀ x, ContinuousOn (fun t => φ t ω x) (Ici 0))
    {T : ℝ} (hT : 0 ≤ T) {C : ℝ≥0∞} (hC : C < ⊤)
    (hSup : ∀ x : Site, ∫⁻ ω, ⨆ s ∈ Icc 0 T, ENNReal.ofReal (φ s ω x ^ 2) ∂P ≤ C)
    (f : SchwartzTestFn) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ ω ∂P, ∃ bound : Space → ℝ, Integrable bound ∧
      ∀ s ∈ Icc 0 T, ∀ y, ‖f y * (R * φ s ω (floorSite R y))‖ ≤ bound y := by
  let : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
  let τ := denseSeq (Icc (0 : ℝ) T)
  let A (x : Site) (n : ℕ) (ω : Ω) : ℝ := φ (τ n) ω x
  have hA (x : Site) (n : ℕ) : AEMeasurable (A x n) P :=
    (measurable_pi_apply x).comp_aemeasurable (hMeas _ (τ n).2.1)
  let S (x : Site) (ω : Ω) : ℝ≥0∞ :=
    ⨆ n, ENNReal.ofReal (((hA x n).mk (A x n)) ω ^ 2)
  have hS (x : Site) : Measurable (S x) :=
    Measurable.iSup fun n => ((hA x n).measurable_mk.pow_const 2).ennreal_ofReal
  have hAgree : ∀ᵐ ω ∂P, ∀ (x : Site) (n : ℕ), A x n ω = (hA x n).mk (A x n) ω :=
    ae_all_iff.mpr fun x => ae_all_iff.mpr fun n => (hA x n).ae_eq_mk
  have hInt (x : Site) : ∫⁻ ω, S x ω ∂P ≤ C := by
    refine le_trans (lintegral_mono_ae ?_) (hSup x)
    filter_upwards [hAgree] with ω hω
    exact iSup_le fun n => (le_iSup_of_le (τ n : ℝ)
      (le_iSup_of_le (τ n).2 (by
        change ENNReal.ofReal ((hA x n).mk (A x n) ω ^ 2) ≤ ENNReal.ofReal (A x n ω ^ 2)
        rw [← hω x n])))
  have hPoint : ∀ᵐ ω ∂P, ∀ (x : Site) (s : ℝ), s ∈ Icc 0 T →
      ENNReal.ofReal (φ s ω x ^ 2) ≤ S x ω := by
    filter_upwards [hCont, hAgree] with ω hω hEq
    intro x s hs
    have hc : Continuous (fun t : Icc (0 : ℝ) T => ENNReal.ofReal (φ t ω x ^ 2)) :=
      ENNReal.continuous_ofReal.comp
        ((continuousOn_iff_continuous_domRestrict.mp
          ((hω x).mono fun _ ht => ht.1)).pow 2)
    have hClosed : IsClosed {t : Icc (0 : ℝ) T | ENNReal.ofReal (φ t ω x ^ 2) ≤ S x ω} :=
      isClosed_le hc continuous_const
    have hRange : range τ ⊆ {t : Icc (0 : ℝ) T | ENNReal.ofReal (φ t ω x ^ 2) ≤ S x ω} := by
      rintro _ ⟨n, rfl⟩
      change ENNReal.ofReal (A x n ω ^ 2) ≤ S x ω
      rw [hEq x n]
      exact le_iSup (fun n => ENNReal.ofReal (((hA x n).mk (A x n)) ω ^ 2)) n
    exact closure_minimal hRange hClosed
      ((denseRange_denseSeq (Icc (0 : ℝ) T)).closure_range.symm ▸ (mem_univ (⟨s, hs⟩ : Icc 0 T)))
  let B (y : Space) := ENNReal.ofReal (‖f y‖ * R)
  have hB : Measurable B := (f.continuous.norm.mul continuous_const).measurable.ennreal_ofReal
  have hBi : (∫⁻ y, B y) < ⊤ := by
    have h := ((f.integrable (μ := volume)).norm.mul_const R).hasFiniteIntegral
    exact lt_of_le_of_lt (lintegral_mono fun y =>
      ENNReal.ofReal_le_ofReal (le_abs_self (‖f y‖ * R)))
      (by simpa only [hasFiniteIntegral_iff_norm, Real.norm_eq_abs] using h)
  let G (p : Ω × Space) := B p.2 * (1 + S (floorSite R p.2) p.1)
  have hG : Measurable G := by
    have hSite : Measurable (fun p : Ω × Site => S p.2 p.1) :=
      measurable_from_prod_countable_left hS
    exact (hB.comp measurable_snd).mul (measurable_const.add
      (hSite.comp (measurable_fst.prodMk ((ou_measurable_floorSite R).comp measurable_snd))))
  have hGInt : (∫⁻ p, G p ∂P.prod volume) < ⊤ := by
    rw [lintegral_prod_symm' G hG]
    calc
      _ ≤ ∫⁻ y, B y * (1 + C) := by
        apply lintegral_mono
        intro y
        change (∫⁻ ω, B y * (1 + S (floorSite R y) ω) ∂P) ≤ _
        have hSum : Measurable (fun ω => 1 + S (floorSite R y) ω) :=
          measurable_const.add (hS _)
        rw [lintegral_const_mul _ hSum]
        have hAdd := lintegral_add_left (μ := P) (f := fun _ : Ω => (1 : ℝ≥0∞))
          measurable_const (S (floorSite R y))
        change (∫⁻ ω, 1 + S (floorSite R y) ω ∂P) = _ at hAdd
        rw [hAdd]
        simp only [lintegral_const, measure_univ, mul_one]
        gcongr
        exact hInt _
      _ < ⊤ := by
        rw [lintegral_mul_const _ hB]
        exact ENNReal.mul_lt_top hBi (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hC⟩)
  have hSections : ∀ᵐ ω ∂P, (∫⁻ y, G (ω, y)) < ⊤ := by
    rw [lintegral_prod G hG.aemeasurable] at hGInt
    exact ae_lt_top (hG.lintegral_prod_right') hGInt.ne
  have hFinite : ∀ᵐ ω ∂P, ∀ x, S x ω < ⊤ :=
    ae_all_iff.mpr fun x => ae_lt_top (hS x) ((hInt x).trans_lt hC).ne
  filter_upwards [hSections, hFinite, hPoint] with ω hSection hFin hP
  refine ⟨fun y => (G (ω, y)).toReal, ?_, ?_⟩
  · have hm : Measurable (fun y : Space => (G (ω, y)).toReal) :=
      (hG.comp (measurable_const.prodMk measurable_id)).ennreal_toReal
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
    exact (lintegral_mono fun _ => ENNReal.ofReal_toReal_le).trans_lt hSection
  · intro s hs y
    have hx := hFin (floorSite R y)
    have hGy : G (ω, y) ≠ ⊤ :=
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hx⟩)).ne
    apply (ENNReal.ofReal_le_iff_le_toReal hGy).mp
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hR.le, ← Real.norm_eq_abs,
      ← mul_assoc, ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) hR.le)]
    change B y * ENNReal.ofReal |φ s ω (floorSite R y)| ≤ B y * (1 + S (floorSite R y) ω)
    gcongr
    have haux (a : ℝ) : |a| ≤ 1 + a ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (a - 1), sq_nonneg (a + 1)]
    calc
      _ ≤ ENNReal.ofReal (1 + φ s ω (floorSite R y) ^ 2) :=
        ENNReal.ofReal_le_ofReal (haux _)
      _ ≤ _ := by
        rw [ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one]
        exact add_le_add_right (hP _ s hs) 1

/-- For sufficiently small coupling, every tested critical solution is
absolutely integrable at all nonnegative times and has continuous paths. -/
public theorem ou_testedPaths_regular
    (hSup : CriticalDynamicsSupBound.Stmt) (hRev : CriticalLangevinStationaryReversible.Stmt) :
    ∃ g₀ > (0 : ℝ), ∀ g ∈ Set.Ioo 0 g₀,
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
      ∀ (f : SchwartzTestFn) (R : ℝ), 0 < R → ∀ᵐ ω ∂P,
        (∀ t : ℝ, 0 ≤ t → Integrable (fun y : Space => f y * (R * φ (R ^ 2 * t) ω (floorSite R y)))) ∧
        Continuous fun t : ℝ≥0 => rescaledTested φ R f t ω := by
  obtain ⟨d, hd, hD⟩ := hSup
  obtain ⟨e, he, hE⟩ := hRev
  refine ⟨min d e, lt_min hd he, ?_⟩
  intro g hg Ω _ P _ ξ φ hφ f R hR
  have hStat := (hE g ⟨hg.1, hg.2.trans_le (min_le_right _ _)⟩).2 Ω P ξ φ hφ
  have hBound (n : ℕ) : ∀ᵐ ω ∂P, ∃ bound : Space → ℝ, Integrable bound ∧
      ∀ s ∈ Icc 0 (n : ℝ), ∀ y, ‖f y * (R * φ s ω (floorSite R y))‖ ≤ bound y := by
    obtain ⟨C, hC, hCbound⟩ :=
      hD g ⟨hg.1, hg.2.trans_le (min_le_left _ _)⟩ Ω P ξ φ hφ n (Nat.cast_nonneg n)
    exact ou_finiteHorizon_majorant hStat.1.1 hφ.continuous (Nat.cast_nonneg n) hC hCbound f hR
  filter_upwards [ae_all_iff.mpr hBound, hφ.continuous] with ω hω hCont
  have hMeas (s : ℝ) : AEStronglyMeasurable
      (fun y : Space => f y * (R * φ s ω (floorSite R y))) :=
    (f.continuous.measurable.mul (measurable_const.mul
      ((measurable_of_countable (φ s ω)).comp (ou_measurable_floorSite R)))).aestronglyMeasurable
  constructor
  · intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt (R ^ 2 * t)
    obtain ⟨bound, hInt, hDom⟩ := hω n
    exact hInt.mono' (hMeas _) (ae_of_all _ (hDom _ ⟨mul_nonneg (sq_nonneg _) ht, hn.le⟩))
  · apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨n, hn⟩ := exists_nat_gt (R ^ 2 * (t : ℝ))
    obtain ⟨bound, hInt, hDom⟩ := hω n
    have hc : Continuous (fun t : ℝ≥0 => R ^ 2 * (t : ℝ)) :=
      continuous_const.mul NNReal.continuous_coe
    apply continuousAt_of_dominated (bound := bound)
    · exact Eventually.of_forall fun s : ℝ≥0 => hMeas (R ^ 2 * s)
    · filter_upwards [hc.continuousAt.eventually_lt continuousAt_const hn] with s hs
      exact ae_of_all _ (hDom _ ⟨mul_nonneg (sq_nonneg _) s.2, hs.le⟩)
    · exact hInt
    · apply ae_of_all
      intro y
      apply continuousAt_const.mul
      apply continuousAt_const.mul
      have hWithin : Tendsto (fun s : ℝ≥0 => R ^ 2 * (s : ℝ)) (𝓝 t) (𝓝[Ici 0] (R ^ 2 * t)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hc.continuousAt, Eventually.of_forall fun s =>
          mul_nonneg (sq_nonneg _) s.2⟩
      exact Tendsto.comp ((hCont (floorSite R y)).continuousWithinAt
        (show R ^ 2 * (t : ℝ) ∈ Ici 0 from mul_nonneg (sq_nonneg _) t.2)) hWithin

private theorem ou_tested_aemeasurable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : ℝ → Ω → Field} (R t : ℝ) (f : SchwartzTestFn)
    (hφ : AEMeasurable (φ (R ^ 2 * t)) P) : AEMeasurable (rescaledTested φ R f t) P := by
  let ψ := hφ.mk (φ (R ^ 2 * t))
  have hm : Measurable (fun p : Ω × Site => ψ p.1 p.2) :=
    measurable_from_prod_countable_left fun x =>
      (measurable_pi_apply x).comp hφ.measurable_mk
  have h : Measurable (fun p : Ω × Space => f p.2 * (R * ψ p.1 (floorSite R p.2))) :=
    (f.continuous.measurable.comp measurable_snd).mul (measurable_const.mul
      (hm.comp (measurable_fst.prodMk ((ou_measurable_floorSite R).comp measurable_snd))))
  refine (h.stronglyMeasurable.integral_prod_right' (ν := volume)).aemeasurable.congr ?_
  filter_upwards [hφ.ae_eq_mk] with ω hω
  unfold rescaledTested
  change (∫ y : Space, f y * (R * ψ ω (floorSite R y))) =
    ∫ y : Space, f y * (R * φ (R ^ 2 * t) ω (floorSite R y))
  rw [hω]

/-- Every finite family of a.s. continuous tested paths is jointly a.e.-measurable
as a random element of the compact-open path space. -/
public theorem ou_rescaledPath_aemeasurable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : ℝ → Ω → Field} (hStat : IsStationaryProcess φ P)
    (R : ℝ) {n : ℕ} (f : Fin n → SchwartzTestFn)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous fun t : ℝ≥0 => rescaledTested φ R (f j) t ω) :
    AEMeasurable (rescaledPath φ R f) P := by
  have hAll := ae_all_iff.mpr hc
  change AEMeasurable (β := C(ℝ≥0, Fin n → ℝ)) (rescaledPath φ R f) P
  apply NullMeasurable.aemeasurable
  change Measurable (α := NullMeasurableSpace Ω P) (β := C(ℝ≥0, Fin n → ℝ))
    (rescaledPath φ R f)
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  apply Measurable.of_eval
  intro j
  have h := ou_tested_aemeasurable R t (f j) (hStat.1 _ (mul_nonneg (sq_nonneg R) t.2))
  refine (h.nullMeasurable.congr ?_).measurable'
  filter_upwards [hAll] with ω hω
  have hCont : Continuous (fun t : ℝ≥0 => fun j => rescaledTested φ R (f j) t ω) :=
    continuous_pi hω
  unfold rescaledPath toPath
  erw [dite_eq_left hCont]
  rfl

end Phi44.Proofs
