module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Classes in `L²` with an increasing representative

Let `μ` be a measure on `ℝ^X` for which Lebesgue measure is absolutely continuous. A function which is increasing on a set of full measure agrees there with a function which is increasing everywhere
(`exists_monotone_eqOn`): the set is dense, so below and above every point there are points of the set, and the supremum over the points of the set below is finite. Hence the classes in `L²(μ)` with an
increasing representative form a closed convex set (`isClosed_increasingClass`, `convex_increasingClass`), which contains the averages of its elements.

Background for paper `paper/phi44eps.tex`, lines 6146, 6207.
-/

public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace Phi44Eps.Proofs.DiffusionOrder

variable {X : Type*} [Fintype X] {μ : Measure (X → ℝ)}

/-- A function which is increasing on a set of full measure agrees there with an increasing function. -/
theorem exists_monotone_eqOn (hμ : volume ≪ μ) {A : Set (X → ℝ)} (hA : ∀ᵐ u ∂μ, u ∈ A) {F : (X → ℝ) → ℝ} (hF : MonotoneOn F A) :
    ∃ g : (X → ℝ) → ℝ, Monotone g ∧ EqOn g F A := by
  have hd : Dense A := Measure.dense_of_ae (hμ.ae_le hA)
  have below (u : X → ℝ) : ∃ v ∈ A, v ≤ u := by
    obtain ⟨v, hv, hvA⟩ := hd.inter_open_nonempty (univ.pi fun x => Iio (u x)) (isOpen_set_pi finite_univ fun _ _ => isOpen_Iio)
      (univ_pi_nonempty_iff.2 fun _ => nonempty_Iio)
    exact ⟨v, hvA, fun x => (hv x (mem_univ x)).le⟩
  have above (u : X → ℝ) : ∃ v ∈ A, u ≤ v := by
    obtain ⟨v, hv, hvA⟩ := hd.inter_open_nonempty (univ.pi fun x => Ioi (u x)) (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi)
      (univ_pi_nonempty_iff.2 fun _ => nonempty_Ioi)
    exact ⟨v, hvA, fun x => (hv x (mem_univ x)).le⟩
  let T : (X → ℝ) → Set ℝ := fun u => F '' {v | v ∈ A ∧ v ≤ u}
  have hne (u : X → ℝ) : (T u).Nonempty := by
    obtain ⟨v, hv, hvu⟩ := below u
    exact ⟨F v, v, ⟨hv, hvu⟩, rfl⟩
  have hbd (u : X → ℝ) : BddAbove (T u) := by
    obtain ⟨w, hw, huw⟩ := above u
    refine ⟨F w, ?_⟩
    rintro _ ⟨v, ⟨hv, hvu⟩, rfl⟩
    exact hF hv hw (hvu.trans huw)
  refine ⟨fun u => sSup (T u), fun u v huv => csSup_le_csSup (hbd v) (hne u) (image_mono fun w hw => ⟨hw.1, hw.2.trans huv⟩), fun u hu => ?_⟩
  refine le_antisymm (csSup_le (hne u) ?_) (le_csSup (hbd u) ⟨u, ⟨hu, le_rfl⟩, rfl⟩)
  rintro _ ⟨v, ⟨hv, hvu⟩, rfl⟩
  exact hF hv hu hvu

/-- The classes in `L²(μ)` with an increasing representative. -/
@[expose] def increasingClass (μ : Measure (X → ℝ)) : Set (Lp ℝ 2 μ) := {f | ∃ g : (X → ℝ) → ℝ, Monotone g ∧ f =ᵐ[μ] g}

omit [Fintype X] in
theorem convex_increasingClass : Convex ℝ (increasingClass μ) := by
  rintro f ⟨g, hg, hfg⟩ f' ⟨g', hg', hfg'⟩ a b ha hb _
  refine ⟨fun u => a * g u + b * g' u, fun u v h => add_le_add (mul_le_mul_of_nonneg_left (hg h) ha) (mul_le_mul_of_nonneg_left (hg' h) hb), ?_⟩
  filter_upwards [Lp.coeFn_add (a • f) (b • f'), Lp.coeFn_smul a f, Lp.coeFn_smul b f', hfg, hfg'] with u h1 h2 h3 h4 h5
  rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, h5, smul_eq_mul, smul_eq_mul]

theorem isClosed_increasingClass (hμ : volume ≪ μ) : IsClosed (increasingClass μ) := by
  refine IsSeqClosed.isClosed fun s f hs hf => ?_
  choose g hg hsg using hs
  obtain ⟨n, -, hn⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  let A : Set (X → ℝ) := {u | Tendsto (fun i => g (n i) u) atTop (𝓝 (f u))}
  have hA : ∀ᵐ u ∂μ, u ∈ A := by
    filter_upwards [hn, ae_all_iff.2 hsg] with u h1 h2
    exact h1.congr fun i => h2 (n i)
  obtain ⟨G, hG, hGf⟩ := exists_monotone_eqOn hμ hA (F := f) fun u hu v hv huv => le_of_tendsto_of_tendsto' hu hv fun i => hg (n i) huv
  exact ⟨G, hG, hA.mono fun u hu => (hGf hu).symm⟩

/-- An average over `t > 0` with the density `κ e^{-κt}` of classes with an increasing representative is such a class. -/
theorem integral_mem_increasingClass (hμ : volume ≪ μ) {κ : ℝ} (hκ : 0 < κ) {p : ℝ → Lp ℝ 2 μ} (hc : ContinuousOn p (Ici 0)) {M : ℝ} (hM : ∀ t, 0 ≤ t → ‖p t‖ ≤ M)
    (hp : ∀ t, 0 ≤ t → p t ∈ increasingClass μ) : ∫ t in Ioi (0 : ℝ), (κ * Real.exp (-κ * t)) • p t ∈ increasingClass μ := by
  let d : ℝ → ℝ := fun t => κ * Real.exp (-κ * t)
  have hd (t : ℝ) : 0 ≤ d t := by positivity
  have hdm : Measurable d := by fun_prop
  have hdi : IntegrableOn d (Ioi 0) := (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hκ) 0).const_mul κ
  have hd1 : ∫ t in Ioi (0 : ℝ), d t = 1 := by
    simp only [d]
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.2 hκ)]
    simp [hκ.ne']
  let ν : Measure ℝ := (volume.restrict (Ioi 0)).withDensity fun t => ENNReal.ofReal (d t)
  have hν : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hdi (ae_of_all _ hd), hd1, ENNReal.ofReal_one]⟩
  have hac : ν ≪ volume.restrict (Ioi 0) := withDensity_absolutelyContinuous _ _
  have hpos : ∀ᵐ t ∂ν, 0 ≤ t := hac.ae_le ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => le_of_lt ht)
  have hpi : Integrable p ν :=
    .of_bound (((hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).mono_ac hac) M (hpos.mono hM)
  have h := convex_increasingClass.integral_mem (isClosed_increasingClass hμ) (hpos.mono hp) hpi
  rw [integral_withDensity_eq_integral_toReal_smul hdm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
  simpa only [ENNReal.toReal_ofReal (hd _)] using h

end Phi44Eps.Proofs.DiffusionOrder
