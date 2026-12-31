module

public import Phi44.Defs.P1.GaussianCoupling
public import Phi44.Proofs.P1.Couple.SpectralSpace
import Mathlib.MeasureTheory.Function.L2Space

/-! Gaussianity on the closed real linear span of the covariance-matched
field in the Fourier-multiplier construction at paper line 3356. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs

/-- Gaussian laws with the variance given by the squared Hilbert norm
extend from a real subspace of random variables to its closure. -/
public theorem coupling_gaussian_of_mem_closed_span {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Submodule ℝ (Lp ℝ 2 μ))
    (hS : ∀ u ∈ S, μ.map u = gaussianReal 0 (Real.toNNReal (‖u‖ ^ 2)))
    {u : Lp ℝ 2 μ} (hu : u ∈ S.topologicalClosure) :
    μ.map u = gaussianReal 0 (Real.toNNReal (‖u‖ ^ 2)) := by
  obtain ⟨f, hf, hlim⟩ := mem_closure_iff_seq_limit.mp
    (show u ∈ closure (S : Set (Lp ℝ 2 μ)) from hu)
  exact coupling_gaussian_of_L2_limit μ hlim
    (continuous_real_toNNReal.continuousAt.tendsto.comp (hlim.norm.pow 2))
    (fun n => hS (f n) (hf n))

/-- The law of a measurable family of coordinates in that closed subspace
is Gaussian, with its finite pairing variances given by the Hilbert norms. -/
public theorem coupling_gaussian_field_of_closed_span {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Submodule ℝ (Lp ℝ 2 μ))
    (hS : ∀ u ∈ S, μ.map u = gaussianReal 0 (Real.toNNReal (‖u‖ ^ 2)))
    (Y : Ω → Field) (hY : Measurable Y) (a : Site → Lp ℝ 2 μ)
    (ha : ∀ x, a x ∈ S.topologicalClosure)
    (hrep : ∀ x, (fun ω => Y ω x) =ᵐ[μ] a x)
    (K : Site → Site → ℝ) (hK : ∀ x y, K x y = K y x)
    (hvar : ∀ v : Site →₀ ℝ, ‖v.sum (fun x c => c • a x)‖ ^ 2 = gaussianQuadratic K v) :
    IsCenteredGaussianField (μ.map Y) K := by
  refine ⟨inferInstance, hK, fun v => ?_⟩
  let u := v.sum (fun x c => c • a x)
  have hu : u ∈ S.topologicalClosure :=
    Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (ha x)
  have hm : Measurable (finsuppPairing v) := by
    unfold finsuppPairing Finsupp.sum
    exact Finset.measurable_sum _ fun x _ => measurable_const.mul (measurable_pi_apply x)
  refine ⟨(hvar v) ▸ sq_nonneg _, ?_⟩
  rw [Measure.map_map hm hY]
  have hEq : (finsuppPairing v ∘ Y) =ᵐ[μ] u := by
    change (fun ω => ∑ x ∈ v.support, v x * Y ω x) =ᵐ[μ] (⇑(∑ x ∈ v.support, v x • a x))
    have hrepAll : ∀ᵐ ω ∂μ, ∀ x, Y ω x = a x ω := ae_all_iff.mpr hrep
    have hsmul : ∀ᵐ ω ∂μ, ∀ x, (v x • a x : Lp ℝ 2 μ) ω = v x * a x ω :=
      ae_all_iff.mpr fun x => Lp.coeFn_smul (v x) (a x)
    filter_upwards [hrepAll, hsmul, Lp.coeFn_finsetSum v.support (fun x => v x • a x)]
      with ω hrepω hsmulω hsum
    rw [hsum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun x _ => by rw [hsmulω, hrepω]
  rw [Measure.map_congr hEq, coupling_gaussian_of_mem_closed_span μ S hS hu]
  congr 2
  exact hvar v

/-- A family of Hilbert-space random variables has a jointly measurable
realization in the product space of fields. -/
public theorem coupling_measurable_field_of_Lp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a : Site → Lp ℝ 2 μ) :
    ∃ Y : Ω → Field, Measurable Y ∧ ∀ x, (fun ω => Y ω x) =ᵐ[μ] a x := by
  let h (x : Site) := (Lp.aestronglyMeasurable (a x)).aemeasurable
  refine ⟨fun ω x => (h x).mk (a x) ω, Measurable.of_eval fun x => (h x).measurable_mk,
    fun x => (h x).ae_eq_mk.symm⟩

/-- Almost-sure shift equivariance of the realization suffices for
stationarity after the new Gaussian coordinate is inserted into the triple. -/
public theorem coupling_insert_shiftInvariant
    (P : Measure (Field × Field × Field)) (hP : IsShiftInvariant P)
    (Y : Field × Field × Field → Field) (hY : Measurable Y)
    (hshift : ∀ y : Site, (Y ∘ shiftTriple y) =ᵐ[P] shiftField y ∘ Y) :
    IsShiftInvariant (P.map fun t => (t.1, Y t, t.2.2)) := by
  let F : Field × Field × Field → Field × Field × Field := fun t => (t.1, Y t, t.2.2)
  have hF : Measurable F := measurable_fst.prodMk
    (hY.prodMk (measurable_snd.comp measurable_snd))
  intro y
  have hs : Measurable (shiftField y) :=
    Measurable.of_eval fun x => measurable_pi_apply (x + y)
  have ht : Measurable (shiftTriple y) :=
    (hs.comp measurable_fst).prodMk ((hs.comp (measurable_fst.comp measurable_snd)).prodMk
      (hs.comp (measurable_snd.comp measurable_snd)))
  change (P.map F).map (shiftTriple y) = P.map F
  rw [Measure.map_map ht hF]
  have he : (shiftTriple y ∘ F) =ᵐ[P] F ∘ shiftTriple y := by
    filter_upwards [hshift y] with t h
    change (shiftField y t.1, shiftField y (Y t), shiftField y t.2.2) =
      (shiftField y t.1, Y (shiftTriple y t), shiftField y t.2.2)
    rw [show Y (shiftTriple y t) = shiftField y (Y t) from h]
  rw [Measure.map_congr he, ← Measure.map_map hF ht, hP y]

end Phi44.Proofs
