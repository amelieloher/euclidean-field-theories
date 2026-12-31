module

public import YMFlow.M1.Statements.Volume
public import YMFlow.M1.Proofs.Witness.PiMap
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.Prod
public import YMFlow.Lib.Haar.Haar01
import YMFlow.Lib.Misc.Misc04

/-!
# Witness: the gauge average of a continuous function (note:2067)

`G = SU(N)^{P}` with `P` the set of endpoints of the links of `Y₀`, with its product Haar measure, acts
on `SU(N)^{Y₀}` by `gA`. For `φ` continuous, `avg φ u = ∫ φ(g u) dg` is continuous and gauge invariant,
and `‖avg φ - H‖₁ ≤ ‖φ - H‖₁` for a gauge invariant `H`. `exists_gauge_approx` gives the continuous
gauge invariant function with values in `[0, 2]` which approximates `H` in `L¹`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Witness

open MeasureTheory YMFlow YMFlow.InfVol

variable {N : ℕ}

/-- The endpoints of the links of `Y₀`. -/
def pts (Y₀ : Finset (Link ℤ)) : Finset (Pt ℤ) := Y₀.image (fun e => e.1) ∪ Y₀.image Link.tgt

theorem fst_mem_pts {Y₀ : Finset (Link ℤ)} (e : ↥Y₀) : e.1.1 ∈ pts Y₀ :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ e.2)

theorem tgt_mem_pts {Y₀ : Finset (Link ℤ)} (e : ↥Y₀) : e.1.tgt ∈ pts Y₀ :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ e.2)

/-- The gauge transformations at the endpoints of `Y₀`, acting on `SU(N)^{Y₀}`. -/
def gA (Y₀ : Finset (Link ℤ)) (g : ↥(pts Y₀) → SU N) (u : ↥Y₀ → SU N) : ↥Y₀ → SU N :=
  fun e => g ⟨e.1.1, fst_mem_pts e⟩ * u e * (g ⟨e.1.tgt, tgt_mem_pts e⟩)⁻¹

/-- The product Haar measure on the group of gauge transformations at the endpoints of `Y₀`. -/
def haarG (N : ℕ) (Y₀ : Finset (Link ℤ)) : Measure (↥(pts Y₀) → SU N) :=
  Measure.pi fun _ => haarSU N

instance haarG_isProb (N : ℕ) (Y₀ : Finset (Link ℤ)) : IsProbabilityMeasure (haarG N Y₀) := by
  haveI := isProbabilityMeasure_haarSU N
  unfold haarG
  infer_instance

/-- The gauge average of `φ`. -/
def avg (Y₀ : Finset (Link ℤ)) (φ : (↥Y₀ → SU N) → ℝ) (u : ↥Y₀ → SU N) : ℝ :=
  ∫ g, φ (gA Y₀ g u) ∂haarG N Y₀

theorem continuous_gA (Y₀ : Finset (Link ℤ)) :
    Continuous fun x : (↥(pts Y₀) → SU N) × (↥Y₀ → SU N) => gA Y₀ x.1 x.2 := by
  refine continuous_pi fun e => ?_
  unfold gA
  have h1 : Continuous fun x : (↥(pts Y₀) → SU N) × (↥Y₀ → SU N) => x.1 ⟨e.1.1, fst_mem_pts e⟩ :=
    (continuous_apply _).comp continuous_fst
  have h2 : Continuous fun x : (↥(pts Y₀) → SU N) × (↥Y₀ → SU N) => x.2 e :=
    (continuous_apply _).comp continuous_snd
  have h3 : Continuous fun x : (↥(pts Y₀) → SU N) × (↥Y₀ → SU N) => x.1 ⟨e.1.tgt, tgt_mem_pts e⟩ :=
    (continuous_apply _).comp continuous_fst
  exact (h1.mul h2).mul h3.inv

theorem gA_gA (Y₀ : Finset (Link ℤ)) (g h : ↥(pts Y₀) → SU N) (u : ↥Y₀ → SU N) :
    gA Y₀ g (gA Y₀ h u) = gA Y₀ (g * h) u := by
  funext e
  simp [gA, mul_assoc]

theorem measurable_gA (Y₀ : Finset (Link ℤ)) (g : ↥(pts Y₀) → SU N) : Measurable (gA Y₀ g) :=
  (continuous_gA Y₀).comp (continuous_const.prodMk continuous_id) |>.measurable

theorem map_gA (hL : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hR : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) (Y₀ : Finset (Link ℤ))
    (g : ↥(pts Y₀) → SU N) : (haarY N Y₀).map (gA Y₀ g) = haarY N Y₀ := by
  haveI := isProbabilityMeasure_haarSU N
  exact Lib.Misc.pi_map_coord (haarSU N)
    (f := fun e v => g ⟨e.1.1, fst_mem_pts e⟩ * v * (g ⟨e.1.tgt, tgt_mem_pts e⟩)⁻¹)
    (fun e => (measurable_const.mul measurable_id).mul_const _)
    (fun e => haar_map_conj hL hR _ _)

theorem map_mul_right (hR : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) (Y₀ : Finset (Link ℤ))
    (h : ↥(pts Y₀) → SU N) : (haarG N Y₀).map (fun g => g * h) = haarG N Y₀ := by
  haveI := isProbabilityMeasure_haarSU N
  exact Lib.Misc.pi_map_coord (haarSU N) (f := fun x v => v * h x) (fun x => measurable_id.mul_const _)
    (fun x => hR _)

theorem gA_inv {Y₀ : Finset (Link ℤ)} {H : (↥Y₀ → SU N) → ℝ} (hg : GaugeInvY Y₀ H)
    (h : ↥(pts Y₀) → SU N) (u : ↥Y₀ → SU N) : H (gA Y₀ h u) = H u := by
  classical
  have : gaugeY Y₀ (fun x => if hx : x ∈ pts Y₀ then h ⟨x, hx⟩ else 1) u = gA Y₀ h u := by
    funext e
    simp [gaugeY, gA, fst_mem_pts e, tgt_mem_pts e]
  rw [← this]
  exact hg _ u

theorem gaugeY_eq_gA (Y₀ : Finset (Link ℤ)) (g : Gauge ℤ N) (u : ↥Y₀ → SU N) :
    gaugeY Y₀ g u = gA Y₀ (fun x => g x.1) u := rfl

theorem continuous_avg {Y₀ : Finset (Link ℤ)} {φ : (↥Y₀ → SU N) → ℝ} (hφ : Continuous φ) :
    Continuous (avg Y₀ φ) := by
  have h := continuous_parametric_integral_of_continuous (μ := haarG N Y₀)
    (f := fun (u : ↥Y₀ → SU N) (g : ↥(pts Y₀) → SU N) => φ (gA Y₀ g u))
    (hφ.comp ((continuous_gA Y₀).comp continuous_swap)) (s := Set.univ) isCompact_univ
  simp only [Measure.restrict_univ] at h
  exact h

theorem avg_gA (hR : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) {Y₀ : Finset (Link ℤ)}
    {φ : (↥Y₀ → SU N) → ℝ} (hφ : Continuous φ) (h : ↥(pts Y₀) → SU N) (u : ↥Y₀ → SU N) :
    avg Y₀ φ (gA Y₀ h u) = avg Y₀ φ u := by
  unfold avg
  simp_rw [gA_gA]
  have hc : Continuous fun g : ↥(pts Y₀) → SU N => φ (gA Y₀ g u) :=
    hφ.comp ((continuous_gA Y₀).comp (continuous_id.prodMk continuous_const))
  have hm : Measurable fun g : ↥(pts Y₀) → SU N => g * h := measurable_id.mul_const _
  have e := integral_map (μ := haarG N Y₀) (f := fun g => φ (gA Y₀ g u)) hm.aemeasurable
    hc.aestronglyMeasurable
  rw [map_mul_right hR Y₀ h] at e
  exact e.symm

end YMFlow.M1.Witness
