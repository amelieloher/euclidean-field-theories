module

public import Phi44Eps.Proofs.Foundations.PositiveHS.Model
import Phi44Eps.Proofs.Foundations.PositiveHS.Drift
import Phi44Eps.Proofs.Foundations.PositiveHS.MatrixBound
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# The matrices `𝒥(k) = ∫₀^∞ E[𝒦(t) | k(0) = k] dt`

Paper `paper/phi44eps.tex`, lines 8143–8147. For matrices `M(y,t)` with `0 ≤ M(y,t) ≤ e^{-t(1-Pbar)}`, continuous in `(y,t)`, the integral over the time is continuous in `y`, and it lies between `0` and
`(1-Pbar)⁻¹` for every entry. The means `E[𝒦(t)]` are such matrices.
-/

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal Matrix

namespace Phi44Eps.Proofs.PositiveHS

variable {X : Type} [Fintype X] [DecidableEq X] {Y : Type*} {Pbar : Matrix X X ℝ} {M : Y → ℝ≥0 → Matrix X X ℝ}

/-- `∫₀^∞ M(y,t) dt`, for every entry. -/
@[expose] public noncomputable def timeIntegral (M : Y → ℝ≥0 → Matrix X X ℝ) (y : Y) : Matrix X X ℝ := fun a b => ∫ t in Ioi (0 : ℝ), M y t.toNNReal a b

/-- `0 ≤ M(y,t) ≤ e^{-t(1-Pbar)}`, and the row sums of `Pbar ≥ 0` are less than one. -/
public structure IsDecaying (Pbar : Matrix X X ℝ) (M : Y → ℝ≥0 → Matrix X X ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ Pbar x y
  row_sum : ∃ q < (1 : ℝ), ∀ x, ∑ y, Pbar x y ≤ q
  bounds : ∀ y t a b, 0 ≤ M y t a b ∧ M y t a b ≤ NormedSpace.exp ((t : ℝ) • (Pbar - 1)) a b

namespace IsDecaying

public theorem exists_rate (h : IsDecaying Pbar M) : ∃ c : ℝ, 0 < c ∧ ∀ y t a b, |M y t a b| ≤ Real.exp (-c * t) := by
  obtain ⟨-, c, hc, h1, -⟩ := exists_decay h.nonneg h.row_sum
  refine ⟨c, hc, fun y t a b => ?_⟩
  rw [abs_of_nonneg (h.bounds y t a b).1]
  exact (h.bounds y t a b).2.trans ((le_abs_self _).trans (h1 t t.2 a b))

public theorem abs_le_one (h : IsDecaying Pbar M) (y : Y) (t : ℝ≥0) (a b : X) : |M y t a b| ≤ 1 := by
  obtain ⟨c, hc, h1⟩ := h.exists_rate
  exact (h1 y t a b).trans (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hc.le) t.2))

omit [Fintype X] [DecidableEq X] in
private theorem ae_le {c : ℝ} (hc : ∀ y t a b, |M y t a b| ≤ Real.exp (-c * t)) (y : Y) (a b : X) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖M y t.toNNReal a b‖ ≤ Real.exp (-c * t) := by
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
  have h1 := hc y t.toNNReal a b
  rwa [Real.coe_toNNReal t (le_of_lt ht)] at h1

variable [TopologicalSpace Y]

omit [Fintype X] [DecidableEq X] in
private theorem measurable_time (hM : Continuous (uncurry M)) (y : Y) (a b : X) : AEStronglyMeasurable (fun t : ℝ => M y t.toNNReal a b) (volume.restrict (Ioi 0)) := by
  have h1 : Continuous fun t : ℝ => M y t.toNNReal := hM.comp (continuous_const.prodMk continuous_real_toNNReal)
  exact (h1.matrix_elem a b).aestronglyMeasurable

public theorem integrable (h : IsDecaying Pbar M) (hM : Continuous (uncurry M)) (y : Y) (a b : X) : IntegrableOn (fun t : ℝ => M y t.toNNReal a b) (Ioi 0) := by
  obtain ⟨c, hc, h1⟩ := h.exists_rate
  exact (exp_neg_integrableOn_Ioi 0 hc).mono' (measurable_time hM y a b) (ae_le h1 y a b)

/-- `0 ≤ ∫₀^∞ M(y,t) dt ≤ (1 - Pbar)⁻¹`. -/
public theorem timeIntegral_bounds (h : IsDecaying Pbar M) (hM : Continuous (uncurry M)) (y : Y) (a b : X) :
    0 ≤ timeIntegral M y a b ∧ timeIntegral M y a b ≤ (1 - Pbar)⁻¹ a b := by
  obtain ⟨-, c, -, -, h2⟩ := exists_decay h.nonneg h.row_sum
  refine ⟨integral_nonneg fun t => (h.bounds y _ a b).1, ?_⟩
  rw [← (h2 a b).2]
  refine setIntegral_mono_on (h.integrable hM y a b) (h2 a b).1 measurableSet_Ioi fun t ht => ?_
  have h3 := (h.bounds y t.toNNReal a b).2
  rwa [Real.coe_toNNReal t (le_of_lt ht)] at h3

public theorem continuous_timeIntegral [FirstCountableTopology Y] (h : IsDecaying Pbar M) (hM : Continuous (uncurry M)) : Continuous (timeIntegral M) := by
  obtain ⟨c, hc, h1⟩ := h.exists_rate
  refine continuous_pi fun a => continuous_pi fun b => ?_
  refine continuous_of_dominated (fun y => measurable_time hM y a b) (fun y => ae_le h1 y a b) (exp_neg_integrableOn_Ioi 0 hc) (ae_of_all _ fun t => ?_)
  have h2 : Continuous fun y => M y t.toNNReal := hM.comp (continuous_id.prodMk continuous_const)
  exact h2.matrix_elem a b

omit [TopologicalSpace Y] [DecidableEq X] in
/-- The integral of `M(y,t) v`. -/
public theorem _root_.Phi44Eps.Proofs.PositiveHS.timeIntegral_mulVec {y : Y} (hi : ∀ a b, IntegrableOn (fun t : ℝ => M y t.toNNReal a b) (Ioi 0)) (v : X → ℝ) (a : X) :
    IntegrableOn (fun t : ℝ => (M y t.toNNReal *ᵥ v) a) (Ioi 0) ∧ (timeIntegral M y *ᵥ v) a = ∫ t in Ioi (0 : ℝ), (M y t.toNNReal *ᵥ v) a := by
  refine ⟨integrable_finsetSum _ fun b _ => (hi a b).mul_const _, ?_⟩
  simp only [Matrix.mulVec_apply_eq_sum]
  rw [integral_finsetSum _ fun b _ => (hi a b).mul_const _]
  exact Finset.sum_congr rfl fun b _ => (integral_mul_const _ _).symm

end IsDecaying

/-- The means of matrices with these bounds have them too, and they are continuous. -/
public theorem isDecaying_mean {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [TopologicalSpace Y] [FirstCountableTopology Y] {K : Ω → Y → ℝ≥0 → Matrix X X ℝ}
    (hK : ∀ ω, IsDecaying Pbar (K ω)) (hc : ∀ ω, Continuous (uncurry (K ω))) (hm : ∀ y t a b, Integrable (fun ω => K ω y t a b) P) (h0 : ∀ x y, 0 ≤ Pbar x y)
    (hr : ∃ q < (1 : ℝ), ∀ x, ∑ y, Pbar x y ≤ q) :
    IsDecaying Pbar (fun y t a b => ∫ ω, K ω y t a b ∂P) ∧ Continuous (uncurry fun y t a b => ∫ ω, K ω y t a b ∂P : Y × ℝ≥0 → Matrix X X ℝ) := by
  refine ⟨⟨h0, hr, fun y t a b => ⟨integral_nonneg fun ω => ((hK ω).bounds y t a b).1, ?_⟩⟩, ?_⟩
  · have h1 := integral_mono (hm y t a b) (integrable_const (NormedSpace.exp ((t : ℝ) • (Pbar - 1)) a b)) fun ω => ((hK ω).bounds y t a b).2
    simpa using h1
  · refine continuous_pi fun a => continuous_pi fun b => ?_
    exact continuous_of_dominated (F := fun (p : Y × ℝ≥0) ω => K ω p.1 p.2 a b) (bound := fun _ => 1) (fun p => (hm p.1 p.2 a b).aestronglyMeasurable)
      (fun p => ae_of_all _ fun ω => (hK ω).abs_le_one p.1 p.2 a b) (integrable_const _) (ae_of_all _ fun ω => (hc ω).matrix_elem a b)

namespace IsModel

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B D : Matrix X X ℝ} {G : (X → ℝ) → Matrix X X ℝ} {V : (X → ℝ) → ℝ}
  {W : X → ℝ≥0 → Ω → ℝ} {Φ : Ω → (X → ℝ) → ℝ≥0 → X → ℝ} {K : Ω → (X → ℝ) → ℝ≥0 → Matrix X X ℝ}

/-- `𝒥(k) = ∫₀^∞ E[𝒦(t) | k(0) = k] dt`. -/
@[expose] public noncomputable def _root_.Phi44Eps.Proofs.PositiveHS.potential (P : Measure Ω) (K : Ω → (X → ℝ) → ℝ≥0 → Matrix X X ℝ) : (X → ℝ) → Matrix X X ℝ :=
  timeIntegral fun k t => meanTangent P K t k

omit [IsProbabilityMeasure P] in
public theorem isDecaying (h : IsModel B D Pbar G V W P Φ K) (ω : Ω) : IsDecaying Pbar (K ω) :=
  ⟨Perturbation.Pbar_nonneg h.energy, h.energy.row_sum, h.bounds ω⟩

public theorem mean (h : IsModel B D Pbar G V W P Φ K) :
    IsDecaying Pbar (fun k t => meanTangent P K t k) ∧ Continuous (uncurry fun (k : X → ℝ) (t : ℝ≥0) => meanTangent P K t k) :=
  isDecaying_mean h.isDecaying h.continuous_tangent (fun k t a b => h.integrable_tangent t k a b) (Perturbation.Pbar_nonneg h.energy) h.energy.row_sum

end IsModel

end Phi44Eps.Proofs.PositiveHS
