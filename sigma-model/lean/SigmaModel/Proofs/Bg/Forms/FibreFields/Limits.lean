module

public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Joint measurable representatives from summable fibrewise L² errors (L4753, L4814). -/

public section

open MeasureTheory Filter Set

namespace SigmaModel.Bg.FibreFields

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable [NormedAddCommGroup E] [CompleteSpace E] [SecondCountableTopology E]
variable [MeasurableSpace E] [BorelSpace E]

/-- A common measurable limit agreeing with every pointwise limit where one exists. -/
theorem exists_measurable_pointwise_limit (f : ℕ → X → E) (hf : ∀ k, Measurable (f k)) :
    ∃ g : X → E, Measurable g ∧
      ∀ x e, Tendsto (fun k => f k x) atTop (nhds e) → g x = e := by
  classical
  let S := {x | ∃ e, Tendsto (fun k => f k x) atTop (nhds e)}
  have hS : MeasurableSet S := measurableSet_exists_tendsto hf
  let g : X → E := fun x => if h : x ∈ S then h.choose else 0
  have hg : ∀ x ∈ S, Tendsto (fun k => f k x) atTop (nhds (g x)) := by
    intro x hx
    simpa [g, hx] using hx.choose_spec
  refine ⟨g, ?_, fun x e he => tendsto_nhds_unique (hg x ⟨e, he⟩) he⟩
  apply measurable_of_tendsto_metrizable (f := fun k => S.indicator (f k))
    (fun k => (hf k).indicator hS)
  rw [tendsto_pi_nhds]
  intro x
  by_cases hx : x ∈ S
  · simpa [indicator_of_mem hx] using hg x hx
  · simp [g, hx]

variable {μ : Measure Y}

omit [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
/-- Summable L² approximation errors give almost everywhere convergence of the whole sequence. -/
theorem ae_tendsto_of_summable_L2_error (f : ℕ → Lp E 2 μ) (v : Lp E 2 μ)
    (h : Summable fun k => ‖f k - v‖) :
    ∀ᵐ y ∂μ, Tendsto (fun k => f k y) atTop (nhds (v y)) := by
  have he (k : ℕ) : eLpNorm (fun y => f k y - v y) 2 μ = ‖f k - v‖ₑ :=
    (eLpNorm_congr_ae (Lp.coeFn_sub (f k) v).symm).trans (Lp.enorm_def _).symm
  have hs : (∑' k, eLpNorm (fun y => f k y - v y) 2 μ) ≠ ⊤ := by
    simp_rw [he]
    exact tsum_enorm_ne_top_iff_summable_norm.2 h
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (by norm_num) hs] with y hy
  exact tendsto_iff_norm_sub_tendsto_zero.2 hy.tendsto_atTop_zero

/-- Fibrewise L² limits of jointly measurable representatives have a common measurable
representative, even for an arbitrary family of measures. -/
theorem exists_measurable_fibre_limit (ν : X → Measure Y) (f : ℕ → X × Y → E)
    (hf : ∀ k, Measurable (f k)) (v : ∀ x, Lp E 2 (ν x))
    (a : ∀ x, ℕ → Lp E 2 (ν x))
    (ha : ∀ x k, a x k =ᵐ[ν x] fun y => f k (x, y))
    (hs : ∀ x, Summable fun k => ‖a x k - v x‖) :
    ∃ g : X × Y → E, Measurable g ∧ ∀ x, v x =ᵐ[ν x] fun y => g (x, y) := by
  obtain ⟨g, hg, hlim⟩ := exists_measurable_pointwise_limit f hf
  refine ⟨g, hg, fun x => ?_⟩
  filter_upwards [ae_all_iff.2 (ha x), ae_tendsto_of_summable_L2_error (a x) (v x) (hs x)]
    with y hy ht
  exact (hlim (x, y) (v x y) (by simpa only [hy] using ht)).symm

end SigmaModel.Bg.FibreFields
