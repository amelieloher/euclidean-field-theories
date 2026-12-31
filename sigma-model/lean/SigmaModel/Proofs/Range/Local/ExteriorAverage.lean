module

public import SigmaModel.Proofs.Point.DifferenceGraph.WeakCompact
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import SigmaModel.Statements.Bg.Oper.Basic

/-!
# The closed exterior derivative of an average (P2:L6534–L6538)

If each member of a bounded family lies in the domain of a closed operator with a common bound of the
derivatives, so does the average, with the same bound. The derivatives need not be measurable in the
parameter: the set of points with a preimage in a fixed ball is convex and closed.
-/

public section

open MeasureTheory Filter
open scoped InnerProductSpace Topology

namespace SigmaModel.RangeLocal

variable {J E F : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

local notation "pair" => WithLp.toLp 2

/-- A closed graph is determined by its weak adjoint pairs. -/
theorem mem_of_adjoint {G : Submodule ℂ (WithLp 2 (E × F))}
    (hG : IsClosed (G : Set (WithLp 2 (E × F)))) (x : E) (y : F)
    (h : ∀ (a : F) (z : E), Bg.GraphAdjoint G a z → ⟪z, x⟫_ℂ = ⟪a, y⟫_ℂ) : pair (x, y) ∈ G := by
  have hm : pair (x, y) ∈ Gᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro p hp'
    rw [Submodule.mem_orthogonal'] at hp'
    have ha : Bg.GraphAdjoint G (-p.snd) p.fst := by
      intro w hw
      have he := hp' w hw
      rw [WithLp.prod_inner_apply] at he
      simpa [inner_neg_left, eq_neg_iff_add_eq_zero] using he
    simpa [WithLp.prod_inner_apply, inner_neg_left, eq_neg_iff_add_eq_zero] using h (-p.snd) p.fst ha
  change pair (x, y) ∈ (Gᗮᗮ : Set (WithLp 2 (E × F))) at hm
  rwa [G.orthogonal_orthogonal_eq_closure, G.topologicalClosure_coe, hG.closure_eq] at hm

/-- Families with a derivative in the ball of radius `κ`. -/
private def ballDomain (G : Submodule ℂ (WithLp 2 (E × F))) (κ : ℝ) : Set (PiLp 2 fun _ : J => E) :=
  {y | ∃ d : PiLp 2 fun _ : J => F, ‖d‖ ≤ κ ∧ ∀ j, pair (y j, d j) ∈ G}

omit [CompleteSpace E] [CompleteSpace F] in
private theorem ballDomain_convex (G : Submodule ℂ (WithLp 2 (E × F))) (κ : ℝ) :
    Convex ℝ (ballDomain (J := J) G κ) := by
  rintro y ⟨d, hd, hy⟩ y' ⟨d', hd', hy'⟩ s s' hs hs' h1
  refine ⟨s • d + s' • d', ?_, fun j => ?_⟩
  · calc ‖s • d + s' • d'‖ ≤ ‖s • d‖ + ‖s' • d'‖ := norm_add_le _ _
      _ = s * ‖d‖ + s' * ‖d'‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg hs']
      _ ≤ s * κ + s' * κ := add_le_add (mul_le_mul_of_nonneg_left hd hs) (mul_le_mul_of_nonneg_left hd' hs')
      _ = κ := by rw [← add_mul, h1, one_mul]
  · have h := G.add_mem ((G.restrictScalars ℝ).smul_mem s (hy j)) ((G.restrictScalars ℝ).smul_mem s' (hy' j))
    exact h

private theorem ballDomain_closed {G : Submodule ℂ (WithLp 2 (E × F))}
    (hG : IsClosed (G : Set (WithLp 2 (E × F)))) (κ : ℝ) : IsClosed (ballDomain (J := J) G κ) := by
  let _ : InnerProductSpace ℝ (PiLp 2 fun _ : J => F) := InnerProductSpace.rclikeToReal ℂ _
  refine IsSeqClosed.isClosed fun u y hu hy => ?_
  choose d hd hud using hu
  obtain ⟨v, hv, hL⟩ := weak_cluster_of_eventually_norm_le (l := atTop) d κ
    fun ε hε => .of_forall fun k => (hd k).trans (by linarith)
  refine ⟨v, hv, fun j => ?_⟩
  refine mem_of_adjoint hG (y j) (v j) fun a z ha => ?_
  let L : (PiLp 2 fun _ : J => F) →L[ℂ] ℂ := (innerSL ℂ a).comp (PiLp.proj 2 (fun _ : J => F) j)
  have hk (k : ℕ) : L (d k) = ⟪z, u k j⟫_ℂ := (ha _ (hud k j)).symm
  have hlim : Tendsto (fun k => L (d k)) atTop (𝓝 ⟪z, y j⟫_ℂ) := by
    simp_rw [hk]
    have hj : Tendsto (fun k => u k j) atTop (𝓝 (y j)) :=
      ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : J => E) j).continuous.tendsto y).comp hy
    exact ((innerSL ℂ z).continuous.tendsto _).comp hj
  have hre := hL (Complex.reCLM.comp (L.restrictScalars ℝ)) _ ((Complex.continuous_re.tendsto _).comp hlim)
  have him := hL (Complex.imCLM.comp (L.restrictScalars ℝ)) _ ((Complex.continuous_im.tendsto _).comp hlim)
  exact (Complex.ext hre him : L v = ⟪z, y j⟫_ℂ).symm

/-- The closed derivative of an average. -/
theorem exists_average_derivative {S : Type*} [MeasurableSpace S] {ρ : Measure S} [IsFiniteMeasure ρ]
    {G : Submodule ℂ (WithLp 2 (E × F))} (hG : IsClosed (G : Set (WithLp 2 (E × F)))) {κ : ℝ}
    (hκ : 0 ≤ κ) {f : S → J → E} (hf : ∀ j, Integrable (fun s => f s j) ρ)
    (h : ∀ᵐ s ∂ρ, ∃ d : J → F, (∀ j, pair (f s j, d j) ∈ G) ∧ ∑ j, ‖d j‖ ^ 2 ≤ κ ^ 2) :
    ∃ d : J → F, (∀ j, pair (∫ s, f s j ∂ρ, d j) ∈ G) ∧
      ∑ j, ‖d j‖ ^ 2 ≤ (ρ.real Set.univ * κ) ^ 2 := by
  by_cases h0 : ρ = 0
  · subst h0
    refine ⟨0, fun j => ?_, by simp⟩
    rw [integral_zero_measure]
    exact G.zero_mem
  have : NeZero ρ := ⟨h0⟩
  let L := (PiLp.continuousLinearEquiv 2 ℂ fun _ : J => E).symm.toContinuousLinearMap
  have hfi : Integrable (fun s => L (f s)) ρ := L.integrable_comp (integrable_pi_iff.2 hf)
  have hmem : ∀ᵐ s ∂ρ, L (f s) ∈ ballDomain (J := J) G κ := by
    filter_upwards [h] with s hs
    obtain ⟨d, hd, hb⟩ := hs
    refine ⟨pair d, ?_, hd⟩
    refine le_of_sq_le_sq ?_ hκ
    rw [PiLp.norm_sq_eq_of_L2]
    exact hb
  obtain ⟨d, hd, hy⟩ := (ballDomain_convex G κ).average_mem (ballDomain_closed hG κ) hmem hfi
  let m := ρ.real Set.univ
  refine ⟨fun j => m • d j, fun j => ?_, ?_⟩
  · have h1 := (G.restrictScalars ℝ).smul_mem m (hy j)
    have h2 : m • (⨍ s, L (f s) ∂ρ) = ∫ s, L (f s) ∂ρ := measure_smul_average ρ _
    have h3 : (m • (⨍ s, L (f s) ∂ρ)) j = ∫ s, f s j ∂ρ := by
      rw [h2]
      exact ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : J => E) j).integral_comp_comm hfi).symm
    rw [← h3]
    exact h1
  · have h1 : ∑ j, ‖m • d j‖ ^ 2 = m ^ 2 * ‖d‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [h1, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2) (sq_nonneg _)

end SigmaModel.RangeLocal
