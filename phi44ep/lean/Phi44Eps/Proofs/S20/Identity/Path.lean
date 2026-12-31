module

public import Phi44Eps.Defs.S9.Chain
public import Phi44Eps.Proofs.S20.Chain.Path
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.S20.Chain.Functional
import Phi44Eps.Proofs.S9.Chain.Coarse
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The observations as a random continuous path

Paper `paper/phi44eps.tex`, lines 2956 and 8660. For `[r,u₁]` in the lengths of a base the observations `h_u = h + D_u φ + ζ_u`, `u ∈ [r,u₁]`, are a random element `Q` of `C([0,1])`, `Q(t) = h_{r + t(u₁-r)}`, and all moments of the supremum
are finite (`exists_obsPath`): the noise is such an element (`LowerChainPath.exists_path`), and the field has all moments.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Matrix Topology

namespace Phi44Eps.Proofs.LowerIdentity

open LowerChainPath

variable {N : ℕ} [NeZero N] {r u₁ : ℝ}

/-- `k ↦ (t ↦ A_{r + t(u₁-r)} k)` as a linear map to `C([0,1])`. -/
@[expose] noncomputable def matPath (A : ℝ → Matrix (TorusSite N) (TorusSite N) ℝ) (hr : r ≤ u₁) (hA : ∀ x y, ContinuousOn (fun u => A u x y) (Icc r u₁)) :
    (TorusSite N → ℝ) →L[ℝ] C(unitInterval, TorusSite N → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun k => ⟨fun t => A (seg r u₁ t) *ᵥ k, continuous_pi fun x => continuous_finsetSum _ fun y _ =>
        ((hA x y).comp_continuous (continuous_seg r u₁) fun t => seg_mem hr t).mul continuous_const⟩
      map_add' := fun k k' => ContinuousMap.ext fun _ => Matrix.mulVec_add _ k k'
      map_smul' := fun a k => ContinuousMap.ext fun _ => Matrix.mulVec_smul _ a k }

theorem matPath_apply (A : ℝ → Matrix (TorusSite N) (TorusSite N) ℝ) (hr : r ≤ u₁) (hA : ∀ x y, ContinuousOn (fun u => A u x y) (Icc r u₁)) (k : TorusField N)
    (t : unitInterval) : matPath A hr hA k t = A (seg r u₁ t) *ᵥ k := rfl

/-- Powers of the norm are of exponential growth. -/
private theorem expBounded_norm_pow (p : ℕ) : ExpBounded fun φ : TorusField N => ‖φ‖ ^ p := by
  have hp : (1 : ℝ) ≤ p.factorial := by exact_mod_cast p.factorial_pos
  refine ⟨p.factorial, fun φ => ?_⟩
  have hS : 0 ≤ ∑ x, |φ x| := Finset.sum_nonneg fun x _ => abs_nonneg _
  have hn : ‖φ‖ ≤ ∑ x, |φ x| := (pi_norm_le_iff_of_nonneg hS).mpr fun x =>
    Finset.single_le_sum (f := fun x => |φ x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
  rw [abs_of_nonneg (by positivity)]
  calc ‖φ‖ ^ p ≤ (∑ x, |φ x|) ^ p := by gcongr
    _ ≤ p.factorial * Real.exp (∑ x, |φ x|) := by
      rw [← div_le_iff₀' (by positivity)]
      exact Real.pow_div_factorial_le_exp _ hS p
    _ ≤ p.factorial * Real.exp (p.factorial * ∑ x, |φ x|) := by
      gcongr
      exact le_mul_of_one_le_left hS hp

variable {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} {R : ℝ≥0∞} {h : TorusField N} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → TorusField N} {H : ℝ → Ω → TorusField N}

/-- **The observations as a random continuous path**, with all moments of the supremum. -/
theorem exists_obsPath (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : 0 < g) (hch : IsTorusChain N ε g lam R h φ H P) (hr : r ≤ u₁) (hS : Icc r u₁ ⊆ chainLengths R) :
    ∃ Q : Ω → C(unitInterval, TorusSite N → ℝ), Measurable Q ∧ (∀ᵐ ω ∂P, ∀ t : unitInterval, Q ω t = H (seg r u₁ t) ω) ∧ ∀ n : ℕ, Integrable (fun ω => ‖Q ω‖ ^ n) P := by
  have hP := hch.isProbabilityMeasure
  obtain ⟨V, hV, hVe, hVm, -⟩ := exists_path hch.noise (fun s hs => Chain.measurable_chainNoise hch hs) hr hS
  have hA (x y : TorusSite N) : ContinuousOn (fun u => torusWindowMatrix N ε u R x y) (Icc r u₁) := (Chain.continuousOn_window hε hε1 x y).mono fun u hu => (hS hu).1
  let L := matPath (fun u => torusWindowMatrix N ε u R) hr hA
  have hφ (n : ℕ) : Integrable (fun ω => ‖φ ω‖ ^ n) P := by
    have h3 := integrable_ferroLaw hg (-lam) (torusMatrix N ε lam (torusCutKernelTop N ε R)) h (continuous_norm.pow n) (expBounded_norm_pow n)
    have hlaw : P.map φ = ferroLaw g (-lam) (torusMatrix N ε lam (torusCutKernelTop N ε R)) h := hch.field_law
    rw [← hlaw] at h3
    exact (integrable_map_measure (continuous_norm.pow n).aestronglyMeasurable hch.measurable_field.aemeasurable).1 h3
  have hQ : Measurable fun ω => ContinuousMap.const unitInterval h + L (φ ω) + V ω := ((L.continuous.measurable.comp hch.measurable_field).const_add _).add hV
  refine ⟨_, hQ, ?_, fun n => ?_⟩
  · filter_upwards [hVe] with ω hω t
    rw [ContinuousMap.add_apply, ContinuousMap.add_apply, hω t, ContinuousMap.const_apply, matPath_apply]
    exact (Chain.obs_eq_chainNoise _ ω).symm
  · refine ((((integrable_const (‖ContinuousMap.const unitInterval h‖ ^ n)).add ((hφ n).const_mul (‖L‖ ^ n))).add (hVm n)).const_mul (3 ^ n)).mono' (hQ.norm.pow_const n).aestronglyMeasurable
      (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    set a := ‖ContinuousMap.const unitInterval h‖
    have ha : 0 ≤ a := norm_nonneg _
    set b := ‖L‖ * ‖φ ω‖
    have hb : 0 ≤ b := by positivity
    have hc : 0 ≤ ‖V ω‖ := norm_nonneg _
    have h2 : ‖ContinuousMap.const unitInterval h + L (φ ω) + V ω‖ ≤ a + b + ‖V ω‖ := (norm_add₃_le).trans (add_le_add (add_le_add le_rfl (L.le_opNorm _)) le_rfl)
    simp only [Pi.add_apply, ← mul_pow]
    set c := ‖V ω‖
    have h3 : a + b + c ≤ 3 * max a (max b c) := by linarith [le_max_left a (max b c), (le_max_left b c).trans (le_max_right a (max b c)), (le_max_right b c).trans (le_max_right a (max b c))]
    refine ((pow_le_pow_left₀ (norm_nonneg _) h2 n).trans (pow_le_pow_left₀ (by positivity) h3 n)).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := pow_nonneg ha n; have := pow_nonneg hb n; have := pow_nonneg hc n
    rcases max_cases a (max b c) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · linarith
    · rcases max_cases b c with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith

end Phi44Eps.Proofs.LowerIdentity
