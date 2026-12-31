module

public import Phi44Eps.Proofs.S20.Square.Pointwise
import Phi44Eps.Proofs.Foundations.RiemannSums.Zone
import Phi44Eps.Proofs.S20.Constants.Continuity
import Phi44Eps.Proofs.S20.Identity.Decomp
import Phi44Eps.Proofs.S20.Identity.Path
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Phi44Eps.Proofs.S20.Reduction.Version
import Phi44Eps.Proofs.S20.Square.Kernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Continuity in the levels and the square along a path

Paper `paper/phi44eps.tex`, line 9006. The kernel `k_t` and the coefficient of `𝓘₂` are continuous in the levels. `𝒴(y)` is the integral of a continuous function of the level along almost every path, and this function has a version
that is measurable in the level and in the chance variable together.
-/

public section

open MeasureTheory Finset
open scoped Matrix

namespace Phi44Eps.Proofs.LowerSquare

variable {B : LowerBlock} {E : ℝ}

theorem continuous_kKer (h : Bounds B E) (x : TorusSite B.N) : Continuous fun t => B.kKer t x := by
  have h1 (k : TorusSite B.N) : Continuous fun t : ℝ => B.symk t (lapSymbol (torusMomentum k)) :=
    LowerConst.cont_symk B.cΞ h.ε_pos h.ε_le (r := fun _ => B.r₀) continuous_const (fun _ => h.r_pos) continuous_id continuous_const fun _ => RiemannSums.lapSymbol_nonneg _
  exact continuous_const.mul (continuous_finsetSum _ fun k _ => (h1 k).mul continuous_const)

theorem continuous_coeff (h : Bounds B E) : Continuous fun p : ℝ × ℝ => coeff B p.1 p.2 := by
  have hσ := LowerIdentity.continuous_sigma (B := B) h.ε_pos h.r_pos
  have h1 (k : TorusSite B.N) : Continuous fun p : ℝ × ℝ => B.symCovU p.1 p.2 (lapSymbol (torusMomentum k)) :=
    LowerConst.cont_symCovU B.cΞ h.ε_pos h.ε_le (r := fun _ => B.r₀) continuous_const (fun _ => h.r_pos) continuous_snd continuous_const (fun _ => RiemannSums.lapSymbol_nonneg _) continuous_fst
  have h2 (x : TorusSite B.N) : Continuous fun p : ℝ × ℝ => B.op (B.symCovU p.1 p.2) x :=
    continuous_const.mul (continuous_finsetSum _ fun k _ => (h1 k).mul continuous_const)
  have h3 (x : TorusSite B.N) : Continuous fun p : ℝ × ℝ => B.op (B.symk p.1 * B.symk p.2) x := by
    simp only [product_kernel]
    exact continuous_finsetSum _ fun z _ => ((continuous_kKer h _).comp continuous_fst).mul ((continuous_kKer h _).comp continuous_snd)
  unfold coeff
  exact continuous_const.mul (((hσ.comp continuous_fst).mul (hσ.comp continuous_snd)).mul (continuous_finsetSum _ fun x _ => ((h2 x).pow 2).mul (h3 x)))

/-- `𝓘₂` as an integral over the square of the levels. -/
theorem I₂_eq (h : Bounds B E) : B.I₂ = ∫ p : ℝ × ℝ, coeff B p.1 p.2 ∂(volume.restrict (Set.Ioc 0 B.last)).prod (volume.restrict (Set.Ioc 0 B.last)) := by
  have hl := LowerIdentity.last_nonneg (B := B) h.ε_pos
  have hi : Integrable (fun p : ℝ × ℝ => coeff B p.1 p.2) ((volume.restrict (Set.Ioc 0 B.last)).prod (volume.restrict (Set.Ioc 0 B.last))) := by
    rw [Measure.prod_restrict]
    exact ((continuous_coeff h).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [integral_prod _ hi, LowerBlock.I₂]
  simp only [coeff, intervalIntegral.integral_of_le hl, integral_const_mul]

/-- The integrand of `-𝒴(y)` at the level `t`. -/
@[expose] noncomputable def slice (B : LowerBlock) (v : B.Fld) (t : ℝ) (k : B.Fld) (y : TorusSite B.N) : ℝ := ∑ x, v x * sq B t k x * B.kKer t (x - y)

/-- The square of the slices, summed over the sites. -/
theorem sum_slice (v : B.Fld) (t s : ℝ) (k k' : B.Fld) :
    ∑ y, slice B v t k y * slice B v s k' y = ∑ x, ∑ x', v x * v x' * B.op (B.symk t * B.symk s) (x - x') * (sq B t k x * sq B s k' x') := by
  have hq (x x' : TorusSite B.N) : ∑ y, B.kKer t (x - y) * B.kKer s (x' - y) = B.op (B.symk t * B.symk s) (x - x') := by
    rw [product_kernel, ← Equiv.sum_comp (Equiv.addRight x')]
    refine sum_congr rfl fun z _ => ?_
    change B.kKer t (x - (z + x')) * B.kKer s (x' - (z + x')) = _
    rw [show x' - (z + x') = -z by abel, show x - (z + x') = x - x' - z by abel]
    exact congrArg (B.kKer t (x - x' - z) * ·) (((torusFunctionalCalculus B.N).2.2.1 (B.symk s)).2 z)
  simp only [slice, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x' _ => ?_
  rw [← hq, mul_sum, sum_mul]
  exact sum_congr rfl fun y _ => by ring

/-- `𝒴` along a continuous path. -/
theorem termY_eq (h : Bounds B E) (F : B.Fld → ℝ) {p : ℝ → B.Fld} (hp : ContinuousOn p (Set.Icc 0 B.last)) (y : TorusSite B.N) :
    B.termY F p y = -∫ t in Set.Ioc 0 B.last, slice B (B.wbar F (p 0)) t (p t) y := by
  have hl := LowerIdentity.last_nonneg (B := B) h.ε_pos
  have hc (x : TorusSite B.N) : ContinuousOn (fun t => sq B t (p t) x * B.kKer t (x - y)) (Set.Icc 0 B.last) :=
    ((continuous_sq h x).comp_continuousOn (continuousOn_id.prodMk hp)).mul (continuous_kKer h _).continuousOn
  rw [← intervalIntegral.integral_of_le hl]
  simp only [slice, mul_assoc]
  rw [intervalIntegral.integral_finsetSum fun x _ => ((hc x).intervalIntegrable_of_Icc hl).const_mul _, ← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [intervalIntegral.integral_const_mul, LowerBlock.gradPsi, mul_neg]
  rfl

/-- The path read from the observations, for almost every value of the chance variable. -/
theorem exists_version (h : Bounds B E) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld} (hch : B.IsChain φ H P) :
    ∃ q : ℝ → Ω → B.Fld, Measurable (Function.uncurry q) ∧ ∀ᵐ ω ∂P, ContinuousOn (B.path H ω) (Set.Icc 0 B.last) ∧ ∀ t ∈ Set.Icc 0 B.last, q t ω = B.path H ω t := by
  have hm : Measurable (obsPath H (Set.Ioc 0 (B.len 0))) := measurable_pi_iff.2 fun s => hch.measurable_obs s ⟨s.2.1, le_top⟩
  obtain ⟨L, V, hd⟩ := LowerIdentity.exists_pathData h.ε_pos h.ε_le h.param h.r_pos hch
  refine ⟨fun t ω => LowerReduction.readPath h.r_pos t (obsPath H (Set.Ioc 0 (B.len 0)) ω), (LowerReduction.measurable_readPath h.r_pos).comp (measurable_fst.prodMk (hm.comp measurable_snd)), ?_⟩
  filter_upwards [hd.path] with ω hω
  have hc : ContinuousOn (B.path H ω) (Set.Icc 0 B.last) :=
    ((LowerIdentity.continuous_evalAt.comp (continuous_id.prodMk (continuous_const (y := L (H (B.len B.last) ω) + V ω)))).continuousOn).congr fun s hs => (hω s ⟨by linarith [hs.1], hs.2⟩).symm
  exact ⟨hc, fun t ht => LowerReduction.readPath_eq h.r_pos hc ht⟩

end Phi44Eps.Proofs.LowerSquare
