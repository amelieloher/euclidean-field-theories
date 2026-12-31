module

public import Phi44Eps.Statements.S9.ChainStatements
import Phi44Eps.Proofs.S9.Chain.Disintegration
import Phi44Eps.Proofs.S9.LatticeChain.Field
import Phi44Eps.Proofs.S9.LatticeChain.FineNoise
import Phi44Eps.Proofs.S9.LatticeChain.Kernels
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-!
# The chain of observations in infinite volume

Paper `paper/phi44eps.tex`, lines 2999–3001, the paragraph "Infinite volume". Let the field and the observations belong to the base `(∞, 0)` on `ℤ³`, at a mass `λ ≥ λ_c`. Given the
observations at the lengths `u ≥ r` the field has the law `E_{r,h_r}`, and the finer observations belong to the base `(r, h_r)`; `h_r` has linear growth almost surely.

The paper passes to the limit from tori, at `λ > λ_c`, and then lets `λ` decrease to `λ_c`. Here the passage is from free laws in finite sets, directly at `λ`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace Phi44Eps.Proofs.LatticeChain

variable {ε lam r : ℝ} {g : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → Field} {H : ℝ → Ω → Field}

/-- The conditional law of the field, given the σ-algebra of the observations at the lengths `u ≥ r`. -/
private theorem hasConditionalLaw_field (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam)
    (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) (hr : 0 < r) : HasConditionalLaw (fun ω => cutLaw ε g lam r (H r ω)) φ P (obsSigma H (coarseLengths r ⊤)) := by
  intro F hF hi
  have hP := ch.isProbabilityMeasure
  obtain ⟨κ, hκM, hκ⟩ := exists_latticeKernel hgb.1 (b := -lam) (J := interactionKernel ε lam (cutKernel ε r)) fun k hk => latticeLawExists_of_mem hε hgb hlam hr hk
  let r₀ : coarseLengths r ⊤ := ⟨r, le_rfl, le_top⟩
  let W : Ω → coarseLengths r ⊤ × Site → ℝ := fun ω t => H t.1 ω t.2
  have hW : Measurable W := Measurable.of_eval fun t =>
    (measurable_pi_apply t.2).comp (ch.measurable_obs t.1 (mem_chainLengths_top.2 (hr.trans_le t.1.2.1)))
  have he : Measurable fun (z : coarseLengths r ⊤ × Site → ℝ) (w : Site) => z (r₀, w) := Measurable.of_eval fun w => measurable_pi_apply (r₀, w)
  have h1 := map_obs_field hε hgb hlam ch hr hκ r₀ rfl he
  have hσ : obsSigma H (coarseLengths r ⊤) = MeasurableSpace.comap W inferInstance := by
    have h2 := (MeasurableEquiv.curry (coarseLengths r ⊤) Site ℝ).measurableEmbedding.comap_eq
    rw [← h2, MeasurableSpace.comap_comp]
    rfl
  rw [hσ]
  refine (Chain.condExp_kernel hW ch.measurable_field h1 hF hi).trans ?_
  filter_upwards [ae_obs_mem hε hgb ch hr] with ω hω
  have h3 : κ (H r ω) = cutLaw ε g lam r (H r ω) := hκ _ hω
  rw [Kernel.comap_apply]
  exact congrArg (fun μ : Measure Field => ∫ y, F y ∂μ) h3

/-- Almost surely all series `D_s φ`, `s > 0`, converge. -/
private theorem ae_summable_all (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) :
    ∀ᵐ ω ∂P, ∀ s : ℝ, 0 < s → ∀ x, Summable fun y => cutKernel ε s (x - y) * φ ω y := by
  have hn (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := by positivity
  filter_upwards [ae_all_iff.2 fun n : ℕ => ae_summable_field hε hgb ch (hn n)] with ω hω s hs x
  obtain ⟨n, hns⟩ := exists_nat_one_div_lt hs
  refine Summable.of_norm_bounded (hω n x).norm fun y => ?_
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (cutKernel_nonneg hε hs _), Real.norm_of_nonneg (cutKernel_nonneg hε (hn n) _)]
  exact mul_le_mul_of_nonneg_right (cutKernel_le hε (hn n) hns.le _) (norm_nonneg _)

/-- The noise of the finer observations is `ζ_s - ζ_r`, almost surely for all `s ≤ r` together. -/
private theorem ae_fine_eq (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) (hr : 0 < r) :
    ∀ᵐ ω ∂P, ∀ s ∈ chainLengths (ENNReal.ofReal r), ∀ x,
      obsNoise (fun u x y => windowKernel ε u ⊤ (x - y)) (fun _ => 0) φ H s ω x - obsNoise (fun u x y => windowKernel ε u ⊤ (x - y)) (fun _ => 0) φ H r ω x =
        obsNoise (fun u x y => windowKernel ε u (ENNReal.ofReal r) (x - y)) (H r) φ H s ω x := by
  filter_upwards [ae_summable_all hε hgb ch] with ω hω s hs x
  simp only [obsNoise, windowKernel_top, windowKernel_ofReal ε _ hr, sub_mul, Pi.zero_apply]
  rw [(hω s hs.1 x).tsum_sub (hω r hr x)]
  ring

/-- Lemma 9.7(i) on `ℤ³`. -/
private theorem isConditionalChain (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam)
    (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) (hr : 0 < r) : IsLatticeConditionalChain ε g lam r ⊤ φ H P := by
  have hP := ch.isProbabilityMeasure
  have hrS : r ∈ chainLengths ⊤ := mem_chainLengths_top.2 hr
  have hU : chainLengths (ENNReal.ofReal r) ⊆ chainLengths ⊤ := fun s hs => mem_chainLengths_top.2 hs.1
  have hV : coarseLengths r ⊤ ⊆ chainLengths ⊤ := fun u hu => mem_chainLengths_top.2 (hr.trans_le hu.1)
  have hle {s : ℝ} (hs : s ∈ chainLengths (ENNReal.ofReal r)) : s ≤ r := ((mem_chainLengths_ofReal hr).1 hs).2
  have hae := ae_fine_eq hε hgb ch hr
  refine ⟨hasConditionalLaw_field hε hgb hlam ch hr, isGaussianNoise_congr (isGaussianNoise_sub ch.noise hrS hU fun s hs s' hs' x y => ?_) hae, ?_⟩
  · simp only [windowKernel_top, windowKernel_ofReal ε _ hr, max_self, max_eq_right (hle hs), max_eq_left (hle hs')]
    ring
  · have h1 := indepFun_obs_sub ch.measurable_field ch.measurable_obs ch.noise ch.indep hrS hU hV fun v hv s hs x y => by
      rw [max_eq_left ((hle hs).trans hv.1), max_eq_left hv.1]
    exact h1.congr .rfl (hae.mono fun ω hω => funext fun s => funext fun x => hω s s.2 x)

end LatticeChain

open Phi44Eps.Proofs.LatticeChain

/-- **The chain of observations in infinite volume** (lines 2999–3001). -/
theorem latticeObservationChain : Phi44Eps.LatticeObservationChain.Stmt := by
  intro ε g lam hε0 hε1 hgb hlam Ω _ P φ H ch r hr
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hε0, hε1⟩
  refine ⟨isConditionalChain hε hgb hlam ch hr, ?_⟩
  filter_upwards [ae_obs_mem hε hgb ch hr, ae_summable_field hε hgb ch hr] with ω h1 h2
  exact ⟨latticeLawExists_of_mem hε hgb hlam hr h1, h1, h2⟩

end Phi44Eps.Proofs
