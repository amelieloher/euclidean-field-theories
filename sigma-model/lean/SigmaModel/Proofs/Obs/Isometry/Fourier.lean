module

public import SigmaModel.Proofs.Obs.EdgeLift.Realization
public import SigmaModel.Proofs.Obs.EdgeLift.Geometry
import Mathlib.Tactic.Ring

/-!
# Real coefficient Fourier calculus (Isometry, L990–L1006)

A bounded holomorphic periodic symbol with the reality relation is reconstructed
from its real plane coefficients.
-/

public section

namespace SigmaModel.ObsIsometry

open Bg ObsEdgeLift Complex

theorem periodic_real {a B : ℝ} {f : Momentum → ℂ} (hf : StripSymbol a B f) :
    ∀ i (p : Fin 2 → ℝ), f (realMomentum (Function.update p i (p i + 2 * Real.pi))) =
      f (realMomentum p) := by
  intro i p
  rw [show realMomentum (Function.update p i (p i + 2 * Real.pi)) =
      Function.update (realMomentum p) i (realMomentum p i + (2 * Real.pi : ℝ)) by
    ext j
    by_cases hj : j = i
    · subst j
      simp [realMomentum, ofReal_add]
    · simp [realMomentum, Function.update_of_ne hj]]
  exact hf.1 _ _

/-- Real-frequency Fourier inversion for a bounded analytic symbol. -/
theorem symbol_hasSum {a B : ℝ} {f : Momentum → ℂ} (ha : 0 < a) (hB : 0 ≤ B)
    (hf : StripSymbol a B f) (p : Fin 2 → ℝ) :
    HasSum (fun x => planeCoeff (fun q => f (realMomentum q)) x *
      latticeWave (realMomentum p) x) (f (realMomentum p)) := by
  obtain ⟨C, _, hdec⟩ := StripCoefficientDecay.proof a 0 le_rfl ha
  have hs : Summable fun x => ‖planeCoeff (fun p => f (realMomentum p)) x‖ := by
    simpa only [zero_mul, Real.exp_zero, one_mul] using (hdec B hB f hf).2.1
  exact (PlaneFourier.proof _ (continuous_on_real ha hf) (periodic_real hf)).2 hs p

/-- A symbol that conjugates under momentum reversal has real plane coefficients. -/
theorem coefficient_real {a B : ℝ} {f : Momentum → ℂ} (ha : 0 < a) (hB : 0 ≤ B)
    (hf : StripSymbol a B f)
    (hreal : ∀ p : Fin 2 → ℝ, f (realMomentum (-p)) = star (f (realMomentum p))) :
    ∀ x, ((planeCoeff (fun p => f (realMomentum p)) x).re : ℂ) =
      planeCoeff (fun p => f (realMomentum p)) x := by
  let K := planeCoeff (fun p => f (realMomentum p))
  let J : Lattice → ℂ := fun z => star (K z)
  obtain ⟨C, _, hd⟩ := StripCoefficientDecay.proof a (a / 2) (by positivity) (by linarith)
  have hdec : Summable (fun z => Real.exp (a / 2 * latticeSize z) * ‖J z‖) ∧
      (∑' z, Real.exp (a / 2 * latticeSize z) * ‖J z‖) ≤ C * B := by
    simpa only [J, K, latticeSize, norm_star] using (hd B hB f hf).2
  have hinv := KernelSymbol.proof (a / 2) (C * B) (half_pos ha) J hdec.1 hdec.2
  have he (p : Fin 2 → ℝ) :
      (∑' z, J z * latticeWave (realMomentum p) z) = f (realMomentum p) := by
    have hh := (symbol_hasSum ha hB hf (-p)).tsum_eq
    have hc := congrArg star hh
    change (starRingEnd ℂ) _ = _ at hc
    rw [Complex.conj_tsum] at hc
    have hw (z : Lattice) : star (latticeWave (realMomentum (-p)) z) =
        latticeWave (realMomentum p) z := by
      rw [wave_real_star, show realMomentum (-p) = -realMomentum p by
        funext i; simp [realMomentum], wave_neg, neg_neg]
    simp only [map_mul, hreal, star_star] at hc
    change (∑' z, star (K z) * star (latticeWave (realMomentum (-p)) z)) =
      f (realMomentum p) at hc
    simpa only [J, hw] using hc
  have hKJ : K = J := by
    rw [← hinv.2.2]
    exact congrArg (fun h => planeCoeff h) (funext he).symm
  intro x
  have h := congrFun hKJ x
  have hi := congrArg Complex.im h
  change (K x).im = -(K x).im at hi
  apply Complex.ext
  · simp
  · simp only [ofReal_im]
    linarith

theorem symbol_real_coefficients {a B : ℝ} {f : Momentum → ℂ}
    (ha : 0 < a) (hB : 0 ≤ B) (hf : StripSymbol a B f)
    (hreal : ∀ p : Fin 2 → ℝ, f (realMomentum (-p)) = star (f (realMomentum p))) :
    ∀ p : Fin 2 → ℝ,
      waveSymbol (fun z => (planeCoeff (fun q => f (realMomentum q)) z).re)
        (realMomentum p) = f (realMomentum p) := by
  intro p
  unfold waveSymbol
  simp_rw [coefficient_real ha hB hf hreal]
  exact (symbol_hasSum ha hB hf p).tsum_eq

/-- The entry of an edge coefficient has the same absolute budget as the full matrix. -/
theorem entry_dist {β β' : EdgeCoef} {a B : ℝ} (h : β.DistLe β' a B) (i j : Fin 2) :
    FormDistLe (fun z => β z i j) (fun z => β' z i j) a B := by
  intro S
  refine (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_
    (Real.exp_pos _).le).trans (h S)
  exact (Finset.single_le_sum (fun k _ => abs_nonneg (β z i k - β' z i k))
    (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ =>
      abs_nonneg (β z k l - β' z k l)) (Finset.mem_univ i))

/-- Matrix symbol of an exponentially summable edge kernel. -/
@[expose] noncomputable def edgeSymbol (β : EdgeCoef) (p : Momentum) : EdgeMatrix :=
  Matrix.of fun i j => waveSymbol (fun z => β z i j) p

theorem edgeSymbol_strip {β : EdgeCoef} {a B : ℝ} (ha : 0 < a)
    (h : β.DistLe 0 a B) (i j : Fin 2) :
    StripSymbol (a / 2) B (fun p => edgeSymbol β p i j) :=
  (waveSymbol_weighted ha (entry_dist h i j)).1

theorem edgeSymbol_coeff {β : EdgeCoef} {a B : ℝ} (ha : 0 < a)
    (h : β.DistLe 0 a B) : matrixCoefficient (edgeSymbol β) = β := by
  funext z i j
  unfold matrixCoefficient edgeSymbol
  simp only [Matrix.of_apply]
  rw [(waveSymbol_weighted ha (entry_dist h i j)).2.2]
  rfl

end SigmaModel.ObsIsometry
