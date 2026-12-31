module

public import Phi44Eps.Statements.Foundations.FndB.LatticeDynamics
import Phi44Eps.Proofs.Foundations.Periodisation.Images
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Periodic Langevin paths

In line 5674 of `paper/phi44eps.tex`, the torus solution is lifted to the lattice.
Group the interaction by the fibres of the torus projection, using the
periodisation from line 758. Grouping the absolute interaction separately
gives a finite continuous sum in time for the condition in line 364.
-/

open MeasureTheory Set
open scoped NNReal ENNReal

namespace Phi44Eps.Proofs

private theorem torusProj_sub (n : ℕ) (x y : Site) :
    torusProj n (x - y) = torusProj n x - torusProj n y := by
  funext k
  exact Int.cast_sub (x k) (y k)

private theorem hasSum_interaction_fibre {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)
    (n : ℕ) [NeZero n] (x : Site) (a : TorusSite n) :
    HasSum (fun y : Site => if torusProj n y = a then latticeInteraction ε x y else 0)
      (torusInteraction n ε (torusProj n x) a) := by
  classical
  have h := (torusKernelPeriodisation n (torusProj n x - a)).2 ε hε hε1
  have hsum := (Periodisation.hasSum_images_iff n (torusProj n x - a)
    (kineticKernel ε) (torusInteraction n ε (torusProj n x) a)).mp h.1
  refine ((Equiv.subLeft x).hasSum_iff.mpr hsum).congr_fun fun y => ?_
  change _ = (if torusProj n (x - y) = torusProj n x - a then kineticKernel ε (x - y) else 0)
  simp only [torusProj_sub, sub_right_inj, latticeInteraction]

private theorem hasSum_mul_proj {n : ℕ} [NeZero n] {K : Site → ℝ} {c : TorusSite n → ℝ}
    (h : ∀ a, HasSum (fun y : Site => if torusProj n y = a then K y else 0) (c a))
    (φ : TorusField n) :
    HasSum (fun y : Site => K y * φ (torusProj n y)) (∑ a, c a * φ a) := by
  refine Periodisation.hasSum_of_fibres n fun a => ((h a).mul_right (φ a)).congr_fun ?_
  intro y
  by_cases hy : torusProj n y = a
  · simp only [hy, ite_true]
  · simp only [hy, ite_false, zero_mul]

private theorem finite_interaction_integral {X Y : Type} [Fintype Y]
    (u : ℝ≥0 → Y → ℝ) (hu : ∀ a, Continuous fun t => u t a)
    (f : ℝ≥0 → X → ℝ) (c : Y → ℝ)
    (hs : ∀ t, HasSum (fun y => ‖f t y‖) (∑ a, c a * ‖u t a‖)) (T : ℝ≥0) :
    ∫⁻ s in Icc (0 : ℝ) T, ∑' y, ‖f s.toNNReal y‖ₑ < ⊤ := by
  have hcont : Continuous fun s : ℝ => ∑ a, c a * ‖u s.toNNReal a‖ :=
    continuous_finsetSum _ fun a _ => ((hu a).comp continuous_real_toNNReal).norm.const_mul (c a)
  have hi : IntegrableOn (fun s : ℝ => ∑ a, c a * ‖u s.toNNReal a‖) (Icc 0 T) :=
    hcont.integrableOn_Icc
  refine lt_of_le_of_lt (lintegral_mono ?_) hi.hasFiniteIntegral
  intro s
  change (∑' y, ‖f s.toNNReal y‖ₑ) ≤ ‖∑ a, c a * ‖u s.toNNReal a‖‖ₑ
  have h := hs s.toNNReal
  simp_rw [← ofReal_norm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) h.summable, h.tsum_eq]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

/-- The torus path and its periodic lift solve the same Langevin equation
at projected sites (paper line 5674). -/
public theorem periodicLangevinPath : Phi44Eps.PeriodicLangevinPath.Stmt := by
  classical
  intro ε hε n _ m g w u
  have hε1 : ε < 1 := hε.2.trans_lt (by norm_num)
  have hfibre (x : Site) := hasSum_interaction_fibre hε.1 hε1 n x
  have hdrift (φ : TorusField n) (x : Site) :
      langevinDrift (latticeInteraction ε) m g (fun y => φ (torusProj n y)) x =
        langevinDrift (torusInteraction n ε) m g φ (torusProj n x) := by
    simp only [langevinDrift, (hasSum_mul_proj (hfibre x) φ).tsum_eq, tsum_fintype]
  constructor
  · intro h
    refine ⟨fun x => h.continuous (torusProj n x), ?_, fun t x => ?_⟩
    · intro x T
      have ha (a : TorusSite n) :
          Summable (fun y : Site => if torusProj n y = a then ‖latticeInteraction ε x y‖ else 0) := by
        simpa only [Real.norm_eq_abs, apply_ite abs, abs_zero] using (hfibre x a).summable.abs
      refine finite_interaction_integral u h.continuous
        (fun t y => latticeInteraction ε x y * u t (torusProj n y))
        (fun a => ∑' y : Site, if torusProj n y = a then ‖latticeInteraction ε x y‖ else 0)
        (fun t => ?_) T
      exact (hasSum_mul_proj (fun a => (ha a).hasSum) (fun a => ‖u t a‖)).congr_fun
        fun y => norm_mul _ _
    · simpa only [hdrift] using h.integral_eq t (torusProj n x)
  · intro h
    have hc (a : TorusSite n) : Continuous fun t => u t a := by
      simpa only [torusProj_torusRep] using h.continuous (torusRep a)
    refine ⟨hc, ?_, fun t a => ?_⟩
    · intro a T
      refine finite_interaction_integral u hc (fun t y => torusInteraction n ε a y * u t y)
        (fun y => ‖torusInteraction n ε a y‖) (fun t => ?_) T
      simpa only [norm_mul] using hasSum_fintype (fun y => ‖torusInteraction n ε a y * u t y‖)
    · simpa only [hdrift, torusProj_torusRep] using h.integral_eq t (torusRep a)

end Phi44Eps.Proofs
