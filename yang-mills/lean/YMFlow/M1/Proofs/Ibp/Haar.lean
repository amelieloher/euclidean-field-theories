module

public import YMFlow.M1.Proofs.Ibp.Exp
public import YMFlow.M1.Statements.Facts
public import Mathlib.Analysis.Calculus.ParametricIntegral

public section

noncomputable section

open Filter Topology MeasureTheory

namespace YMFlow.M1.Ibp

open YMFlow

variable {N : ℕ} {L : ℕ+}

theorem continuous_expMul (A : Field (Torus L) (Lie N)) :
    Continuous (fun U : Field (Torus L) (SU N) => expMul A U) :=
  continuous_pi fun e => continuous_const.mul (continuous_apply e)

/-- The product Haar measure is invariant under `U ↦ exp(A)U`. -/
theorem map_expMul (hInv : Facts.Haar.InvStmt N) (A : Field (Torus L) (Lie N)) :
    (haarField L).map (expMul A) = haarField L := by
  haveI := isProbabilityMeasure_haarSU N
  set f : (e : Link (Torus L)) → SU N → SU N := fun e y => expSU (A e) * y with hf
  have hfm : ∀ e, Measurable (f e) := fun e => (continuous_const.mul continuous_id).measurable
  have hmap : ∀ e, (haarSU N).map (f e) = haarSU N := fun e => hInv.1 (expSU (A e))
  haveI : ∀ e, SigmaFinite (((fun _ : Link (Torus L) => haarSU N) e).map (f e)) := fun e => by
    show SigmaFinite ((haarSU N).map (f e))
    rw [hmap e]; infer_instance
  have h := Measure.pi_map_pi (μ := fun _ : Link (Torus L) => haarSU N) (f := f)
    (fun e => (hfm e).aemeasurable)
  have h2 : (haarField L).map (expMul A) = Measure.pi (fun e => (haarSU N).map (f e)) := h
  rw [h2]
  unfold haarField
  congr 1
  funext e
  exact hmap e

theorem hasDerivAt_line (F : Field (Torus L) (SU N) → ℝ) (F' : Field (Torus L) (SU N) → ℝ)
    (A : Field (Torus L) (Lie N))
    (hd : ∀ V, HasDerivAt (fun t : ℝ => F (expMul (t • A) V)) (F' V) 0)
    (U : Field (Torus L) (SU N)) (s : ℝ) :
    HasDerivAt (fun t : ℝ => F (expMul (t • A) U)) (F' (expMul (s • A) U)) s := by
  have h0 : HasDerivAt (fun t : ℝ => F (expMul (t • A) (expMul (s • A) U))) (F' (expMul (s • A) U))
      (s - s) := by
    rw [sub_self]; exact hd _
  have h := h0.comp_sub_const s s
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  simp only
  rw [← expMul_add]
  congr 3
  ring

/-- `∫ ∂_A F = 0` for a function with a continuous derivative along the left action. -/
theorem integral_deriv_eq_zero (hInv : Facts.Haar.InvStmt N) (A : Field (Torus L) (Lie N))
    (F F' : Field (Torus L) (SU N) → ℝ) (hF : Continuous F) (hF' : Continuous F')
    (hd : ∀ V, HasDerivAt (fun t : ℝ => F (expMul (t • A) V)) (F' V) 0) :
    ∫ U, F' U ∂(haarField L) = 0 := by
  haveI := isProbabilityMeasure_haarField (N := N) L
  haveI : Nonempty (Field (Torus L) (SU N)) := ⟨fun _ => 1⟩
  obtain ⟨U0, -, hU0'⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hF'.abs.continuousOn
  have hU0 : ∀ y, |F' y| ≤ |F' U0| := fun y => hU0' (Set.mem_univ y)
  have hline := hasDerivAt_line F F' A hd
  have hcF : ∀ s : ℝ, Continuous (fun U : Field (Torus L) (SU N) => F (expMul (s • A) U)) :=
    fun s => hF.comp (continuous_expMul _)
  have hcF' : ∀ s : ℝ, Continuous (fun U : Field (Torus L) (SU N) => F' (expMul (s • A) U)) :=
    fun s => hF'.comp (continuous_expMul _)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := haarField L)
    (F := fun (s : ℝ) (U : Field (Torus L) (SU N)) => F (expMul (s • A) U))
    (F' := fun (s : ℝ) (U : Field (Torus L) (SU N)) => F' (expMul (s • A) U))
    (x₀ := 0) (s := Set.univ) (bound := fun _ => |F' U0|) Filter.univ_mem
    (Filter.Eventually.of_forall fun s => (hcF s).aestronglyMeasurable)
    ((hcF 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hcF' 0).aestronglyMeasurable
    (Filter.Eventually.of_forall fun U s _ => by simpa using hU0 (expMul (s • A) U))
    (integrable_const _)
    (Filter.Eventually.of_forall fun U s _ => hline U s)
  have hconst : (fun s : ℝ => ∫ U, F (expMul (s • A) U) ∂(haarField L)) =
      fun _ => ∫ U, F U ∂(haarField L) := by
    funext s
    have := integral_map (μ := haarField L) (φ := expMul (s • A)) (f := F)
      (continuous_expMul _).aemeasurable (by rw [map_expMul hInv]; exact hF.aestronglyMeasurable)
    rw [map_expMul hInv] at this
    exact this.symm
  rw [hconst] at key
  have h0 := key.2.unique (hasDerivAt_const (0 : ℝ) (∫ U, F U ∂(haarField L)))
  simp only [expMul_zero] at h0
  exact h0

end YMFlow.M1.Ibp
