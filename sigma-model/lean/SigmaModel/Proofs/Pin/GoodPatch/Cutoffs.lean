module

public import SigmaModel.Defs.Pin.Local
public import SigmaModel.Proofs.Lift.Gluing.CutoffDerivative
public import SigmaModel.Proofs.Spin.Rough.Clip

/-! First derivatives of the common squared-chord cutoffs, L4551. -/

public section

open Filter
open scoped Topology
namespace SigmaModel.PinGoodPatch

open LocScore

variable {n : ℕ} (X : TorusChain) (g : StepGrid) (b b' : ℝ) (i : ℕ)
variable (S : Finset (X.Grp (i + 1)))

/-- Squared-chord cutoff on an arbitrary full-block patch. -/
@[expose] noncomputable def patchCutoff (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) : ℝ :=
  ∏ e, Bg.descendingCutoff (Real.log b ^ 2) ((2 * Real.log b) ^ 2)
    (X.liftPatchChords g b b' i S q V e ^ 2)

theorem cutoff_le_one (hs : 0 < Real.log b)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) :
    patchCutoff X g b b' i S q V ≤ 1 := by
  obtain ⟨_, _, hcut⟩ := Bg.RescaledCutoff.proof 0
  have hr := (hcut (Real.log b ^ 2) ((2 * Real.log b) ^ 2) (by nlinarith)).2.1
  unfold patchCutoff
  exact Finset.prod_le_one₀ (fun e _ => (hr _).1) (fun e _ => (hr _).2)

theorem cutoff_eq_one (hs : 0 < Real.log b)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hgood : X.LiftGood g b b' i S q V) : patchCutoff X g b b' i S q V = 1 := by
  classical
  obtain ⟨_, _, hcut⟩ := Bg.RescaledCutoff.proof 0
  have hone := (hcut (Real.log b ^ 2) ((2 * Real.log b) ^ 2) (by nlinarith)).2.2.1
  unfold patchCutoff
  apply Finset.prod_eq_one
  intro e _
  apply hone
  have hn : 0 ≤ X.liftPatchChords g b b' i S q V e := by
    rcases e with e | e | y <;> simp only [TorusChain.liftPatchChords] <;>
      split <;> (try simp only [TorusChain.liftFineChord, TorusChain.liftParentChord]) <;>
      positivity
  exact pow_le_pow_left₀ hn (hgood e) 2

theorem cutoff_input_deriv (hs : 0 < Real.log b)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) (a : LiftLabel (X.Grp i) n) :
    DifferentiableAt ℝ (fun t : ℝ => patchCutoff X g b b' i S
      (siteCurve a.1 (Bg.planeGenerator a.2) q t) V) 0 := by
  classical
  let Q := fun t => siteCurve a.1 (Bg.planeGenerator a.2) q t
  have hQ (y : X.Grp i) : DifferentiableAt ℝ (fun t : ℝ => (Q t y : Amb n)) 0 :=
    (hasDerivAt_siteCurve a.1 (Bg.Harmonics.plane_skew a.2) q y).differentiableAt
  obtain ⟨_, _, hcut⟩ := Bg.RescaledCutoff.proof 0
  have hsm := (hcut (Real.log b ^ 2) ((2 * Real.log b) ^ 2)
    (by nlinarith)).1.differentiable (by simp)
  unfold patchCutoff
  apply DifferentiableAt.fun_finsetProd
  intro e _
  apply (hsm _).comp
  rcases e with e | e | y
  · simp only [TorusChain.liftPatchChords]
    split
    · simp only [TorusChain.liftFineChord, Periods.diff, mul_pow]
      exact (differentiableAt_const (𝕜 := ℝ) _).mul
        (DifferentiableAt.norm_sq (𝕜 := ℝ) ((hQ _).sub (hQ _)))
    · exact differentiableAt_const _
  · simp only [TorusChain.liftPatchChords]
    split <;> exact differentiableAt_const _
  · simp only [TorusChain.liftPatchChords]
    split
    · simp only [TorusChain.liftParentChord, mul_pow]
      exact (differentiableAt_const (𝕜 := ℝ) _).mul
        (DifferentiableAt.norm_sq (𝕜 := ℝ) ((hQ _).sub (differentiableAt_const _)))
    · exact differentiableAt_const _

theorem cutoff_output_deriv (hs : 0 < Real.log b)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (a : LiftLabel (X.Grp (i + 1)) n) :
    DifferentiableAt ℝ (fun t : ℝ => patchCutoff X g b b' i S q
      (siteCurve a.1 (Bg.planeGenerator a.2) V t)) 0 := by
  classical
  let W := fun t => siteCurve a.1 (Bg.planeGenerator a.2) V t
  have hW (y : X.Grp (i + 1)) : DifferentiableAt ℝ (fun t : ℝ => (W t y : Amb n)) 0 :=
    (hasDerivAt_siteCurve a.1 (Bg.Harmonics.plane_skew a.2) V y).differentiableAt
  obtain ⟨_, _, hcut⟩ := Bg.RescaledCutoff.proof 0
  have hsm := (hcut (Real.log b ^ 2) ((2 * Real.log b) ^ 2)
    (by nlinarith)).1.differentiable (by simp)
  unfold patchCutoff
  apply DifferentiableAt.fun_finsetProd
  intro e _
  apply (hsm _).comp
  rcases e with e | e | y
  · simp only [TorusChain.liftPatchChords]
    split <;> exact differentiableAt_const _
  · simp only [TorusChain.liftPatchChords]
    split
    · simp only [TorusChain.liftFineChord, Periods.diff, mul_pow]
      exact (differentiableAt_const (𝕜 := ℝ) _).mul
        (DifferentiableAt.norm_sq (𝕜 := ℝ) ((hW _).sub (hW _)))
    · exact differentiableAt_const _
  · simp only [TorusChain.liftPatchChords]
    split
    · simp only [TorusChain.liftParentChord, mul_pow]
      exact (differentiableAt_const (𝕜 := ℝ) _).mul
        (DifferentiableAt.norm_sq (𝕜 := ℝ) ((differentiableAt_const _).sub (hW _)))
    · exact differentiableAt_const _

/-- The closed good patch lies in the open set with all scaled chords strictly below twice
the cutoff radius. -/
theorem eventually_weak_good (hs : 0 < Real.log b)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hgood : X.LiftGood g b b' i S q V) :
    ∀ᶠ p : Config (X.Grp i) n × Config (X.Grp (i + 1)) n in 𝓝 (q, V),
      ∀ e, X.liftPatchChords g b b' i S p.1 p.2 e ≤ 2 * Real.log b := by
  classical
  let E := EdgeOf (X.Grp i) ⊕ EdgeOf (X.Grp (i + 1)) ⊕ X.Grp i
  let P := Config (X.Grp i) n × Config (X.Grp (i + 1)) n
  let f (e : E) (p : P) := X.liftPatchChords g b b' i S p.1 p.2 e
  have hm (e : E) : ∀ᶠ p : P in 𝓝 (q, V), f e p ≤ 2 * Real.log b := by
    have hc : Continuous (f e) := LiftChordProof.patchChord_continuous (n := n) X g b b' i S e
    have ht : f e (q, V) < 2 * Real.log b := (hgood e).trans_lt (by linarith)
    have ho : IsOpen {p : P | f e p < 2 * Real.log b} := isOpen_lt hc continuous_const
    have he : {p : P | f e p < 2 * Real.log b} ∈ 𝓝 (q, V) := ho.mem_nhds ht
    exact Filter.Eventually.mono he fun p hp => (show f e p < 2 * Real.log b from hp).le
  exact Filter.eventually_all.mpr hm

end SigmaModel.PinGoodPatch
