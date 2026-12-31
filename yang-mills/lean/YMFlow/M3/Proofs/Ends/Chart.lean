module

public import YMFlow.Lib.Haar.RL1
public import YMFlow.M3.Statements.Common

/-!
# l.ends, helper: the energy does not depend on the Haar chart

The constant of l.ends comes before the Haar chart: the Haar density near `0` does not depend on the chart, so neither do the vertices of `𝒲` of one lattice nor
the two-loop energy.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 Filter Topology

variable {N : ℕ} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ}

private theorem wVert_chart (W1 : LocalTerms N c₁ Cj₁) (H H' : HaarChart N) (X : Lie N) {l : ℕ} [NeZero l] (is : Fin l → FLab N) (n : Fin 3) :
    calWVert W1 H X is n = calWVert W1 H' X is n := by
  unfold calWVert
  refine congrArg (taylorCoeff (n : ℕ)) (funext fun t => congrArg (_ + ·) ?_)
  have hev := YMFlow.Lib.Haar.eventually_comp is id Function.injective_id (fun e => Upsilon X t (ptR e.1) (midpt e)) (U := Metric.ball (0 : Lie N) (min H.r H'.r))
    Metric.isOpen_ball (Metric.mem_ball_self (lt_min H.r_pos H'.r_pos))
  unfold dirDeriv
  have hE : (fun s : Fin l → ℝ => negLogHaar H X t (0 + ∑ r, s r • atLink (is r).1 (lieBasis N (is r).2))) =ᶠ[𝓝 0]
      fun s => negLogHaar H' X t (0 + ∑ r, s r • atLink (is r).1 (lieBasis N (is r).2)) := by
    filter_upwards [hev] with s hs
    refine YMFlow.Lib.Haar.negLogHaar_congr H H' X t _ fun e => ?_
    rw [zero_add]
    exact hs e
  rw [(hE.iteratedFDeriv ℝ l).eq_of_nhds]

/-- **`ℰ_R` does not depend on the Haar chart.** -/
theorem energy_chart (W0 : LocalAction N c₀ Cj₀) (W1 : LocalAction N c₁ Cj₁) (H H' : HaarChart N) (X : Lie N) (χ : ℝ → ℝ)
    (G : ℝ → TKer N (Link ℤ) (Link ℤ)) (S : ℝ → TKer N (Pt ℤ) (Pt ℤ)) (R : ℝ) : energyFn W0 W1 H X χ G S R = energyFn W0 W1 H' X χ G S R := by
  have e : oneLattice W0.toLocalTerms W1.toLocalTerms H X = oneLattice W0.toLocalTerms W1.toLocalTerms H' X := by
    have h : (fun (l : ℕ) [NeZero l] (is : Fin l → FLab N) (n : Fin 3) => calWVert W1.toLocalTerms H X is n) =
        fun (l : ℕ) [NeZero l] (is : Fin l → FLab N) (n : Fin 3) => calWVert W1.toLocalTerms H' X is n :=
      funext fun l => funext fun _ => funext fun is => funext fun n => wVert_chart W1.toLocalTerms H H' X is n
    exact congrArg (fun w => ({ toLoopPhi := oneLatticePhi W0.toLocalTerms X, wV := w } : LoopSpace (FLab N) (GLab N) (Dir × LieIdx N) (LieIdx N))) h
  unfold energyFn twoLoopEnergy functionalF
  rw [e]

end YMFlow.M3.Proofs.Ends
