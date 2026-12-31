module

public import Phi44.Proofs.S12.Average.LinkLinearity
public import Phi44.Statements.S12.ConditionalLinkBounds
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.S1314.TwoGrad.BackwardNorm
import Phi44.Proofs.S12.RevDom.Levels
import Phi44.Proofs.S12.RevDom.Spin
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Measurable bounded links in the native chain types

Collect the pointwise block estimate of Lemma 12.1 and the diagonal
spin estimate used in Step 6 (paper lines 4271 and 4280).
-/

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Topology Matrix

namespace Phi44.Proofs.Average

private theorem cast_field_inverse {A B : ℕ} (h : A = B) (x : TorusField A) :
    castField h.symm (castField h x) = x := by subst B; rfl

private theorem cast_site_inverse {A B : ℕ} (h : A = B) (x : TorusSite A) :
    castSite h.symm (castSite h x) = x := by subst B; rfl

/-- Apply the bounds at the tuned masses and move the sites back to
the native type of each extended level. -/
public theorem tuned_native_links (hL : ConditionalLinkBounds.Stmt) (hTune : TunedMass.Stmt)
    (hD : FlowDomain.Stmt) (hSite : TransferMatrix.OneSitePotential.Stmt) (hW : SpinPotential.Regular.Stmt) :
    ∃ c > (0 : ℝ), TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g →
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M → -1 ≤ T.lam M →
      let Ch := depthChain D.b D.Q M (T.lam M) g
      ∀ J : Ch.LinkFamily, Ch.IsLinkFamily J →
      (∀ s z u y, u ≠ y → J 0 s z u y = 0) ∧
      (∀ s z u y, |J 0 s z u y| ≤ 2) ∧
      (∀ j (hj : j < M) s z u y,
        |J (j + 1) s z u y| ≤ C * Real.exp (-(c / (D.b : ℝ)) *
          torusDist (castSite (Ch.side_step j hj) u) (scaleSite D.b y))) ∧
      (∀ e ≤ M, ∀ u y, Measurable
        (fun p : TorusField (Ch.extSide (e + 1)) × TorusField (Ch.extSide e) => J e p.1 p.2 u y)) := by
  obtain ⟨c, hc, hL⟩ := hL
  refine ⟨c, hc, ?_⟩
  refine MobilityAux.tunedEventually_mono ?_ (MobilityAux.tunedEventually_and hL (RevDom.measurable_levels hTune hD))
  intro D ⟨⟨C, hC, hL⟩, hmeas⟩
  refine ⟨C, hC, ?_⟩
  filter_upwards [hL, hmeas] with g hL hmeas
  intro hg T M hM hm Ch J hJ
  have hc : 0 < 64 + T.lam M := by linarith
  obtain ⟨hbnd, hSpinm⟩ := RevDom.spin_link_data hSite hW hg hc (J 0) hJ.1
  refine ⟨fun s z u y huy => ?_, fun s z u y => ?_, fun j hj s z u y => ?_, ?_⟩
  · have hh := hSite (TorusSite (D.side M))
      (fun i (t : ℝ) => (32 + T.lam M / 2) * t ^ 2 + g / 4 * t ^ 4 - 64 * t * s i)
      (64 + T.lam M) 64 hc (by norm_num) (hW _ _ _ hg s).1 (hW _ _ _ hg s).2
    exact ((hh.2 (J 0 s) (hJ.1 s)).2 z u y huy)
  · refine (hbnd s z u y).trans ((div_le_iff₀ hc).mpr ?_)
    linarith
  · let h := Ch.side_step j hj
    let Jl := fun (s : TorusField (Ch.side (j + 1))) (φ : TorusField (D.b * Ch.side (j + 1))) =>
      Matrix.of fun u y => J (j + 1) s (castField h.symm φ) (castSite h.symm u) y
    have hh := (hL T M hM j hj Jl (hJ.2 j hj) s (castSite h u) (castSite h u) y y).1 (castField h z)
    change |J (j + 1) s (castField h.symm (castField h z)) (castSite h.symm (castSite h u)) y| ≤
      C * Real.exp (-c * torusDist (castSite h u) (scaleSite D.b y) / (D.b : ℝ)) at hh
    have he : J (j + 1) s (castField h.symm (castField h z)) (castSite h.symm (castSite h u)) y =
        J (j + 1) s z u y := congrArg₂ (fun z u => J (j + 1) s z u y)
          (cast_field_inverse h z) (cast_site_inverse h u)
    exact (congrArg abs he ▸ hh).trans_eq (by ring_nf)
  · intro e he u y
    cases e with
    | zero => exact hSpinm u y
    | succ j => exact hmeas T M hM J hJ j he u y

private theorem native_step_dom (hDom : ChainDomination.Stmt) (b Q M : ℕ) [NeZero b] [NeZero Q]
    (mass g : ℝ) (hg : 0 < g) (e : ℕ) (he : e ≤ M) :
    let Ch := depthChain b Q M mass g
    ∀ s, IsProbabilityMeasure (Ch.stepLaw e he s) ∧
      ∃ k : ℝ≥0∞, k < ∞ ∧ Ch.stepLaw e he s ≤ k • Ch.extLaw e := by
  intro Ch s
  have h := hDom b Q M mass g hg e 0 (by omega) s
  have hh : Ch.stepLawUp e 1 (by change e + 1 ≤ M + 1; omega) s = Ch.stepLaw e he s := Measure.bind_dirac
  exact hh ▸ h

/-- Put the pointwise links in the additive domain used by the product
and weighted expansions. -/
public theorem native_row_maps (hCons : ChainConsistency.Stmt) (hDom : ChainDomination.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g) :
    let Ch := depthChain b Q M mass g
    ∀ J : Ch.LinkFamily, ∀ B : ℝ, 0 ≤ B →
    (∀ e ≤ M, ∀ s z u y, |J e s z u y| ≤ B) →
    (∀ e ≤ M, ∀ u y, Measurable
      (fun p : TorusField (Ch.extSide (e + 1)) × TorusField (Ch.extSide e) => J e p.1 p.2 u y)) →
    ∃ T : (e : ℕ) → rowSpace Ch e →+ rowSpace Ch (e + 1),
      ∀ e (he : e ≤ M) F s y, (T e F).1 s y =
        Ch.linkStepExt J e he (fun z (_ : Unit) u => F.1 z u) s () y := by
  intro Ch J B hB hbnd hmeas
  classical
  have hstep (e : ℕ) (he : e ≤ M) :
      Measurable (Ch.stepLaw e he) ∧ (Ch.extLaw (e + 1)).bind (Ch.stepLaw e he) = Ch.extLaw e := by
    obtain ⟨hm, hbind⟩ := TwoGrad.backward_step_marginal hCons b Q M mass g hg e he
    exact ⟨hm, hbind⟩
  let T (e : ℕ) : rowSpace Ch e →+ rowSpace Ch (e + 1) :=
    if he : e ≤ M then linkRowMap Ch J e he (hstep e he).1 (hstep e he).2
      (native_step_dom hDom b Q M mass g hg e he) (hmeas e he) hB (hbnd e he) else 0
  refine ⟨T, fun e he F s y => ?_⟩
  rw [show T e = linkRowMap Ch J e he (hstep e he).1 (hstep e he).2
    (native_step_dom hDom b Q M mass g hg e he) (hmeas e he) hB (hbnd e he) by simp only [T, dite_eq_left he]]
  exact linkRowMap_apply Ch J e he _ _ _ _ _ _ F s y

end Phi44.Proofs.Average
