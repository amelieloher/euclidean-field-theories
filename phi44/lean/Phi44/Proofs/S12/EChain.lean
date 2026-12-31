module

public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.S12.ConditionalLinkBounds
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.S7b.MixtureCoercivity
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Phi44.Proofs.S12.EChain.Step
import Phi44.Proofs.S12.EChain.Tuning

/-! The conditional chain rule (e.chain), paper lines 3859–3870. -/

open Filter MeasureTheory
open scoped ENNReal Topology Matrix ContDiff

namespace Phi44.Proofs

open EChain

private theorem eChain_setup_and {P Q : TunedSetup → Prop}
    (hP : TunedSetup.Eventually P) (hQ : TunedSetup.Eventually Q) :
    TunedSetup.Eventually (fun D => P D ∧ Q D) := by
  unfold TunedSetup.Eventually at *
  filter_upwards [hP, hQ] with k hkP hkQ
  filter_upwards [hkP, hkQ] with b hbP hbQ
  intro hb ho
  filter_upwards [hbP hb ho, hbQ hb ho] with θ hθP hθQ
  intro Q hQ hr
  filter_upwards [hθP Q hQ hr, hθQ Q hQ hr] with C hCP hCQ
  exact hCP.and hCQ

private theorem eChain_stepDom (hDom : ChainDomination.Stmt) {b Q M : ℕ} [NeZero b] [NeZero Q]
    {mass g : ℝ} (hg : 0 < g) :
    let Ch := depthChain b Q M mass g
    ∀ e (he : e ≤ M) s, ∃ K : ℝ≥0∞, K < ⊤ ∧ Ch.stepLaw e he s ≤ K • Ch.extLaw e := by
  intro Ch e he s
  have he' : e + (0 + 1) ≤ M + 1 := Nat.succ_le_succ he
  have h := (hDom b Q M mass g hg e 0 he' s).2
  change ∃ K : ℝ≥0∞, K < ⊤ ∧ Ch.stepLawUp e (0 + 1) he' s ≤ K • Ch.extLaw e at h
  simpa only [ObservationChain.stepLawUp, Measure.bind_dirac, Nat.add_zero] using h

private theorem eChain_castField_cancel {N P : ℕ} (h : N = P) (z : TorusField N) :
    castField h.symm (castField h z) = z := by subst P; rfl

private theorem eChain_castSite_cancel {N P : ℕ} (h : N = P) (x : TorusSite N) :
    castSite h.symm (castSite h x) = x := by subst P; rfl

private theorem eChain_entry_bound {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (D : TunedSetup) {g : ℝ} (T : TunedFlow D g) {M : ℕ} :
    let Ch := depthChain D.b D.Q M (T.lam M) g
    ∀ (j : ℕ) (hj : j < M) (J : Ch.LinkFamily),
    (∀ (s : TorusField (Ch.extSide (j + 1 + 1)))
      (x : TorusSite (D.b * levelSide D.Q D.b M (j + 1)))
      (y : TorusSite (Ch.extSide (j + 1 + 1))) (z : TorusField (D.b * levelSide D.Q D.b M (j + 1))),
      |J (j + 1) s (castField (Ch.side_step j hj).symm z) (castSite (Ch.side_step j hj).symm x) y| ≤
        C * Real.exp (-c * torusDist x (scaleSite D.b y) / D.b)) →
    ∀ s z x y, |J (j + 1) s z x y| ≤ C := by
  intro Ch j hj J h s z x y
  let e : Ch.extSide (j + 1) = D.b * levelSide D.Q D.b M (j + 1) := Ch.side_step j hj
  have hb := h s (castSite e x) y (castField e z)
  change |J (j + 1) s (castField e.symm (castField e z))
    (castSite e.symm (castSite e x)) y| ≤ _ at hb
  rw [eChain_castField_cancel e z, eChain_castSite_cancel e x] at hb
  refine hb.trans ?_
  have hnon : 0 ≤ c * torusDist (castSite e x) (scaleSite D.b y) / D.b := by
    unfold torusDist
    positivity
  have hh : Real.exp (-c * torusDist (castSite e x) (scaleSite D.b y) / D.b) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    rw [neg_mul, neg_div]
    exact neg_nonpos.mpr hnon
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hh hC.le

private theorem eChain_induction (Ch : ObservationChain) (J : Ch.LinkFamily)
    (hstep : ∀ e (he : e ≤ Ch.M) (F : TorusField (Ch.extSide e) → ℂ)
      (G : TorusField (Ch.extSide e) → TorusSite (Ch.extSide e) → ℂ),
      IsWeakGrad (Ch.extLaw e) F G →
      let T (s : TorusField (Ch.extSide (e + 1))) := ∫ z, F z ∂Ch.stepLaw e he s
      let U (s : TorusField (Ch.extSide (e + 1))) (y : TorusSite (Ch.extSide (e + 1))) :=
        Ch.linkStepExt J e he (fun z (_ : Unit) x => G z x) s () y
      Differentiable ℝ T ∧ IsWeakGrad (Ch.extLaw (e + 1)) T U ∧ ∀ s y, classicalGrad T s y = U s y)
    (e : ℕ) (F : TorusField (Ch.extSide e) → ℂ)
    (G : TorusField (Ch.extSide e) → TorusSite (Ch.extSide e) → ℂ)
    (hFG : IsWeakGrad (Ch.extLaw e) F G) :
    ∀ d (h : e + (d + 1) ≤ Ch.M + 1),
      Differentiable ℝ (Ch.condExpUp e (d + 1) h F) ∧
      IsWeakGrad (Ch.extLaw (e + (d + 1))) (Ch.condExpUp e (d + 1) h F)
        (fun s y => Ch.linkUp J e (d + 1) h (fun z (_ : Unit) x => G z x) s () y) ∧
      ∀ s y, classicalGrad (Ch.condExpUp e (d + 1) h F) s y =
        Ch.linkUp J e (d + 1) h (fun z (_ : Unit) x => G z x) s () y := by
  intro d
  induction d with
  | zero =>
    intro h
    simpa only [ObservationChain.condExpUp, ObservationChain.linkUp, Nat.add_zero] using
      hstep e (by omega) F G hFG
  | succ d ih =>
    intro h
    have h' : e + (d + 1) ≤ Ch.M + 1 := by omega
    let F' := Ch.condExpUp e (d + 1) h' F
    let V := Ch.linkUp J e (d + 1) h' (fun z (_ : Unit) x => G z x)
    have hv (z : TorusField (Ch.extSide (e + (d + 1)))) (u : Unit) (x : TorusSite (Ch.extSide (e + (d + 1)))) :
        V z () x = V z u x := by cases u; rfl
    have he : (fun z (_ : Unit) x => V z () x) = V := funext fun z => funext fun u => funext fun x => hv z u x
    have hs := hstep (e + (d + 1)) (by omega) F' (fun z x => V z () x) (ih h').2.1
    change Differentiable ℝ (fun s => ∫ z, F' z ∂Ch.stepLaw (e + (d + 1)) (by omega) s) ∧
      IsWeakGrad (Ch.extLaw (e + (d + 1) + 1))
        (fun s => ∫ z, F' z ∂Ch.stepLaw (e + (d + 1)) (by omega) s)
        (fun s y => Ch.linkStepExt J (e + (d + 1)) (by omega) V s () y) ∧
      ∀ s y,
        classicalGrad (fun s => ∫ z, F' z ∂Ch.stepLaw (e + (d + 1)) (by omega) s) s y =
          Ch.linkStepExt J (e + (d + 1)) (by omega) V s () y
    rw [← he]
    exact hs

private theorem eChain_oneStep (hGrad : ConditionalExpectation.Gradient.Stmt)
    (hCov : HelfferSjostrand.Covariance.Stmt) (hDom : ChainDomination.Stmt)
    (hCons : ChainConsistency.Stmt) (hReg : SpinPotential.Regular.Stmt) (hFlow : FlowDomain.Stmt)
    (D : TunedSetup) {g : ℝ} (hg : 0 < g) (T : TunedFlow D g) {M : ℕ}
    (hmass : 0 < 64 + T.lam M) {K : ℝ} :
    let Ch := depthChain D.b D.Q M (T.lam M) g
    (∀ j (hj : j < M), HasBoundedHigherDerivs (Ch.stepEnergy j hj) ∧
      ∃ c > (0 : ℝ), ∀ s, HessianGE c (conditionalPotential D.b (Ch.stepEnergy j hj) s)) →
    ∀ (J : Ch.LinkFamily), Ch.IsLinkFamily J →
    (∀ j, j < M → ∀ s z x y, |J (j + 1) s z x y| ≤ K) →
    ∀ e (he : e ≤ Ch.M) (F : TorusField (Ch.extSide e) → ℂ)
      (G : TorusField (Ch.extSide e) → TorusSite (Ch.extSide e) → ℂ),
      IsWeakGrad (Ch.extLaw e) F G →
      let T (s : TorusField (Ch.extSide (e + 1))) := ∫ z, F z ∂Ch.stepLaw e he s
      let U (s : TorusField (Ch.extSide (e + 1))) (y : TorusSite (Ch.extSide (e + 1))) :=
        Ch.linkStepExt J e he (fun z (_ : Unit) x => G z x) s () y
      Differentiable ℝ T ∧ IsWeakGrad (Ch.extLaw (e + 1)) T U ∧ ∀ s y, classicalGrad T s y = U s y := by
  intro Ch hR J hJ hB e he F G hFG
  have hcont (j : ℕ) : Continuous (Ch.H j) := continuousFlowEnergy hFlow D.b D.Q M (T.lam M) g hg j
  have hκ := measurable_stepLaw Ch (fun j => (hcont j).measurable) e he
  have hm := bind_stepLaw Ch (fun j => (hcont j).measurable) e he
    (hCons D.b D.Q M (T.lam M) g hg e he)
  have hD (j : ℕ) (hj : j ≤ M) : HasGibbsDensity (Ch.H j) :=
    (hFlow D.b D.Q M (T.lam M) g hg).2.2.1 j hj
  have hdom := eChain_stepDom hDom (b := D.b) (Q := D.Q) (M := M) (mass := T.lam M) hg e he
  cases e with
  | zero =>
    exact spinStep hCov hReg hg hmass (hcont 0) (hD 0 (Nat.zero_le _)) hκ hm hdom hJ.1 hFG
  | succ j =>
    have hj : j < M := Nat.lt_of_succ_le he
    obtain ⟨hV, c, hc, hConv⟩ := hR j hj
    exact blockStep hGrad (Ch.side_step j hj) hV hc hConv (hcont (j + 1)) (hD (j + 1) he)
      (hJ.2 j hj) (hB j hj) hFG hκ hm hdom

/-- Iterate the conditional gradient formula on the tuned observation chain,
including the spin step and square-integrable distributional gradients. -/
public theorem conditionalChainRule_of (h1 : Phi44.ConditionalExpectation.Gradient.Stmt)
    (h2 : Phi44.HelfferSjostrand.Covariance.Stmt) (_h3 : Phi44.TransferMatrix.SmoothInParameters.Stmt)
    (h4 : Phi44.ChainDomination.Stmt) (h5 : Phi44.ChainConsistency.Stmt)
    (_h6 : Phi44.ReverseLinkDomain.Stmt) (h7 : Phi44.ConditionalLinkBounds.Stmt)
    (h8 : Phi44.MixtureCoercivity.Stmt) (h9 : Phi44.SpinPotential.Regular.Stmt)
    (h10 : Phi44.TunedMass.Stmt) (h11 : Phi44.FlowDomain.Stmt) : Phi44.ConditionalChainRule.Stmt := by
  obtain ⟨c, hc, hJ⟩ := h7
  have hh := eChain_setup_and (tunedStepRegular h8 h10) hJ
  unfold ConditionalChainRule.Stmt TunedSetup.Eventually at *
  filter_upwards [hh] with κ hh
  filter_upwards [hh] with b hh
  intro hb hodd
  filter_upwards [hh hb hodd] with θ hh
  intro Q hQ hratio
  filter_upwards [hh Q hQ hratio] with Cbar hh
  filter_upwards [hh] with K' hh
  obtain ⟨hR, C, hC, hJ⟩ := hh
  have hpos : ∀ᶠ g : ℝ in 𝓝[>] 0, 0 < g := self_mem_nhdsWithin
  filter_upwards [hR, hJ, hpos] with g hR hJ hg
  intro T M hM Ch J hFam e d he F G hFG
  obtain ⟨hmass, hreg⟩ := hR T M hM
  have hB (j : ℕ) (hj : j < M) : ∀ s z x y, |J (j + 1) s z x y| ≤ C := by
    have h := hJ T M hM j hj _ (hFam.2 j hj)
    exact eChain_entry_bound hc hC _ T j hj J (fun s x y z => (h s x x y y).1 z)
  exact eChain_induction Ch J
    (eChain_oneStep h1 h2 h4 h5 h9 h11 _ hg T hmass hreg J hFam hB) e F G hFG d he

end Phi44.Proofs
