module

public import SigmaModel.Statements.Stiff.Construction
public import SigmaModel.Statements.Grad.Step
public import SigmaModel.Defs.Gap.Split
public import SigmaModel.Proofs.Compact.Margins.Distance

/-!
# The conditional data of one step of the chain in the form of `GradStepProject.Stmt`
P2:L2440–2463, L3079–3088, L3493–3527.
-/

public section

open MeasureTheory
open scoped ENNReal ContDiff Matrix

namespace SigmaModel

open Compact Grad Hist Stiff Del Gap SigmaModel.Pred

/-- The conclusion of `ChainConditional.Stmt` for fixed rates, rules and history constants. -/
@[expose] def Gap.ConditionalAt (d : ℕ) (φ : ℝ → ℝ) (α vh Cmove : ℝ) (Pmove : ℕ)
    (cDrop cPath : ℝ) (s₀ : ℕ) (Ch ch b₀ : ℝ) : Prop :=
  ∀ t : Tests, t.Valid →
  ∀ (g : Grid), g.Legal → ∀ [LinearOrder g.TestLabel],
  ∀ (p : Hist.StepData g.X g.Y g.Y g.TestLabel (d+1)) (I : Incoming g (d+1))
    (S : Config g.Y (d+1) → Config g.X (d+1)) (A : Allocation g) (θ : ℝ),
    b₀ ≤ p.b → (t.τ^2)⁻¹ ≤ p.b →
    Hist.RuleProperties p Cmove Pmove cDrop cPath → Hist.RuleSmooth p Cmove Pmove →
    Hist.Incoming p Cmove Pmove α s₀ → (∀ j, (p.rules j).RotationEquivariant) →
    Hist.ObservationStep g p φ t I.U S θ A →
    Hist.CutoffGuards (R := g.coarse) (n := d+1) t →
  ∀ (c B a csp M' pow Cc ac : ℝ) (M Ader : ℕ → ℝ) (j : ℕ), 0 < c →
    StepRegular t.τ csp p.b M M' pow I.U I.K → IsQuadratic c B csp I.K →
    (g.A φ I.K).transpose = g.A φ I.K →
    (∀ f, c * (dirichlet f + (∑ x, f x^2) / (g.L : ℝ)^2) ≤ quadratic (g.A φ I.K) f) →
    (∀ x, ∑ y, |g.A φ I.K x y| * (siteDist x y : ℝ)^2 *
      Real.exp (a * siteDist x y / g.L) ≤ B) →
    g.A φ I.K * g.P φ I.K = (g.Q φ).transpose →
    g.PredictionBound φ I.K a B → (∀ x, ∑ Y, g.P φ I.K x Y = 1) →
    (∃ Sstar, CompactCentreEstimates g φ I p.b t.τ t.kpen t.δ t.σ Cc ac Ader j Sstar S) →
  ∃ W : ConditionalData g d,
    W.φ = φ ∧ W.tests = t ∧ W.b = p.b ∧ W.incoming = I ∧ W.centres = S ∧ W.Z = p.Z ∅ ∧
    W.Input c B a csp M' pow Cc ac Ch ch vh M Ader j

/-- One regularity constant for all orders up to eight. -/
theorem Gap.stepRegular_const {R n : ℕ} [NeZero R] {τ r b : ℝ} {M : ℕ → ℝ} {M' p M₀ : ℝ}
    {U : Config (Site R R) n → ℝ} {K : Matrix (Site R R) (Site R R) ℝ}
    (hM : ∀ m ≤ 8, M m ≤ M₀) (h : StepRegular τ r b M M' p U K) :
    StepRegular τ r b (fun _ => M₀) M' p U K := by
  refine ⟨h.1,h.2.1,h.2.2.1,fun m h1 h8 I v hv q hq => ?_⟩
  obtain ⟨a,c⟩ := h.2.2.2 m h1 h8 I v hv q hq
  exact ⟨a.trans (mul_le_mul_of_nonneg_right (hM _ (by omega)) (Real.exp_pos _).le),c⟩

/-- The fixed centres stay close to the predictions when τ is small against the constants of the
centre estimates. P2:L3083, L1029–1053. -/
theorem Gap.centre_guard {n : ℕ} {g : Grid} {φ : ℝ → ℝ} {I : Incoming g n} {b τ k δ σ Cc ac : ℝ}
    {Ader : ℕ → ℝ} {j : ℕ} {Sstar S : Config g.Y n → Config g.X n}
    (h : CompactCentreEstimates g φ I b τ k δ σ Cc ac Ader j Sstar S) (hCc : 0 < Cc) (hac : 0 < ac)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hsmall : Cc*(4*CompactMargins.expMass ac+(4*CompactMargins.expMass ac)^2)*τ < 1/64)
    (hσ : σ ≤ τ/128) {V : Config g.Y n} (hV : V ∈ chart τ) (x : g.X) :
    ‖(S V x : Amb n)-g.T φ I.K V x‖+2*σ < τ/32 := by
  have hm := CompactMargins.expMass_pos hac
  set m := 4*CompactMargins.expMass ac with hmdef
  have hmp : 0 < m := by positivity
  have hmaj : g.majorant ac V x ≤ m*τ := by
    calc _ ≤ ∑ e : Bond g.coarse, Real.exp (-ac * bondDistance (g.index x) e) * τ := by
          unfold Grid.majorant
          gcongr with e
          exact (hV e).le
      _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (CompactMargins.bond_exp_sum hac _) hτ.le
  have hmaj0 : 0 ≤ g.majorant ac V x := by
    unfold Grid.majorant chord
    positivity
  have hV4 : V ∈ chart (4*τ) := fun e => (hV e).trans_le (by linarith)
  have h1 := (h.2.2.2.2 V hV4 x).2.2
  have h2 : g.majorant ac V x^2 ≤ (m*τ)^2 := pow_le_pow_left₀ hmaj0 hmaj 2
  have h3 : τ^2*g.majorant ac V x ≤ τ^2*(m*τ) := mul_le_mul_of_nonneg_left hmaj (sq_nonneg _)
  have h4 : Cc*(τ^2*g.majorant ac V x+g.majorant ac V x^2) ≤ Cc*(τ^2*(m*τ)+(m*τ)^2) :=
    mul_le_mul_of_nonneg_left (add_le_add h3 h2) hCc.le
  have h5 : Cc*(τ^2*(m*τ)+(m*τ)^2) ≤ Cc*(m+m^2)*τ*τ := by
    have : τ^2*(m*τ) ≤ m*τ*τ := by nlinarith [mul_pos hmp (mul_pos hτ hτ)]
    calc _ ≤ Cc*(m*τ*τ+(m*τ)^2) := mul_le_mul_of_nonneg_left (add_le_add this le_rfl) hCc.le
      _ = _ := by ring
  have h6 : Cc*(m+m^2)*τ*τ < 1/64*τ := mul_lt_mul_of_pos_right hsmall hτ
  linarith

/-- The conditional data of a step. -/
@[expose] noncomputable def Gap.stepData {d L : ℕ} (r : Del.Rules (d+1) L) {H β : ℝ} {R : ℕ}
    {hs : (r.schedule H β R).Valid} (D : Chain (r.schedule H β R) hs)
    (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2))
    (penCut : PassProfile (2*r.t.σ^2) (4*r.t.σ^2)) (wallCut : PassProfile 1 2)
    (i : Fin (r.schedule H β R).J) :
    ConditionalData ((r.schedule H β R).grid hs false i) d :=
  letI := (D.steps false i).order
  ⟨r.φ,r.t,D.b i.val,D.incoming false i,(D.laws false).centres i,(D.steps false i).data.Z ∅,
    trunc,radial,penCut,wallCut⟩

/-- The hypotheses of `GradStepProject.Stmt` on every step of the chain. -/
theorem Gap.stepData_input {d L : ℕ} {r : Del.Rules (d+1) L} {a H β : ℝ} {R : ℕ}
    {hs : (r.schedule H β R).Valid} {D : Chain (r.schedule H β R) hs} (hr : r.Valid)
    (hin : (calRules r a).ChainInput D) (hD : r.ChainValid D) {vh Ch ch b₀ M₀ : ℝ}
    (hcc : Gap.ConditionalAt d r.φ r.α vh r.Cmove r.Pmove r.cDrop r.cPath r.s₀ Ch ch b₀)
    (hb : b₀ ≤ H) (hτH : (r.t.τ^2)⁻¹ ≤ H) (hM : ∀ m ≤ 8, r.M m ≤ M₀)
    (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2))
    (penCut : PassProfile (2*r.t.σ^2) (4*r.t.σ^2)) (wallCut : PassProfile 1 2)
    (i : Fin (r.schedule H β R).J) :
    letI := (D.steps false i).order
    let W := stepData r D trunc radial penCut wallCut i
    W.Input r.c r.B r.aPred r.csp r.M' r.power r.Cc r.ac Ch ch vh (fun _ => M₀) r.Ader r.j ∧
    GradObservationInput W (D.steps false i).data ((r.schedule H β R).trialRatio D.b i)
      (D.allocation false i) r.Cmove r.α r.cDrop r.cPath r.Pmove r.s₀ := by
  let := (D.steps false i).order
  intro W
  have hφ := hr.2.2.2.1
  have ht := hr.2.2.2.2.1
  have hτ : 0 < r.t.τ := ht.2.2.2.2.1
  have hc : 0 < r.c := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hhist,hlev,hobs,hclk,hgu,-,hst,-,-⟩ := hD
  obtain ⟨rp,rs,hstep,hall,hpb,hZ⟩ := (hhist false).2.2.1 i
  have hbH : H ≤ D.b i.val := hclk.2.2.1 i.val i.isLt.le
  have hHist : Hist.Incoming (D.steps false i).data r.Cmove r.Pmove r.α r.s₀ := (hst i).2.1
  have hrot : ∀ j, ((D.steps false i).data.rules j).RotationEquivariant :=
    hin.2.2.2.2.2.2.2.2.2.2.1.2.1 false i
  obtain ⟨hleg,hquad,hell,hmom,hAP,hpred,hrow,-,hcen,-⟩ := hobs false i
  have hreg := ((hlev i.castSucc).1 false).1
  have hA : (((r.schedule H β R).grid hs false i).A r.φ (D.incoming false i).K).transpose =
      ((r.schedule H β R).grid hs false i).A r.φ (D.incoming false i).K := by
    unfold Grid.A
    rw [Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_transpose,hquad.1]
  obtain ⟨⟨φ',t',b',I',S',Z',q1,q2,q3,q4⟩,e1,e2,e3,e4,e5,e6,hW⟩ := hcc r.t ht _ hleg
    (D.steps false i).data (D.incoming false i) ((D.laws false).centres i) (D.allocation false i) _
    (by rw [hpb]; exact hb.trans hbH) (by rw [hpb]; exact hτH.trans hbH) rp rs hHist hrot hstep
    (hgu false i.succ).1
    r.c r.B r.aPred r.csp r.M' r.power r.Cc r.ac r.M r.Ader r.j hc (by rw [hpb]; exact hreg) hquad
    hA
    hell hmom hAP hpred hrow (by rw [hpb]; exact hcen)
  dsimp only at e1 e2 e3 e4 e5 e6
  subst e1 e2 e4 e5 e6
  rw [hpb] at e3
  subst e3
  have hts := (hhist false).1.1.2.2.2 i.val i.isLt
  refine ⟨?_,hleg,hφ,hts.1,hts.2,hpb.symm,rfl,(hgu false i.castSucc).1,(hgu false i.succ).1,rp,rs,
    hHist,hall,hstep,?_⟩
  · obtain ⟨w1,w2,w3,w4,w5,w6,w7,w8,w9⟩ := hW
    exact ⟨w1,w2,w3,w4,w5,stepRegular_const hM w6,w7,w8,w9⟩
  · obtain ⟨Sstar,hcen⟩ := hcen
    refine contDiffOn_pi.mpr fun x => ?_
    refine ((hcen.2.1.2.2 x).mono ?_).congr fun v hv => ?_
    · rintro v ⟨h0,hv⟩
      exact ⟨h0,fun e => (hv e).trans_le (by change 2*r.t.τ ≤ 4*r.t.τ; linarith)⟩
    · obtain ⟨h0,-⟩ := hv
      unfold normalizedExtension
      split_ifs
      · rfl
      · contradiction

end SigmaModel
