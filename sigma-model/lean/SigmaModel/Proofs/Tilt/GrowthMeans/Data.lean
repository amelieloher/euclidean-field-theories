module

public import SigmaModel.Statements.Stiff.Construction
public import SigmaModel.Statements.Stiff.Inverse
public import SigmaModel.Statements.Grad.Lift
public import SigmaModel.Statements.Cal.Pinned
public import SigmaModel.Proofs.Cal.ReverseMGF.Facts
public import SigmaModel.Proofs.Hist.Normalisation.Proof

/-!
# The conditional data of one step of the reference chain, P2:L2440–2463

The data of the step `i` at one coarse field of the closed support, with the facts about the
residual law which the estimate uses.
-/

public section

noncomputable section

namespace SigmaModel.TiltGrowthMeans

open MeasureTheory Compact Stiff Grad Cal Hist _root_.SigmaModel.Pred

variable {d : ℕ}

/-- The conclusion of `ChainConditional` for fixed rules constants. -/
@[expose] def DataBuilder (d : ℕ) (φ : ℝ → ℝ) (α vh Cmove : ℝ) (Pmove : ℕ)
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

/-- What is known about the data `W` of one step at one coarse field. -/
structure DataFacts {g : Grid} (W : ConditionalData g d) (V : Config g.Y (d+1))
    (ν : Measure (Config g.X (d+1))) (r : Rules) (K : Matrix g.X g.X ℝ) (b M0 vh Ch ch : ℝ) :
    Prop where
  phi : W.φ = r.φ
  tests : W.tests = r.t
  strength : W.b = b
  kernel : W.incoming.K = K
  input : W.Input r.c r.B r.aPred r.csp r.M' r.p r.Cc r.ac Ch ch vh (fun _ => M0) r.Ader r.j
  positive : 0 < g.regularFactor W.φ W.tests W.b W.incoming.U W.centres W.Z V
  law : compactResidual W V = ν
  prob : IsProbabilityMeasure ν
  chart : ∀ᵐ q ∂ν, q ∈ chart r.t.τ
  covariance : ∀ x y, |g.C W.φ W.incoming.K x y| ≤ r.B * (g.L : ℝ)^2

/-- The data of the step `i` of a chain at a coarse field of the closed support. -/
theorem exists_data {sL : ℕ} {sH sβ sD₀ : ℝ} {sR smesh : ℕ}
    {hs : (⟨d+1, sL, sH, sβ, sD₀, sR, smesh⟩ : Schedule).Valid}
    (hd : 2 ≤ d) (D : Chain _ hs) (r : Rules) (hr : r.Valid) (hD : r.ChainInput D)
    {vh Ch ch b₀ M0 : ℝ}
    (Hch : DataBuilder d r.φ r.α vh r.Cmove r.Pmove r.cDrop r.cPath r.s₀ Ch ch b₀)
    (hc : 0 < r.c) (haP : 0 < r.aPred) (hM : ∀ m ≤ 8, r.M (max 4 m) ≤ M0)
    (i : Fin (⟨d+1, sL, sH, sβ, sD₀, sR, smesh⟩ : Schedule).J)
    (hb : b₀ ≤ D.b i.val) (hbτ : (r.t.τ^2)⁻¹ ≤ D.b i.val)
    (V : Config (Schedule.grid _ hs true i).Y (d+1)) (hV : V ∈ levelSupport D r.t true i.succ)
    (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2))
    (penCut : PassProfile (2*r.t.σ^2) (4*r.t.σ^2)) (wallCut : PassProfile 1 2) :
    (Schedule.grid _ hs true i).Legal ∧ (Schedule.grid _ hs true i).L = r.L ∧
    V ∈ chart r.t.τ ∧
    (Schedule.grid _ hs true i).PredictionBound r.φ (D.incoming true i).K r.aPred r.B ∧
    (∀ x, ∑ Y, (Schedule.grid _ hs true i).P r.φ (D.incoming true i).K x Y = 1) ∧
    DataFacts (g := Schedule.grid _ hs true i)
      ⟨r.φ, r.t, D.b i.val, D.incoming true i, (D.laws true).centres i,
        (D.laws true).Zstep i, trunc, radial, penCut, wallCut⟩
      V (Cal.residual D r i V) r (D.incoming true i).K (D.b i.val) M0 vh Ch ch := by
  have htv : r.t.Valid := hr.2.2.2.2.1
  have hσ0 : 0 < r.t.σ := htv.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, hsL, -, -, -, -, hhist, hlev, hobs, -, -, hguard, ⟨radius, hinp⟩⟩ := id hD
  obtain ⟨heq, -, hsteps, -⟩ := hhist true
  obtain ⟨hprop, hsm, hstep, -, hpb, hZ⟩ := hsteps i
  obtain ⟨hleg, hquadI, hlower, hrow, hAP, hPB, hP1, hCbound, hcentres, -⟩ := hobs true i
  have hVτ := CalReverseMGF.levelSupport_subset_chart i.succ (hguard true i.succ).1 hV
  obtain ⟨g, hg⟩ : ∃ g : Grid, g = Schedule.grid _ hs true i := ⟨_, rfl⟩
  have hgL : g.L = r.L := by rw [hg]; exact hsL
  subst g
  let := (D.steps true i).order
  change Config (Schedule.grid _ hs true i).Y (d+1) at V
  have hreg : Pred.StepRegular r.t.τ r.csp (D.steps true i).data.b (fun _ => M0) r.M' r.p
      (D.incoming true i).U (D.incoming true i).K := by
    have h := ((hlev i.castSucc).1 true).1
    rw [hpb]
    refine ⟨h.1, h.2.1, h.2.2.1, fun m h1 h8 J v hvn q hq => ?_⟩
    obtain ⟨ha, hdj⟩ := h.2.2.2 m h1 h8 J v hvn q hq
    exact ⟨ha.trans (mul_le_mul_of_nonneg_right (hM m h8) (Real.exp_nonneg _)), hdj⟩
  have hsym : ((Schedule.grid _ hs true i).A r.φ (D.incoming true i).K).transpose =
      (Schedule.grid _ hs true i).A r.φ (D.incoming true i).K := by
    have hK : (D.incoming true i).K.transpose = (D.incoming true i).K := hquadI.1
    rw [Grid.A, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, hK]
  obtain ⟨W, hWφ, hWt, hWb, hWI, hWS, hWZ, hWin⟩ :=
    Hch r.t htv _ hleg (D.steps true i).data (D.incoming true i) ((D.laws true).centres i)
      (D.allocation true i) (Schedule.trialRatio D.b i) (hpb.symm ▸ hb)
      (by rw [hpb]; exact hbτ) hprop hsm
      ((hinp true).2.1 i).incoming ((hinp true).2.1 i).rotation hstep (hguard true i.succ).1
      r.c r.B r.aPred r.csp r.M' r.p r.Cc r.ac (fun _ => M0) r.Ader r.j
      hc hreg hquadI hsym hlower hrow hAP hPB hP1 (by rw [hpb]; exact hcentres)
  -- the residual law
  have hfac : 0 < (Schedule.grid _ hs true i).regularFactor r.φ r.t (D.b i.val)
      ((D.laws true).U i.castSucc) ((D.laws true).centres i) ((D.laws true).Zstep i) V :=
    (heq.2.2 i V hVτ).1
  have hnormal := HistoryNormalisation.proof (d+1) (by omega) r.Cmove r.Pmove r.cDrop r.cPath
    hprop.positive.1 hprop.positive.2.2.1 hprop.positive.2.2.2 _ hleg.1
    _ _ _ _ hprop hsm ∅ MeasurableSet.empty
  have hZ1 : ∀ q ∈ chart r.t.τ, 0 ≤ (D.laws true).Zstep i (q, V) := fun q hq => by
    rw [hZ]
    have h := (hnormal.2.2.2.2.2 (q, V) (by rw [hstep.2.2.2.1]; exact hq)).2.1
    exact zero_le_one.trans h
  obtain ⟨hνp, hνc, -⟩ := CalReverseMGF.residual_facts (r := r) i V hfac hZ1 hσ0
  obtain ⟨φW, testsW, bW, incW, cenW, ZW, trW, raW, pcW, wcW⟩ := W
  dsimp only at hWφ hWt hWb hWI hWS hWZ
  subst φW testsW bW incW cenW ZW
  refine ⟨hleg, hgL, hVτ, hPB, hP1, ⟨rfl, rfl, rfl, rfl, ?_, hfac, rfl, hνp, hνc, ?_⟩⟩
  · rw [← hpb, hZ]
    exact hWin
  · intro x y
    refine (hCbound x y).trans ?_
    refine mul_le_of_le_one_right (mul_nonneg ?_ (sq_nonneg _)) ?_
    · have h0 := (hCbound x x)
      have h1 : siteDist x x = 0 := by simp [siteDist]
      rw [h1, Nat.cast_zero, mul_zero, zero_div, Real.exp_zero, mul_one] at h0
      have h2 : (0 : ℝ) < ((Schedule.grid _ hs true i).L : ℝ)^2 := by
        have h3 := hleg.2.1
        positivity
      exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h0) h2
    · refine Real.exp_le_one_iff.mpr ?_
      refine div_nonpos_of_nonpos_of_nonneg ?_ (Nat.cast_nonneg _)
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr haP.le) (Nat.cast_nonneg _)

end SigmaModel.TiltGrowthMeans
