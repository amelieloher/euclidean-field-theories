module

public import SigmaModel.Proofs.Gap.GradStepData
public import SigmaModel.Statements.Cal.Pinned
public import SigmaModel.Defs.Grad.Lift

/-!
# Conditional data of the reference step for CalCancelContraction
P2:L2440–2463, P2:L4850–4854 and P2:L4944–4947.
-/

public section

open scoped Matrix

namespace SigmaModel.CalCancelContraction

open Compact Stiff Cal SigmaModel.Pred

/-- The conditional data supplied by the chain are the literal residual law used in the
recursion. The statement uses the `d+1` notation of the Euclidean readout. -/
theorem reference_step_data {d L R mesh : ℕ} {H β D₀ : ℝ}
    (r : Rules) (hr : r.Valid)
    {hs : (Schedule.mk (d+1) L H β D₀ R mesh).Valid}
    (D : Chain (Schedule.mk (d+1) L H β D₀ R mesh) hs) (hD : r.ChainInput D)
    {vh Ch ch b₀ M₀ : ℝ}
    (hcc : Gap.ConditionalAt d r.φ r.α vh r.Cmove r.Pmove r.cDrop r.cPath r.s₀ Ch ch b₀)
    (hb : b₀ ≤ H) (hτH : (r.t.τ^2)⁻¹ ≤ H) (hM : ∀ m ≤ 8, r.M m ≤ M₀)
    (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2))
    (penCut : PassProfile (2*r.t.σ^2) (4*r.t.σ^2)) (wallCut : PassProfile 1 2)
    (i : Fin (Schedule.mk (d+1) L H β D₀ R mesh).J) :
    let s := Schedule.mk (d+1) L H β D₀ R mesh
    ∃ W : ConditionalData (s.grid hs true i) d,
      W.φ = r.φ ∧ W.tests = r.t ∧ W.b = D.b i.val ∧ W.incoming = D.incoming true i ∧
      W.centres = (D.laws true).centres i ∧ W.Z = (D.laws true).Zstep i ∧
      W.trunc = trunc ∧ W.radial = radial ∧ W.wallCut = wallCut ∧ HEq W.penCut penCut ∧
      W.Input r.c r.B r.aPred r.csp r.M' r.p r.Cc r.ac Ch ch vh (fun _ => M₀) r.Ader r.j ∧
      ∀ V, Grad.compactResidual W V = residual D r i V := by
  let := (D.steps true i).order
  intro s
  obtain ⟨_, _, _, _, _, _, hhist, hlev, hobs, hclk, _, hguard, ⟨radius, hst⟩⟩ := hD
  obtain ⟨_, _, _, hφ, ht, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc, _⟩ := hr
  obtain ⟨rp, rs, hstep, _, hpb, hZ⟩ := (hhist true).2.2.1 i
  have hbH : H ≤ D.b i.val := hclk.2.2.1 i.val i.isLt.le
  have hst' := (hst true).2.1 i
  obtain ⟨hleg, hquad, hell, hmom, hAP, hpred, hrow, _, hcen, _⟩ := hobs true i
  have hreg := ((hlev i.castSucc).1 true).1
  have hA : ((s.grid hs true i).A r.φ (D.incoming true i).K).transpose =
      (s.grid hs true i).A r.φ (D.incoming true i).K := by
    unfold Grid.A
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, hquad.1]
  obtain ⟨⟨φ', t', b', I', S', Z', _, _, _, _⟩, e1, e2, e3, e4, e5, e6, hW⟩ :=
    hcc r.t ht _ hleg (D.steps true i).data (D.incoming true i)
      ((D.laws true).centres i) (D.allocation true i) _
      (by rw [hpb]; exact hb.trans hbH) (by rw [hpb]; exact hτH.trans hbH)
      rp rs hst'.incoming hst'.rotation hstep (hguard true i.succ).1
      r.c r.B r.aPred r.csp r.M' r.p r.Cc r.ac r.M r.Ader r.j hc
      (by rw [hpb]; exact hreg) hquad hA hell hmom hAP hpred hrow (by rw [hpb]; exact hcen)
  dsimp only at e1 e2 e3 e4 e5 e6
  subst φ' t' I' S' Z'
  rw [hpb] at e3
  subst b'
  let W : ConditionalData (s.grid hs true i) d :=
    ⟨r.φ, r.t, D.b i.val, D.incoming true i, (D.laws true).centres i,
      (D.laws true).Zstep i, trunc, radial, penCut, wallCut⟩
  refine ⟨W, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, HEq.rfl, ?_, fun _ => rfl⟩
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9⟩ := hW
  refine ⟨w1, w2, w3, w4, w5, Gap.stepRegular_const hM w6, w7, w8, ?_⟩
  simpa only [ConditionalData.HistoryControl, ConditionalData.HistoryDomain, W, hZ] using w9

end SigmaModel.CalCancelContraction
