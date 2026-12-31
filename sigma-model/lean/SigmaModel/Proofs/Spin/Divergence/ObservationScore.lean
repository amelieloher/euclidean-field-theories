module

public import SigmaModel.Proofs.Spin.Smoothing.Patch
public import SigmaModel.Proofs.Loc.Score.Transition
public import SigmaModel.Proofs.Loc.ActionDerivative.Ambient
public import SigmaModel.Proofs.Obs.Law.BlockKernel

/-!
# Observation scores in matched full blocks

L3364–L3367. A fine-site rotation differentiates only the observation
cost at its own parent, and the full-block lift preserves this score.
-/

public section

namespace SigmaModel.SpinDivergence

open Bg ObsEnergy SpinSmoothing

noncomputable section

variable {G H : Type} [Fintype G] [Fintype H] [AddCommGroup G] [AddCommGroup H]
variable {n : ℕ}

def blockEmbedding (g : StepGrid) (T : Periods G) (U : Periods H)
    (hg : g.IsLawful) (hc : T.IsCoarse g U) (Y : H) : g.block ↪ G :=
  ⟨fun k => T.siteOf g U Y k, fun k l h => by
    have he : (Y,k) = (Y,l) := (blockSiteEquiv hg hc).injective
      (by simpa only [blockSiteEquiv_apply] using h)
    exact congrArg Prod.snd he⟩

def localBlockAction (g : StepGrid) (b : ℝ) (v : Amb n) (q : g.block → Amb n) : ℝ :=
  -Real.log (g.blockKernel b (fun k => if hk : k ∈ g.block then q ⟨k,hk⟩ else 0) v)

theorem local_block_action_smooth (g : StepGrid) (b : ℝ) (v : Amb n) (A : ℕ → ℝ)
    (hn : 2 ≤ n) (hg : g.IsRegular A) (hb : 0 < b) :
    ContDiff ℝ (⊤ : ENat) (localBlockAction g b v) := by
  classical
  unfold localBlockAction
  have hs := (BlockKernel.proof n g A b hn hg hb).1.comp
    (contDiff_id.prodMk (contDiff_const (c := v)))
  exact (hs.log fun q => (LocDerivative.blockKernel_pos (by omega : 0 < n)
    hg b (fun k => if hk : k ∈ g.block then q ⟨k,hk⟩ else 0) v).ne').neg

def observationAction (g : StepGrid) (b : ℝ) (T : Periods G) (U : Periods H)
    (hg : g.IsLawful) (hc : T.IsCoarse g U) (V : Config H n) (p : G → Amb n) : ℝ :=
  ∑ Y : H, localBlockAction g b (V Y) (patchRestriction (blockEmbedding g T U hg hc Y) p)

theorem observation_smooth (g : StepGrid) (b : ℝ) (T : Periods G) (U : Periods H)
    (A : ℕ → ℝ) (hn : 2 ≤ n) (hg : g.IsRegular A) (hb : 0 < b)
    (hc : T.IsCoarse g U) (V : Config H n) :
    ContDiff ℝ (⊤ : ENat) (observationAction g b T U hg.lawful hc V) := by
  unfold observationAction
  apply ContDiff.sum
  intro Y _
  let L := patchRestriction (n := n) (blockEmbedding g T U hg.lawful hc Y)
  exact (local_block_action_smooth g b (V Y : Amb n) A hn hg hb).comp L.contDiff

theorem observation_trace (X : TorusChain) (i : ℕ) (g : StepGrid) (b : ℝ)
    (A : ℕ → ℝ) (hn : 0 < n) (hg : g.IsRegular A)
    (hc : (X.per i).IsCoarse g (X.per (i+1))) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i+1)) n) :
    observationAction g b (X.per i) (X.per (i+1)) hg.lawful hc V (ambientConfig q) =
      -Real.log (X.locTransition (fun _ => g) (fun _ => b) i q V) := by
  classical
  unfold observationAction TorusChain.locTransition
  rw [Real.log_prod (fun Y _ => (LocDerivative.blockKernel_pos hn hg b _ _).ne'),
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro Y _
  unfold localBlockAction
  apply congrArg (fun s : ℝ => -Real.log s)
  apply LocDerivative.blockKernel_congr
  intro k hk
  simp only [dite_eq_left hk]
  rfl

theorem observation_score_at (g : StepGrid) (b : ℝ) (T : Periods G) (U : Periods H)
    [DecidableEq G] (A : ℕ → ℝ) (hn : 2 ≤ n) (hg : g.IsRegular A) (hb : 0 < b)
    (hc : T.IsCoarse g U) (V : Config H n) (p : G → Amb n)
    (Y : H) (k : g.block) (R : Amb n →L[ℝ] Amb n) :
    rotDeriv (T.siteOf g U Y k) R (observationAction g b T U hg.lawful hc V) p =
      rotDeriv k R (localBlockAction g b (V Y))
        (fun l => p (T.siteOf g U Y l)) := by
  classical
  let e := blockEmbedding g T U hg.lawful hc
  let F := fun Z : H => localBlockAction g b (V Z : Amb n)
  let x := T.siteOf g U Y k
  have hF (Z : H) : Differentiable ℝ (F Z) :=
    (local_block_action_smooth g b (V Z : Amb n) A hn hg hb).differentiable (by simp)
  unfold observationAction
  change rotDeriv x R (fun p => ∑ Z, (F Z ∘ patchRestriction (e Z)) p) p = _
  rw [rotDeriv, fderiv_fun_sum (fun Z _ =>
    ((hF Z).comp (patchRestriction (e Z)).differentiable).differentiableAt), _root_.sum_apply]
  change (∑ Z, rotDeriv x R (F Z ∘ patchRestriction (e Z)) p) = _
  rw [Finset.sum_eq_single Y]
  · exact rotDeriv_restrict_hit (e Y) k R (F Y) p (hF Y).differentiableAt
  · intro Z _ hne
    apply rotDeriv_restrict_miss (e Z) x R (F Z) p (hF Z).differentiableAt
    rintro ⟨l,hl⟩
    have he : (Z,l) = (Y,k) := (blockSiteEquiv hg.lawful hc).injective
      (by rw [blockSiteEquiv_apply, blockSiteEquiv_apply]; exact hl)
    exact hne (congrArg Prod.fst he)
  · simp

end

end SigmaModel.SpinDivergence
