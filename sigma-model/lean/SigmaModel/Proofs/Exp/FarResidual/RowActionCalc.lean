module

public import SigmaModel.Proofs.Exp.FarResidual.FullKernels
public import SigmaModel.Proofs.Exp.FarResidual.LinearAffine
import SigmaModel.Proofs.Obs.Energy.BlockSites
import SigmaModel.Proofs.Lift.FlatScore.BlockMean

/-!
# Kernel actions of gradient rows (FarResidual, L1386–L1389)
-/

public section

namespace SigmaModel.FarResidual

open ObsFold
open scoped Matrix

variable {G : Type} [AddCommGroup G] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]

omit [CompleteSpace E] in
theorem grad_action (T : Periods G) (e : EdgeOf G) (v : G → E) :
    rowAction (gradKer T.step) v e = vectorDiff T v e := by
  classical
  have h (a : G) : Summable (fun x => (if x = a then (1 : ℝ) else 0) • v x) :=
    summable_of_ne_finset_zero (s := {a}) fun x hx => by simp_all
  unfold rowAction gradKer vectorDiff Periods.tip
  simp only [sub_smul]
  rw [(h (e.1 + T.step e.2)).tsum_sub (h e.1)]
  have he (a : G) : (∑' x, (if x = a then (1 : ℝ) else 0) • v x) = v a := by
    rw [tsum_eq_single a]
    · simp
    · intro x hx
      simp [hx]
  rw [he, he]

@[expose] noncomputable def rowValue (T : Periods G) (c : ℝ) (root : EdgeOf G → EdgeOf G → ℝ)
    (v : G → E) (r : RowOf G) : E :=
  if r.1 = 0 then √c • vectorDiff T v r.2 else rowAction root (vectorDiff T v) r.2

theorem rowValue_eq (T : Periods G) (c : ℝ) {root : EdgeOf G → EdgeOf G → ℝ}
    (hroot : AbsBound root) {v : G → E} {B : ℝ} (hv : ∀ x, ‖v x‖ ≤ B) (r : RowOf G) :
    rowAction (rowKer T.step c root) v r = rowValue T c root v r := by
  classical
  by_cases hr : r.1 = 0
  · unfold rowValue rowAction
    simp only [rowKer, hr, ite_true, mul_smul]
    rw [(rowAction_summable (grad_abs_on T) hv r.2).of_norm.tsum_const_smul]
    exact congrArg (√c • ·) (grad_action T r.2 v)
  · simp only [rowValue, hr, ite_false]
    have he : rowAction (rowKer T.step c root) v r =
        rowAction (kerMul root (gradKer T.step)) v r.2 := by
      unfold rowAction
      exact tsum_congr fun x => by simp [rowKer, hr]
    rw [he, ← rowAction_comp hroot (grad_abs_on T) hv]
    congr 1
    funext e
    exact grad_action T e v

omit [CompleteSpace E] in
theorem regional_grad_action (T : Periods G) (S : Finset G) (v : G → E)
    (e : EdgeOf G) (he : e.1 ∈ S) (ht : T.tip e ∈ S) :
    ∑ x ∈ S, gradKer T.step e x • v x = vectorDiff T v e := by
  classical
  rw [← grad_action T e v]
  unfold rowAction
  symm
  apply tsum_eq_sum
  intro x hx
  have h1 : x ≠ e.1 := fun h => hx (h ▸ he)
  have h2 : x ≠ T.tip e := fun h => hx (h ▸ ht)
  simp [gradKer, h1, show x ≠ e.1 + T.step e.2 from h2]

omit [CompleteSpace E] in
/-- The regional row operator may be evaluated by its fine gradients if all its
nonzero root entries and their endpoints are retained. -/
theorem regional_rowValue (T : Periods G) (c : ℝ) (root : EdgeOf G → EdgeOf G → ℝ)
    (S : Finset G) (B : Finset (EdgeOf G)) (v : G → E) (r : RowOf G)
    (he : r.1 = 0 → r.2.1 ∈ S ∧ T.tip r.2 ∈ S)
    (hf : ∀ f, root r.2 f ≠ 0 → f ∈ B ∧ f.1 ∈ S ∧ T.tip f ∈ S) :
    (∑ x ∈ S, rowKer T.step c root r x • v x) =
      if r.1 = 0 then √c • vectorDiff T v r.2
      else ∑ f ∈ B, root r.2 f • vectorDiff T v f := by
  classical
  by_cases hr : r.1 = 0
  · simp only [rowKer, hr, ite_true, mul_smul, ← Finset.smul_sum]
    rw [regional_grad_action T S v r.2 (he hr).1 (he hr).2]
  · simp only [rowKer, hr, ite_false]
    have h (x : G) : kerMul root (gradKer T.step) r.2 x =
        ∑ f ∈ B, root r.2 f * gradKer T.step f x := by
      unfold kerMul
      apply tsum_eq_sum
      intro f hB
      have hz : root r.2 f = 0 := by
        by_contra hn
        exact hB (hf f hn).1
      simp [hz]
    simp only [h, Finset.sum_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    rw [show (∑ x ∈ S, (root r.2 f * gradKer T.step f x) • v x) =
      root r.2 f • ∑ x ∈ S, gradKer T.step f x • v x by
        rw [Finset.smul_sum]
        simp only [mul_smul]]
    by_cases hne : root r.2 f = 0
    · simp [hne]
    · rw [regional_grad_action T S v f (hf f hne).2.1 (hf f hne).2.2]

theorem avg_action_parent {G' : Type} [AddCommGroup G'] {g : StepGrid}
    {T : Periods G} {T' : Periods G'} {Ag : ℕ → ℝ} (hg : g.IsRegular Ag)
    (hc : T.IsCoarse g T') (v : G' → E) {B : ℝ} (hv : ∀ Y, ‖v Y‖ ≤ B)
    (havg : AbsBound (foldKernel T'.lift T.proj g.avg)) (Y : G') :
    rowAction (foldKernel T'.lift T.proj g.avg) (fun x => v (T.blockOf g T' x)) Y = v Y := by
  classical
  let e := ObsEnergy.blockSiteEquiv hg.lawful hc
  have h := (rowAction_summable havg (fun x => hv (T.blockOf g T' x)) Y).of_norm
  have hs := h.comp_injective e.injective
  unfold rowAction
  rw [← e.tsum_eq _]
  change (∑' q : G' × g.block, ((fun j => foldKernel T'.lift T.proj g.avg Y j •
    v (T.blockOf g T' j)) ∘ e) q) = v Y
  rw [hs.tsum_prod]
  simp only [Function.comp_apply]
  have he (Z : G') (k : g.block) :
      foldKernel T'.lift T.proj g.avg Y (e (Z,k)) • v (T.blockOf g T' (e (Z,k))) =
        (if Z = Y then g.weight k else 0) • v Z := by
    rw [ObsEnergy.avg_at_site hg.lawful hc Y Z k]
    have hh := ObsEnergy.blockSiteEquiv_apply hg.lawful hc (Z,k)
    rw [hh, LiftFlatScore.blockOf_siteOf hg.lawful T T' hc Z k.property]
  simp only [he, tsum_fintype]
  rw [tsum_eq_single Y]
  · simp only [ite_true, ← Finset.sum_smul, ObsEnergy.grid_weight_sum hg, one_smul]
  · intro Z hZ
    simp [hZ]

end SigmaModel.FarResidual
