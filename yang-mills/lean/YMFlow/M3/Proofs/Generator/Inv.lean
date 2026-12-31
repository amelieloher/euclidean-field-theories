module

public import YMFlow.M3.Proofs.Generator.KExp
public import YMFlow.M3.Proofs.Generator.Rep
public import YMFlow.Lib.Resolvent.XQ1

/-!
# l.generator, helper: the symmetry of the inversion under products, sums, adjoints and transport frames
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.M3 YMFlow.Lib.Taylor

variable {N : ℕ} {S S' S'' : Type}

/-- The inversion of the labels is an involution which changes the sign of the positions. -/
structure IOk (dS : SiteData S) : Prop where
  pos : ∀ s, dS.pos (dS.inv s) = -dS.pos s
  inv : ∀ s, dS.inv (dS.inv s) = s
  sq : ∀ s, dS.invSign s * dS.invSign s = 1

theorem iok_link : IOk linkSites where
  pos e := funext fun a => midpt_linkInv e a
  inv := YMFlow.Lib.Resolvent.linkInv_linkInv
  sq _ := by norm_num [linkSites]

theorem iok_pt : IOk ptSites where
  pos x := funext fun a => by simp [ptSites, ptR]
  inv x := neg_neg x
  sq _ := by norm_num [ptSites]

theorem iok_sites (b : ℕ) : ∀ κ : JSpace, IOk (κ.sites b)
  | .joint => {
      pos := fun e => by
        rcases e with e | e
        · show (b : ℝ)⁻¹ • midpt (linkSites.inv e) = -((b : ℝ)⁻¹ • midpt e)
          rw [← smul_neg]; exact congrArg _ (iok_link.pos e)
        · exact iok_link.pos e
      inv := fun e => by
        rcases e with e | e
        · exact congrArg Sum.inl (iok_link.inv e)
        · exact congrArg Sum.inr (iok_link.inv e)
      sq := fun _ => by norm_num [JSpace.sites, jointLinkSites] }
  | .fineL => {
      pos := fun e => by
        show (b : ℝ)⁻¹ • midpt (linkSites.inv e) = -((b : ℝ)⁻¹ • midpt e)
        rw [← smul_neg]; exact congrArg _ (iok_link.pos e)
      inv := iok_link.inv
      sq := iok_link.sq }
  | .coarseL => iok_link
  | .fineP => {
      pos := fun x => by
        show (b : ℝ)⁻¹ • ptR (-x) = -((b : ℝ)⁻¹ • ptR x)
        rw [← smul_neg]; exact congrArg _ (iok_pt.pos x)
      inv := iok_pt.inv
      sq := iok_pt.sq }
  | .coarseP => iok_pt

section Ops

variable {dS : SiteData S} {dS' : SiteData S'} {dS'' : SiteData S''}

theorem inv_mul (h' : IOk dS') {F : TKer N S S'} {G : TKer N S' S''} (hF : F.CommInversion dS dS')
    (hG : G.CommInversion dS' dS'') : (F.mul G).CommInversion dS dS'' := fun n s s'' => by
  let e : S' ≃ S' := ⟨dS'.inv, dS'.inv, h'.inv, h'.inv⟩
  have key : ∀ a b : Fin 3, (dS.invSign s * dS''.invSign s'') • ∑' s', F a (dS.inv s) s' * G b s' (dS''.inv s'') =
      ∑' s', F a s s' * G b s' s'' := fun a b => by
    rw [← tsum_const_smul'', ← e.tsum_eq]
    refine tsum_congr fun s' => ?_
    rw [← hF a s s', ← hG b s' s'', smul_mul_smul_comm]
    show _ • (F a (dS.inv s) (dS'.inv s') * G b (dS'.inv s') (dS''.inv s'')) = _
    congr 1
    linear_combination -(dS.invSign s * dS''.invSign s'') * h'.sq s'
  unfold TKer.mul
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · exact key a b
  · exact smul_zero _

theorem inv_smul {F : TKer N S S'} (r : ℝ) (hF : F.CommInversion dS dS') : (r • F).CommInversion dS dS' := fun n s s' => by
  show _ • (r • F n _ _) = r • F n s s'
  rw [smul_comm, hF]

theorem inv_neg {F : TKer N S S'} (hF : F.CommInversion dS dS') : (-F).CommInversion dS dS' := by
  rw [← neg_one_smul ℝ F]; exact inv_smul _ hF

/-- The symmetry for a kernel given in transport frames. -/
theorem inv_oF (X : Lie N) (h : IOk dS) (h' : IOk dS') {Λ : TKer N S S'} (hΛ : Λ.CommInversion dS dS') :
    (oF X dS dS' Λ).CommInversion dS dS' := fun n s s' => by
  have h1 : ∀ t, Upsilon X t (dS.pos (dS.inv s)) (dS'.pos (dS'.inv s')) = Upsilon X t (dS.pos s) (dS'.pos s') := fun t => by
    rw [h.pos, h'.pos, YMFlow.Lib.SUChart.Upsilon_eq_Ex, YMFlow.Lib.SUChart.Upsilon_eq_Ex]
    congr 1
    simp only [Pi.neg_apply]; ring
  have h2 : ∀ t, (dS.invSign s * dS'.invSign s') • Λ.eval t (dS.inv s) (dS'.inv s') = Λ.eval t s s' := fun t => by
    unfold TKer.eval
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [smul_comm, hΛ]
  have h3 : SmM fun t => Upsilon X t (dS.pos s) (dS'.pos s') * Λ.eval t (dS.inv s) (dS'.inv s') :=
    (smM_Upsilon X _ _).mul (smM_eval Λ _ _)
  show _ • tcM_Scaling n (fun t => Upsilon X t (dS.pos (dS.inv s)) (dS'.pos (dS'.inv s')) * Λ.eval t (dS.inv s) (dS'.inv s')) =
    tcM_Scaling n fun t => Upsilon X t (dS.pos s) (dS'.pos s') * Λ.eval t s s'
  simp only [h1, ← h2, Matrix.mul_smul]
  funext α β
  exact (YMFlow.Lib.Misc.tc_const_mul _ (((h3 α β).contDiffAt).of_le (by exact_mod_cast (by omega : (n : ℕ) ≤ 2)))).symm

end Ops

end YMFlow.M3.Proofs.Generator
