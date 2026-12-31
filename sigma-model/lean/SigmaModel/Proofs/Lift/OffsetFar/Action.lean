module

public import SigmaModel.Proofs.Lift.OffsetFar.Geometry
public import SigmaModel.Proofs.Lift.Growth.Action
public import SigmaModel.Proofs.Loc.Far.ShiftedJet
public import SigmaModel.Proofs.Exp.Failure.Geometry
public import SigmaModel.Proofs.Loc.History.Marginals

/-! LiftOffsetFar. Separated joint words on the reverse action (L4106–L4109). -/

public section

namespace SigmaModel.LiftOffsetFar

open Bg Classical Tools LiftGrowth SpinSmoothing MeasureTheory LocDerivative
open scoped ENNReal

noncomputable section

private theorem word_restrict_full {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {n : ℕ} (e : J ↪ I)
    (w : LocWord I n) (hw : w.IsUnit) {F : (J → Amb n) → ℝ}
    (hF : ContDiff ℝ (⊤ : ENat) F) :
    rotWord w (F ∘ patchRestriction e) = 0 ∨
      ∃ u : LocWord J n, u.length = w.length ∧ u.IsUnit ∧
        w = u.map (fun a => (e a.1, a.2)) ∧
        rotWord w (F ∘ patchRestriction e) = rotWord u F ∘ patchRestriction e := by
  induction w with
  | nil => exact Or.inr ⟨[], rfl, by simp [LocWord.IsUnit], rfl, rfl⟩
  | cons a w ih =>
    rcases ih (fun c hc => hw c (List.mem_cons_of_mem _ hc)) with h | ⟨u, hl, hu, hr, he⟩
    · left
      rw [rotWord, h]
      funext v
      simp [rotDeriv, show (0 : (I → Amb n) → ℝ) = fun _ => 0 from rfl]
    · by_cases ha : a.1 ∈ Set.range e
      · obtain ⟨j, hj⟩ := ha
        right
        refine ⟨(j, a.2) :: u, by simp [hl], ?_, ?_, ?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact hw a (List.mem_cons_self ..)
          · exact hu c hc
        · simp only [List.map_cons, hj, ← hr, Prod.mk.eta]
        · funext v
          simp only [rotWord, he, ← hj, Function.comp_apply]
          exact rotDeriv_restrict_hit e j a.2 _ _
            ((word_smooth u hF).differentiable (by simp)).differentiableAt
      · left
        funext v
        simp only [rotWord, he, Pi.zero_apply]
        exact rotDeriv_restrict_miss e a.1 a.2 _ _
          ((word_smooth u hF).differentiable (by simp)).differentiableAt ha

variable {n : ℕ} (X : TorusChain) (i : ℕ) (g : StepGrid)
    (hg : g.IsLawful) (hc : (X.per i).IsCoarse g (X.per (i + 1)))

private def blockEmbedding (Y : X.Grp (i + 1)) : g.block ⊕ Unit ↪ X.Grp i ⊕ X.Grp (i + 1) :=
  ⟨Sum.elim (fun k => Sum.inl (ObsEnergy.blockSiteEquiv hg hc (Y, k))) (fun _ => Sum.inr Y),
    by
      intro a b he
      cases a <;> cases b
      · simp only [Sum.elim_inl, Sum.inl.injEq] at he
        exact congrArg Sum.inl (congrArg Prod.snd ((ObsEnergy.blockSiteEquiv hg hc).injective he))
      · cases he
      · cases he
      · congr⟩

private theorem block_radial (Y₀ Y : X.Grp (i + 1)) (a : g.block ⊕ Unit) :
    |radialPos X g i Y₀ (blockEmbedding X i g hg hc Y a) -
      radialPos X g i Y₀ (.inr Y)| ≤ g.side := by
  cases a with
  | inr a =>
    change |radialPos X g i Y₀ (.inr Y) - radialPos X g i Y₀ (.inr Y)| ≤ _
    simp
  | inl k =>
    change |radialPos X g i Y₀ (.inl (ObsEnergy.blockSiteEquiv hg hc (Y, k))) -
      radialPos X g i Y₀ (.inr Y)| ≤ _
    refine (radial_parent X g i hc Y₀ Y _).trans ?_
    rw [LiftChordProof.parentDist_eq_place X g i hc]
    have hp : (X.per i).blockOf g (X.per (i + 1))
        (ObsEnergy.blockSiteEquiv hg hc (Y, k)) = Y := by
      rw [ObsEnergy.blockSiteEquiv_apply]
      exact ExpFailure.blockOf_siteOf hg hc Y k.property
    have h := place_near_parent hg (X.per i) (X.per (i + 1)) hc
      (ObsEnergy.blockSiteEquiv hg hc (Y, k))
    rwa [hp] at h

private theorem block_far_zero (Y₀ Y : X.Grp (i + 1)) (w : LocWord (X.Grp i ⊕ X.Grp (i + 1)) n)
    (hw : w.IsUnit) (δ : ℝ) (hδ : 2 * g.side < δ)
    (hsep : ∃ l ∈ w, ∃ k ∈ w, δ ≤ |radialPos X g i Y₀ l.1 - radialPos X g i Y₀ k.1|)
    {F : ((g.block ⊕ Unit) → Amb n) → ℝ} (hF : ContDiff ℝ (⊤ : ENat) F) :
    rotWord w (F ∘ patchRestriction (blockEmbedding X i g hg hc Y)) = 0 := by
  rcases word_restrict_full (blockEmbedding X i g hg hc Y) w hw hF with hz |
    ⟨u, _, _, hu, _⟩
  · exact hz
  · obtain ⟨l, hl, k, hk, hd⟩ := hsep
    rw [hu] at hl hk
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hl
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hk
    have ha := block_radial X i g hg hc Y₀ Y a.1
    have hb := block_radial X i g hg hc Y₀ Y b.1
    let p := radialPos X g i Y₀
    have he := abs_add_le (p (blockEmbedding X i g hg hc Y a.1) - p (.inr Y))
      (p (.inr Y) - p (blockEmbedding X i g hg hc Y b.1))
    rw [sub_add_sub_cancel, abs_sub_comm (p (.inr Y))] at he
    exfalso
    dsimp [p] at he
    linarith

private theorem blockLog_smooth (hn : 3 ≤ n) {A : ℕ → ℝ} {b : ℝ}
    (hregular : g.IsRegular A) (hb : 0 < b) :
    ContDiff ℝ (⊤ : ENat) (blockLog (n := n) g b) := by
  have hs := (BlockKernel.proof n g A b (by omega) hregular hb).1.comp
    (show ContDiff ℝ (⊤ : ENat) (fun v : (g.block ⊕ Unit) → Amb n =>
      ((fun k : g.block => v (.inl k)), v (.inr ()))) from
      (contDiff_pi.mpr fun _ => by fun_prop).prodMk (by fun_prop))
  exact hs.log fun v => (blockKernel_pos (by omega : 0 < n) hregular b _ _).ne'

private theorem blockLog_trace (b : ℝ) (Y : X.Grp (i + 1))
    (q : Config (X.Grp i ⊕ X.Grp (i + 1)) n) :
    blockLog g b (patchRestriction (blockEmbedding X i g hg hc Y) (ambientConfig q)) =
      Real.log (g.blockKernel b
        (fun k => (q (.inl ((X.per i).siteOf g (X.per (i + 1)) Y k)) : Amb n))
        (q (.inr Y))) := by
  unfold blockLog
  apply congrArg Real.log
  apply blockKernel_congr
  intro k hk
  simp only [dite_eq_left hk]
  change (q (.inl (ObsEnergy.blockSiteEquiv hg hc (Y, ⟨k, hk⟩))) : Amb n) = _
  rw [ObsEnergy.blockSiteEquiv_apply]

private theorem restricted_norm {I G Ω : Type} [Fintype I] [Fintype G]
    [DecidableEq I] [DecidableEq G] [MeasurableSpace Ω]
    (e : G ↪ I) (F : (G → Amb n) → ℝ) (hF : ContDiff ℝ (⊤ : ENat) F)
    (pos : I → ℝ) (dist : G → G → ℝ) (hpos : ∀ x y, |pos (e x) - pos (e y)| ≤ dist x y)
    (v : Ω → Config I n) (μ : Measure Ω) (p : ℝ≥0∞) (B : ℝ≥0∞)
    (r : ℕ) (δ : ℝ)
    (hB : ∀ u : LocWord G n, u.length ≤ r → u.IsUnit →
      (∃ l ∈ u, ∃ k ∈ u, δ ≤ dist l.1 k.1) →
      eLpNorm (fun ω => rotWord u F (ambientConfig (v ω ∘ e))) p μ ≤ B)
    (w : LocWord I n) (hw : w.IsUnit) (hlen : w.length ≤ r)
    (hsep : ∃ l ∈ w, ∃ k ∈ w, δ ≤ |pos l.1 - pos k.1|) :
    eLpNorm (fun ω => rotWord w (F ∘ patchRestriction e) (ambientConfig (v ω))) p μ ≤ B := by
  rcases word_restrict_full e w hw hF with hz | ⟨u, hu, huu, he, h⟩
  · simp [hz]
  · rw [h]
    apply hB u (hu ▸ hlen) huu
    obtain ⟨l, hl, k, hk, hd⟩ := hsep
    rw [he] at hl hk
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hk
    exact ⟨a, ha, b, hb, hd.trans (hpos a.1 b.1)⟩

/-- The reverse action admits a smooth extension with exponentially small separated
rotation words, once the corresponding two marginal action estimates are supplied. -/
theorem reverse_far_extension (hn : 3 ≤ n) (g' : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)
    (A : ℕ → ℝ) (J : ℕ) (j : Fin J)
    (hsteps : ∀ k < J, (g' k).IsRegular A ∧ 0 < b k)
    (hc : (X.per j).IsCoarse (g' j) (X.per (j.val + 1))) :
    ∃ F : Joint (X.Grp j) (X.Grp (j.val + 1)) n → ℝ, ContDiff ℝ (⊤ : ENat) F ∧
      (∀ q V, F (ambientConfig (Sum.elim q V)) = X.liftReverseAction g' b β j q V) ∧
      ∀ (Y₀ : X.Grp (j.val + 1)) (r : ℕ) (δ : ℝ), 2 * (g' j).side < δ →
        ∀ (p B : ℝ≥0∞), 1 ≤ p →
          (∀ w : LocWord (X.Grp j) n, w.length ≤ r → w.IsUnit →
            (∃ l ∈ w, ∃ k ∈ w, δ ≤ (g' j).side * (X.per j).graphDist l.1 k.1) →
            eLpNorm (fun q : X.LocHistory J n => locWordDeriv w
              (X.locAction g' b β j) (q j.castSucc)) p (X.locHistoryLaw g' b β J) ≤ B) →
          (∀ w : LocWord (X.Grp (j.val + 1)) n, w.length ≤ r → w.IsUnit →
            (∃ l ∈ w, ∃ k ∈ w, δ ≤ (g' j).side * (X.per (j.val + 1)).graphDist l.1 k.1) →
            eLpNorm (fun q : X.LocHistory J n => locWordDeriv w
              (X.locAction g' b β (j.val + 1)) (q j.succ)) p (X.locHistoryLaw g' b β J) ≤ B) →
          ∀ w : LocWord (X.Grp j ⊕ X.Grp (j.val + 1)) n, w.length ≤ r → w.IsUnit →
            (∃ l ∈ w, ∃ k ∈ w, δ ≤ |radialPos X (g' j) j Y₀ l.1 -
              radialPos X (g' j) j Y₀ k.1|) →
          eLpNorm (fun q : X.LocHistory J n =>
            rotWord w F (ambientConfig (Sum.elim (q j.castSucc) (q j.succ))))
            p (X.locHistoryLaw g' b β J) ≤ B + B := by
  let i := j.val
  let g := g' i
  let hg : g.IsRegular A := (hsteps i j.isLt).1
  have hb : 0 < b i := (hsteps i j.isLt).2
  obtain ⟨F₀, hs₀, he₀⟩ := LocFar.actionExtension hn X g' b β A i
    (fun k hk => hsteps k (hk.trans j.isLt))
  obtain ⟨F₁, hs₁, he₁⟩ := LocFar.actionExtension hn X g' b β A (i + 1)
    (fun k hk => hsteps k (by omega))
  let e₀ : X.Grp i ↪ X.Grp i ⊕ X.Grp (i + 1) := ⟨Sum.inl, Sum.inl_injective⟩
  let e₁ : X.Grp (i + 1) ↪ X.Grp i ⊕ X.Grp (i + 1) := ⟨Sum.inr, Sum.inr_injective⟩
  let A₀ := F₀ ∘ patchRestriction e₀
  let A₁ := F₁ ∘ patchRestriction e₁
  let Bcost := fun v : Joint (X.Grp i) (X.Grp (i + 1)) n => ∑ Y,
    blockLog g (b i) (patchRestriction (blockEmbedding X i g hg.lawful hc Y) v)
  have hA₀ : ContDiff ℝ (⊤ : ENat) A₀ := hs₀.comp (ContinuousLinearMap.contDiff _)
  have hA₁ : ContDiff ℝ (⊤ : ENat) A₁ := hs₁.comp (ContinuousLinearMap.contDiff _)
  have hbl := blockLog_smooth (n := n) g hn hg hb
  have hBc : ContDiff ℝ (⊤ : ENat) Bcost := ContDiff.sum
    (fun Y _ => hbl.comp (ContinuousLinearMap.contDiff _))
  refine ⟨fun v => A₀ v - Bcost v - A₁ v, (hA₀.sub hBc).sub hA₁, ?_, ?_⟩
  · intro q V
    have hcost :
        Bcost (ambientConfig (Sum.elim q V)) =
          Real.log (X.locTransition g' b i q V) := by
      unfold TorusChain.locTransition
      rw [Real.log_prod (fun Y _ => (blockKernel_pos (by omega : 0 < n) hg _ _ _).ne')]
      exact Finset.sum_congr rfl fun Y _ => blockLog_trace X i g hg.lawful hc (b i) Y _
    change A₀ (ambientConfig (Sum.elim q V)) - Bcost (ambientConfig (Sum.elim q V)) -
      A₁ (ambientConfig (Sum.elim q V)) = _
    rw [hcost, TorusChain.liftReverseAction]
    exact congrArg₂ (· - ·) (congrArg (· - _) (he₀ q).symm) (he₁ V).symm
  · intro Y₀ r δ hδ p B hp h0 h1 w hlen hw hsep
    let v (q : X.LocHistory J n) := Sum.elim (q j.castSucc) (q j.succ)
    let μ := X.locHistoryLaw (n := n) g' b β J
    have hzero : rotWord w Bcost = 0 := by
      change rotWord w (fun v => ∑ Y, (blockLog g (b i) ∘
        patchRestriction (blockEmbedding X i g hg.lawful hc Y)) v) = 0
      rw [word_sum Finset.univ w _ (fun Y _ => hbl.comp (ContinuousLinearMap.contDiff _))]
      funext q
      simp only [block_far_zero X i g hg.lawful hc Y₀ _ w hw δ hδ hsep hbl,
        Pi.zero_apply, Finset.sum_const_zero]
    rw [word_sub w (hA₀.sub hBc) hA₁, word_sub w hA₀ hBc, hzero]
    simp only [Pi.zero_apply, sub_zero]
    have hg1 : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.lawful.side_pos
    have hpos₀ (x y : X.Grp i) :
        |radialPos X g i Y₀ (e₀ x) - radialPos X g i Y₀ (e₀ y)| ≤
          g.side * (X.per i).graphDist x y :=
      (radial_fine X g i Y₀ x y).trans ((dist_le_graphDist _ _ _).trans
        (le_mul_of_one_le_left (Nat.cast_nonneg _) hg1))
    have hpos₁ (x y : X.Grp (i + 1)) :
        |radialPos X g i Y₀ (e₁ x) - radialPos X g i Y₀ (e₁ y)| ≤
          g.side * (X.per (i + 1)).graphDist x y := by
      refine (radial_lipschitz X g i Y₀ (.inr x) (.inr y)).trans ?_
      change (X.per i).placeDist (g.blockPlace ((X.per (i + 1)).lift x))
        (g.blockPlace ((X.per (i + 1)).lift y)) ≤ _
      rw [block_place_dist hg.lawful _ _ hc]
      gcongr
      exact dist_le_graphDist _ _ _
    have hm₀ := restricted_norm e₀ F₀ hs₀ (radialPos X g i Y₀) _ hpos₀ v μ p B r δ
      (fun u hu huv hsep => by
        simp_rw [← word_trace u huv _ hs₀, ← he₀]
        exact h0 u hu huv hsep) w hw hlen hsep
    have hm₁ := restricted_norm e₁ F₁ hs₁ (radialPos X g i Y₀) _ hpos₁ v μ p B r δ
      (fun u hu huv hsep => by
        simp_rw [← word_trace u huv _ hs₁, ← he₁]
        exact h1 u hu huv hsep) w hw hlen hsep
    change eLpNorm ((fun q => rotWord w A₀ (ambientConfig (v q))) +
      -(fun q => rotWord w A₁ (ambientConfig (v q)))) p μ ≤ _
    exact (eLpNorm_add_le hp).trans (by rw [eLpNorm_neg]; exact add_le_add hm₀ hm₁)

end
end SigmaModel.LiftOffsetFar
