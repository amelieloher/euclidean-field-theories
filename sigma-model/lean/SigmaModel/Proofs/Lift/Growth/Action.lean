module

public import SigmaModel.Proofs.Lift.Growth.WordBounds
public import SigmaModel.Proofs.Loc.ActionDerivative.Action
public import SigmaModel.Proofs.Loc.ActionDerivative.Block
public import SigmaModel.Proofs.Obs.Energy.BlockSites
public import SigmaModel.Proofs.Obs.Law.BlockKernel
public import SigmaModel.Defs.Lift.Rotations

/-! Bounds for the positive-order rotation derivatives of the reverse action, L4064 and L4100. -/

public section

namespace SigmaModel.LiftGrowth

open Bg Classical LocDerivative SpinSmoothing

noncomputable section

private theorem action_extension {n : ℕ} (hn : 3 ≤ n) (X : TorusChain)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (A : ℕ → ℝ) (i : ℕ)
    (hsteps : ∀ k < i, (g k).IsRegular A ∧ 0 < b k) :
    ∃ F : (X.Grp i → Amb n) → ℝ, ContDiff ℝ (⊤ : ENat) F ∧
      ∀ q : Config (X.Grp i) n, F (ambientConfig q) = X.locAction g b β i q := by
  obtain ⟨hs, hp⟩ := ambientDensity_smooth_pos (n := n) X BlockKernel.proof
    (by omega) g b β A i hsteps
  let Z := periodPartition (X.per 0).proj n β
  have hZ : 0 < Z := partition_pos X (by omega) β
  let f := ambientDensity (n := n) X g b β i
  refine ⟨fun v => -Real.log (f v / Z), ?_, fun q => ?_⟩
  · apply ContDiff.neg
    exact (hs.div_const Z).log fun v => (div_pos (hp v) hZ).ne'
  · simp only [f, ambientDensity_eq, TorusChain.locAction, TorusChain.locDensity, Z]

/-- A block embeds its input sites and output site into the joint spin domain. -/
private def blockEmbedding (X : TorusChain) (i : ℕ) (g : StepGrid)
    (hg : g.IsLawful) (hc : (X.per i).IsCoarse g (X.per (i + 1)))
    (Y : X.Grp (i + 1)) : g.block ⊕ Unit ↪ X.Grp i ⊕ X.Grp (i + 1) :=
  ⟨Sum.elim (fun k => Sum.inl (ObsEnergy.blockSiteEquiv hg hc (Y, k)))
      (fun _ => Sum.inr Y), by
    intro a b hab
    cases a <;> cases b
    · simp only [Sum.elim_inl, Sum.inl.injEq] at hab
      exact congrArg Sum.inl (congrArg Prod.snd ((ObsEnergy.blockSiteEquiv hg hc).injective hab))
    · cases hab
    · cases hab
    · congr⟩

private theorem blockEmbedding_disjoint (X : TorusChain) (i : ℕ) (g : StepGrid)
    (hg : g.IsLawful) (hc : (X.per i).IsCoarse g (X.per (i + 1)))
    {Y Z : X.Grp (i + 1)} {x : X.Grp i ⊕ X.Grp (i + 1)}
    (hy : x ∈ Set.range (blockEmbedding X i g hg hc Y))
    (hz : x ∈ Set.range (blockEmbedding X i g hg hc Z)) : Y = Z := by
  obtain ⟨a, ha⟩ := hy
  obtain ⟨b, hb⟩ := hz
  have he := ha.trans hb.symm
  cases a <;> cases b
  · exact congrArg Prod.fst ((ObsEnergy.blockSiteEquiv hg hc).injective (Sum.inl.inj he))
  · cases he
  · cases he
  · exact Sum.inr.inj he

@[expose] def blockLog {n : ℕ} (g : StepGrid) (b : ℝ) (v : (g.block ⊕ Unit) → Amb n) :
    ℝ := Real.log (g.blockKernel b
      (fun k => if h : k ∈ g.block then v (.inl ⟨k, h⟩) else 0) (v (.inr ())))

private theorem blockLog_smooth {n : ℕ} (hn : 3 ≤ n) {g : StepGrid} {A : ℕ → ℝ}
    (hg : g.IsRegular A) {b : ℝ} (hb : 0 < b) :
    ContDiff ℝ (⊤ : ENat) (blockLog (n := n) g b) := by
  have hs := (BlockKernel.proof n g A b (by omega) hg hb).1.comp
    (show ContDiff ℝ (⊤ : ENat) (fun v : (g.block ⊕ Unit) → Amb n =>
      ((fun k : g.block => v (.inl k)), v (.inr ()))) from
      (contDiff_pi.mpr fun _ => by fun_prop).prodMk (by fun_prop))
  exact hs.log fun v => (blockKernel_pos (by omega : 0 < n) hg b _ _).ne'

private theorem restriction_inr {n : ℕ} (X : TorusChain) (i : ℕ) (g : StepGrid)
    (hg : g.IsLawful) (hc : (X.per i).IsCoarse g (X.per (i + 1)))
    (Y : X.Grp (i + 1)) (q : Config (X.Grp i ⊕ X.Grp (i + 1)) n) :
    patchRestriction (blockEmbedding X i g hg hc Y) (ambientConfig q) (.inr ()) =
      (q (.inr Y) : Amb n) := rfl

private theorem restriction_inl {n : ℕ} (X : TorusChain) (i : ℕ) (g : StepGrid)
    (hg : g.IsLawful) (hc : (X.per i).IsCoarse g (X.per (i + 1)))
    (Y : X.Grp (i + 1)) (q : Config (X.Grp i ⊕ X.Grp (i + 1)) n) (k : g.block) :
    patchRestriction (blockEmbedding X i g hg hc Y) (ambientConfig q) (.inl k) =
      (q (.inl ((X.per i).siteOf g (X.per (i + 1)) Y k)) : Amb n) := by
  change (q (.inl (ObsEnergy.blockSiteEquiv hg hc (Y, k))) : Amb n) = _
  rw [ObsEnergy.blockSiteEquiv_apply]

private theorem blockLog_trace {n : ℕ} (X : TorusChain) (i : ℕ) (g : StepGrid)
    (hg : g.IsLawful) (hc : (X.per i).IsCoarse g (X.per (i + 1))) (b : ℝ)
    (Y : X.Grp (i + 1)) (q : Config (X.Grp i ⊕ X.Grp (i + 1)) n) :
    blockLog g b (patchRestriction (blockEmbedding X i g hg hc Y) (ambientConfig q)) =
      Real.log (g.blockKernel b
        (fun k => (q (.inl ((X.per i).siteOf g (X.per (i + 1)) Y k)) : Amb n))
        (q (.inr Y))) := by
  unfold blockLog
  apply congrArg Real.log
  rw [restriction_inr]
  apply blockKernel_congr
  intro k hk
  simp only [dite_eq_left hk, restriction_inl]

private theorem restricted_bound {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {n : ℕ}
    (e : J ↪ I) {F : (J → Amb n) → ℝ} (hF : ContDiff ℝ (⊤ : ENat) F)
    (w : LocWord I n) (hw : w.IsUnit) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u : LocWord J n, u.length = w.length → u.IsUnit → ∀ q : Config J n,
      |rotWord u F (ambientConfig q)| ≤ B) (q : Config I n) :
    |rotWord w (F ∘ patchRestriction e) (ambientConfig q)| ≤ B := by
  rcases word_restrict e w hw hF with hzero | ⟨u, hl, hu, _, he⟩
  · simpa [hzero] using hB
  · rw [he]
    exact h u hl hu (q ∘ e)

private theorem block_sum_bound {n : ℕ} (hn : 3 ≤ n) (X : TorusChain) (i : ℕ)
    (g : StepGrid) {A : ℕ → ℝ} (hg : g.IsRegular A)
    (hc : (X.per i).IsCoarse g (X.per (i + 1))) (b : ℝ) (hb : 0 < b)
    (w : LocWord (X.Grp i ⊕ X.Grp (i + 1)) n) (hw : w.IsUnit)
    (hl : 1 ≤ w.length) (q : Config (X.Grp i ⊕ X.Grp (i + 1)) n)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u : LocWord (g.block ⊕ Unit) n, u.length = w.length → u.IsUnit →
      ∀ p : Config (g.block ⊕ Unit) n, |rotWord u (blockLog g b) (ambientConfig p)| ≤ B) :
    |rotWord w (fun v => ∑ Y, blockLog g b
      (patchRestriction (blockEmbedding X i g hg.lawful hc Y) v)) (ambientConfig q)| ≤ B := by
  let F := blockLog (n := n) g b
  let e := blockEmbedding X i g hg.lawful hc
  have hF := blockLog_smooth (n := n) hn hg hb
  change |rotWord w (fun v => ∑ Y, (F ∘ patchRestriction (e Y)) v)
    (ambientConfig q)| ≤ B
  rw [word_sum (F := fun Y => F ∘ patchRestriction (e Y)) Finset.univ w
    (fun _ _ => hF.comp (ContinuousLinearMap.contDiff _))]
  let f := fun Y => rotWord w (F ∘ patchRestriction (e Y)) (ambientConfig q)
  change |∑ Y, f Y| ≤ B
  by_cases hz : ∀ Y, f Y = 0
  · simpa [hz] using hB
  push Not at hz
  obtain ⟨Y, hy⟩ := hz
  have hm (Z : X.Grp (i + 1)) (hZ : f Z ≠ 0) : ∀ a ∈ w, a.1 ∈ Set.range (e Z) := by
    rcases word_restrict (e Z) w hw hF with hzero | ⟨u, _, _, hr, _⟩
    · exact False.elim (hZ (by simp [f, F, hzero]))
    · exact hr
  have hunique (Z : X.Grp (i + 1)) (hZ : Z ≠ Y) : f Z = 0 := by
    by_contra hne
    obtain ⟨a, ha⟩ : ∃ a, a ∈ w := by
      cases w with
      | nil => simp at hl
      | cons a w => exact ⟨a, List.mem_cons_self ..⟩
    exact hZ (blockEmbedding_disjoint X i g hg.lawful hc (hm Z hne a ha) (hm Y hy a ha))
  rw [Finset.sum_eq_single Y (fun Z _ hZ => hunique Z hZ) (by simp)]
  exact restricted_bound (e Y) hF w hw hB h q

/-- Assemble bounds on the two one-level actions and one block cost. -/
theorem reverseAction_extension {n : ℕ} (hn : 3 ≤ n) (X : TorusChain)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (A : ℕ → ℝ) (i m : ℕ)
    (hsteps : ∀ k ≤ i, (g k).IsRegular A ∧ 0 < b k)
    (hc : (X.per i).IsCoarse (g i) (X.per (i + 1)))
    {B : ℝ} (hB : 0 ≤ B)
    (hact : ∀ j, (j = i ∨ j = i + 1) → ∀ w : LocWord (X.Grp j) n,
      1 ≤ w.length → w.length ≤ m → w.IsUnit → ∀ q,
        |locWordDeriv w (X.locAction g b β j) q| ≤ B)
    (hblock : ∀ w : LocWord ((g i).block ⊕ Unit) n,
      1 ≤ w.length → w.length ≤ m → w.IsUnit → ∀ q,
        |locWordDeriv w (fun q => blockLog (g i) (b i) (ambientConfig q)) q| ≤ B) :
    ∃ F : (X.Grp i ⊕ X.Grp (i + 1) → Amb n) → ℝ,
      ContDiff ℝ (⊤ : ENat) F ∧
      (∀ q : Config (X.Grp i ⊕ X.Grp (i + 1)) n,
        F (ambientConfig q) = X.liftReverseAction g b β i (q ∘ Sum.inl) (q ∘ Sum.inr)) ∧
      ∀ w : LocWord (X.Grp i ⊕ X.Grp (i + 1)) n, 1 ≤ w.length →
        w.length ≤ m → w.IsUnit → ∀ q : Config (X.Grp i ⊕ X.Grp (i + 1)) n,
          |rotWord w F (ambientConfig q)| ≤ 3 * B := by
  obtain ⟨F₀, hs₀, he₀⟩ := action_extension hn X g b β A i
    (fun k hk => hsteps k hk.le)
  obtain ⟨F₁, hs₁, he₁⟩ := action_extension hn X g b β A (i + 1)
    (fun k hk => hsteps k (by omega))
  let e₀ : X.Grp i ↪ X.Grp i ⊕ X.Grp (i + 1) := ⟨Sum.inl, Sum.inl_injective⟩
  let e₁ : X.Grp (i + 1) ↪ X.Grp i ⊕ X.Grp (i + 1) := ⟨Sum.inr, Sum.inr_injective⟩
  let hg := (hsteps i le_rfl).1
  let hb := (hsteps i le_rfl).2
  let F := F₀ ∘ patchRestriction e₀
  let G := F₁ ∘ patchRestriction e₁
  let C := fun v : X.Grp i ⊕ X.Grp (i + 1) → Amb n => ∑ Y,
    blockLog (g i) (b i) (patchRestriction (blockEmbedding X i (g i) hg.lawful hc Y) v)
  have hsF : ContDiff ℝ (⊤ : ENat) F := hs₀.comp (ContinuousLinearMap.contDiff _)
  have hsG : ContDiff ℝ (⊤ : ENat) G := hs₁.comp (ContinuousLinearMap.contDiff _)
  have hbl := blockLog_smooth (n := n) hn hg hb
  have hsC : ContDiff ℝ (⊤ : ENat) C := ContDiff.sum
    (fun Y _ => hbl.comp (ContinuousLinearMap.contDiff
      (patchRestriction (blockEmbedding X i (g i) hg.lawful hc Y))))
  refine ⟨fun v => F v - C v - G v, (hsF.sub hsC).sub hsG, ?_, ?_⟩
  · intro q
    have ef : F (ambientConfig q) = X.locAction g b β i (q ∘ Sum.inl) :=
      he₀ (q ∘ Sum.inl)
    have eg : G (ambientConfig q) = X.locAction g b β (i + 1) (q ∘ Sum.inr) :=
      he₁ (q ∘ Sum.inr)
    have ec : C (ambientConfig q) =
        Real.log (X.locTransition g b i (q ∘ Sum.inl) (q ∘ Sum.inr)) := by
      unfold TorusChain.locTransition
      rw [Real.log_prod (fun Y _ => (blockKernel_pos (by omega : 0 < n) hg _ _ _).ne')]
      exact Finset.sum_congr rfl fun Y _ => blockLog_trace X i (g i) hg.lawful hc (b i) Y q
    change F (ambientConfig q) - C (ambientConfig q) - G (ambientConfig q) = _
    rw [ef, ec, eg, TorusChain.liftReverseAction]
  · intro w hl hm hw q
    rw [word_sub w (hsF.sub hsC) hsG, word_sub w hsF hsC]
    have hf := restricted_bound e₀ hs₀ w hw hB
      (fun u hu hunit z => by
        rw [← word_trace u hunit z hs₀]
        simp_rw [he₀]
        exact hact i (Or.inl rfl) u (hu ▸ hl) (hu ▸ hm) hunit z) q
    have hg' := restricted_bound e₁ hs₁ w hw hB
      (fun u hu hunit z => by
        rw [← word_trace u hunit z hs₁]
        simp_rw [he₁]
        exact hact (i + 1) (Or.inr rfl) u (hu ▸ hl) (hu ▸ hm) hunit z) q
    have hC := block_sum_bound hn X i (g i) hg hc (b i) hb w hw hl q hB
      (fun u hu hunit z => by
        rw [← word_trace u hunit z hbl]
        exact hblock u (hu ▸ hl) (hu ▸ hm) hunit z)
    change |rotWord w F (ambientConfig q) - rotWord w C (ambientConfig q) -
      rotWord w G (ambientConfig q)| ≤ 3 * B
    have hsum := add_le_add ((abs_sub (rotWord w F (ambientConfig q))
      (rotWord w C (ambientConfig q))).trans (add_le_add hf hC)) hg'
    exact (abs_sub _ _).trans (hsum.trans_eq (by ring))

end
end SigmaModel.LiftGrowth
