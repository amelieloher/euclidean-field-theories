module

public import SigmaModel.Proofs.Loc.FreeMoment.Conditional
import SigmaModel.Proofs.Obs.Energy.BlockSites
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! For `LocFreeMoment`, only the observed block containing the moving site contributes (L3083). -/

@[expose] public section

namespace SigmaModel.LocFreeMoment

open Bg ObsEnergy

noncomputable section

private def blockConfig {n : ℕ} (X : TorusChain) (g : ℕ → StepGrid) (i : ℕ)
    (Y : X.Grp (i + 1)) (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) :
    Config ((g i).block ⊕ Unit) n :=
  Sum.elim (fun k => q ((X.per i).siteOf (g i) (X.per (i + 1)) Y k)) (fun _ => V Y)

/-- The one-block kernel on ambient coordinates with the output as the final coordinate. -/
def ambientBlock {n : ℕ} (g : StepGrid) (b : ℝ) (p : g.block ⊕ Unit → Amb n) : ℝ :=
  g.blockKernel b (fun k => if h : k ∈ g.block then p (.inl ⟨k, h⟩) else 0) (p (.inr ()))

private theorem ambientBlock_onSpins {n : ℕ} (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (i : ℕ) (Y : X.Grp (i + 1)) (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) :
    ambientBlock (g i) (b i) (ambientConfig (blockConfig X g i Y q V)) =
      (g i).blockKernel (b i)
        (fun k => (q ((X.per i).siteOf (g i) (X.per (i + 1)) Y k) : Amb n)) (V Y) := by
  unfold ambientBlock
  apply blockKernel_congr
  intro k hk
  simp [hk, blockConfig, ambientConfig]

private theorem blockConfig_rotate {n : ℕ} (X : TorusChain) (g : ℕ → StepGrid) (i : ℕ)
    (hG : (g i).IsLawful) (hT : (X.per i).IsCoarse (g i) (X.per (i + 1)))
    (Y : X.Grp (i + 1)) (u : (g i).block)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) (t : ℝ) :
    blockConfig X g i Y (rotateSite (blockSiteEquiv hG hT (Y, u)) A hA t q) V =
      rotateSite (.inl u) A hA t (blockConfig X g i Y q V) := by
  funext k
  cases k with
  | inr k => simp [blockConfig, rotateSite_of_ne A hA _ _ (Sum.inr_ne_inl : Sum.inr k ≠ _)]
  | inl k =>
    change rotateSite (blockSiteEquiv hG hT (Y, u)) A hA t q
        ((X.per i).siteOf (g i) (X.per (i + 1)) Y k) = _
    rw [← blockSiteEquiv_apply hG hT (Y, k)]
    by_cases hk : k = u
    · subst k
      apply Subtype.ext
      rw [rotateSite_apply, rotateSite_apply]
      rw [blockSiteEquiv_apply]
      rfl
    · have hne : blockSiteEquiv hG hT (Y, k) ≠ blockSiteEquiv hG hT (Y, u) :=
        fun h => hk (congrArg Prod.snd ((blockSiteEquiv hG hT).injective h))
      rw [rotateSite_of_ne A hA _ _ hne, rotateSite_of_ne A hA _ _ (fun h => hk (Sum.inl.inj h)),
        blockSiteEquiv_apply]
      rfl

private theorem blockConfig_rotate_else {n : ℕ} (X : TorusChain) (g : ℕ → StepGrid) (i : ℕ)
    (hG : (g i).IsLawful) (hT : (X.per i).IsCoarse (g i) (X.per (i + 1)))
    {Y Y' : X.Grp (i + 1)} (hY : Y' ≠ Y) (u : (g i).block)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) (t : ℝ) :
    blockConfig X g i Y' (rotateSite (blockSiteEquiv hG hT (Y, u)) A hA t q) V =
      blockConfig X g i Y' q V := by
  funext k
  cases k with
  | inr k => rfl
  | inl k =>
    change rotateSite (blockSiteEquiv hG hT (Y, u)) A hA t q
        ((X.per i).siteOf (g i) (X.per (i + 1)) Y' k) = _
    rw [← blockSiteEquiv_apply hG hT (Y', k)]
    have hne : blockSiteEquiv hG hT (Y', k) ≠ blockSiteEquiv hG hT (Y, u) :=
      fun h => hY (congrArg Prod.fst ((blockSiteEquiv hG hT).injective h))
    rw [rotateSite_of_ne A hA _ _ hne, blockSiteEquiv_apply]
    rfl

private theorem ambientBlock_smooth {n : ℕ} (hBlock : BlockKernel.Stmt) (hn : 2 ≤ n)
    (g : StepGrid) (b : ℝ) (A : ℕ → ℝ) (hg : g.IsRegular A) (hb : 0 < b) :
    ContDiff ℝ 1 (ambientBlock (n := n) g b) := by
  have hh : ContDiff ℝ 1 (fun p : (g.block → Amb n) × Amb n =>
      g.blockKernel b (fun k => if hk : k ∈ g.block then p.1 ⟨k, hk⟩ else 0) p.2) :=
    ((hBlock n g A b hn hg hb).1).of_le (by simp)
  have h1 : ContDiff ℝ 1 (fun p : g.block ⊕ Unit → Amb n => fun k => p (.inl k)) :=
    contDiff_pi.mpr fun k =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : g.block ⊕ Unit => Amb n)
        (.inl k)).contDiff
  have h2 : ContDiff ℝ 1 (fun p : g.block ⊕ Unit → Amb n => p (.inr ())) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : g.block ⊕ Unit => Amb n)
      (.inr ())).contDiff
  let M (p : g.block ⊕ Unit → Amb n) := ((fun k : g.block => p (.inl k)), p (.inr ()))
  let F (p : (g.block → Amb n) × Amb n) :=
    g.blockKernel b (fun k => if hk : k ∈ g.block then p.1 ⟨k, hk⟩ else 0) p.2
  have he : ambientBlock (n := n) g b = F ∘ M := by rfl
  rw [he]
  exact hh.comp (h1.prodMk h2)

private theorem blockLogCurve {G : Type*} [Fintype G] {n : ℕ} {F : (G → Amb n) → ℝ}
    (hF : Differentiable ℝ F) (q : Config G n) (hF₀ : 0 < F (ambientConfig q))
    (j : G) (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) :
    HasDerivAt (fun t => Real.log (F (ambientConfig (rotateSite j A hA t q))))
      (locWordDeriv [(j, A)] (fun p => Real.log (F (ambientConfig p))) q) 0 := by
  have hQ := (curveDensityDerivative hF q j A hA).log
    (by simpa only [rotateSite_zero] using hF₀.ne')
  have he := locWordDeriv_eq_of_hasDeriv j A hA (fun p => Real.log (F (ambientConfig p))) q _ hQ
  rw [he]
  exact hQ

theorem transitionLogDerivative {n : ℕ} (hBlock : BlockKernel.Stmt) (hn : 2 ≤ n)
    (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ) (i : ℕ) (Areg : ℕ → ℝ)
    (hg : (g i).IsRegular Areg) (hb : 0 < b i)
    (hT : (X.per i).IsCoarse (g i) (X.per (i + 1)))
    (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) (j : X.Grp i)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) :
    ∃ u : (g i).block, ∃ Q : Config ((g i).block ⊕ Unit) n,
      HasDerivAt (fun t => Real.log (X.locTransition g b i (rotateSite j A hA t q) V))
        (locWordDeriv [(.inl u, A)] (fun p => Real.log (ambientBlock (g i) (b i)
          (ambientConfig p))) Q) 0 := by
  classical
  let E := blockSiteEquiv hg.lawful hT
  obtain ⟨⟨Y, u⟩, rfl⟩ := E.surjective j
  let Q := blockConfig X g i Y q V
  let F := ambientBlock (n := n) (g i) (b i)
  have hFs : ContDiff ℝ 1 F := ambientBlock_smooth hBlock hn (g i) (b i) Areg hg hb
  have hpos (q' : Config (X.Grp i) n) (Z : X.Grp (i + 1)) :
      0 < F (ambientConfig (blockConfig X g i Z q' V)) := by
    rw [show F (ambientConfig (blockConfig X g i Z q' V)) = _ from
      ambientBlock_onSpins X g b i Z q' V]
    exact ((hBlock n (g i) Areg (b i) hn hg hb).2
      (fun k => q' ((X.per i).siteOf (g i) (X.per (i + 1)) Z k))).1 (V Z)
  let a := locWordDeriv [(.inl u, A)] (fun p => Real.log (F (ambientConfig p))) Q
  have hQ' : HasDerivAt (fun t => Real.log (F (ambientConfig (rotateSite (.inl u) A hA t Q))))
      a 0 := blockLogCurve (hFs.differentiable (by simp)) Q (hpos q Y) (.inl u) A hA
  have hd (Z : X.Grp (i + 1)) :
      HasDerivAt (fun t => Real.log (F (ambientConfig (blockConfig X g i Z
        (rotateSite (E (Y, u)) A hA t q) V)))) (if Z = Y then a else 0) 0 := by
    by_cases hZ : Z = Y
    · subst Z
      simpa only [ite_true, E, blockConfig_rotate X g i hg.lawful hT, Q] using hQ'
    · rw [ite_eq_right (fun h' => (hZ h').elim)]
      simpa only [E, blockConfig_rotate_else X g i hg.lawful hT hZ] using
        hasDerivAt_const 0 (Real.log (F (ambientConfig (blockConfig X g i Z q V))))
  refine ⟨u, Q, ?_⟩
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun Z _ => hd Z
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hs
  convert hs using 1
  funext t
  unfold TorusChain.locTransition
  rw [← show (∏ Z, F (ambientConfig (blockConfig X g i Z
    (rotateSite (E (Y, u)) A hA t q) V))) = _ from
      Finset.prod_congr rfl fun Z _ => ambientBlock_onSpins X g b i Z _ V]
  exact Real.log_prod fun Z _ => (hpos _ Z).ne'

end

end SigmaModel.LocFreeMoment

