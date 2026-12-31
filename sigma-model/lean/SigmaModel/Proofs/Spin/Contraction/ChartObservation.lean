module

public import SigmaModel.Defs.Loc.History
public import SigmaModel.Statements.Bg.Sphere.Basic
public import SigmaModel.Proofs.Obs.Law.BlockKernel

/-!
# Ambient observation cost for SpinCentredContraction

L3297–L3300. The finite product of block kernels has a smooth logarithm
on an open neighbourhood of the pair of spin configurations.
-/

public section

namespace SigmaModel.SpinContraction

private theorem observation_kernel_congr {n : ℕ} (g : StepGrid) (b : ℝ)
    {s t : Lattice → Amb n} (h : ∀ k ∈ g.block, s k = t k) (v : Amb n) :
    g.blockKernel b s v = g.blockKernel b t v := by
  have hm : g.mean s = g.mean t :=
    Finset.sum_congr rfl fun k hk => congrArg (g.weight k • ·) (h k hk)
  let out := fun u : Amb n => Real.exp (-b * ‖v - u‖ ^ 2 / 2) /
    ∫ v' : Sph n, Real.exp (-b * ‖(v' : Amb n) - u‖ ^ 2 / 2) ∂sphUnif n
  have hs : (∑ k ∈ g.block, g.weight k * out (s k)) =
      ∑ k ∈ g.block, g.weight k * out (t k) :=
    Finset.sum_congr rfl fun k hk => congrArg (fun u => g.weight k * out u) (h k hk)
  unfold StepGrid.blockKernel
  dsimp only
  rw [hm]
  change _ + _ * (∑ k ∈ g.block, g.weight k * out (s k)) =
    _ + _ * (∑ k ∈ g.block, g.weight k * out (t k))
  rw [hs]

private noncomputable def blockCost {n : ℕ} (g : StepGrid) (b : ℝ)
    (p : (g.block → Amb n) × Amb n) : ℝ :=
  g.blockKernel b (fun k => if h : k ∈ g.block then p.1 ⟨k, h⟩ else 0) p.2

private def blockRead {I J : Type} {n : ℕ} (g : StepGrid) (site : J → Lattice → I)
    (y : J) (p : (I → Amb n) × (J → Amb n)) : (g.block → Amb n) × Amb n :=
  (fun k => p.1 (site y k.1), p.2 y)

private theorem blockRead_smooth {I J : Type} [Fintype I] [Fintype J] {n : ℕ}
    (g : StepGrid) (site : J → Lattice → I) (y : J) :
    ContDiff ℝ 1 (blockRead (n := n) g site y) := by
  have h₁ : ContDiff ℝ 1 (fun p : (I → Amb n) × (J → Amb n) =>
      fun k : g.block => p.1 (site y k.1)) :=
    contDiff_pi.mpr fun k => (contDiff_apply ℝ (Amb n) (site y k.1)).comp contDiff_fst
  have h₂ : ContDiff ℝ 1 (fun p : (I → Amb n) × (J → Amb n) => p.2 y) :=
    (contDiff_apply ℝ (Amb n) y).comp contDiff_snd
  exact h₁.prodMk h₂

private noncomputable def ambientBlockProduct {I J : Type} [Fintype J] {n : ℕ}
    (site : J → Lattice → I) (g : StepGrid) (b : ℝ)
    (p : (I → Amb n) × (J → Amb n)) : ℝ :=
  ∏ y, blockCost g b (blockRead g site y p)

/-- The observation density viewed as an ambient function of the two fields. -/
noncomputable def ambientTransition {n : ℕ} (X : TorusChain) (g : StepGrid) (b : ℝ)
    (p : (X.Grp 0 → Amb n) × (X.Grp 1 → Amb n)) : ℝ :=
  ambientBlockProduct (fun y k => (X.per 0).siteOf g (X.per 1) y k) g b p

private theorem ambientBlockProduct_smooth {I J : Type} [Fintype I] [Fintype J]
    {n : ℕ} (site : J → Lattice → I) (g : StepGrid) {A : ℕ → ℝ}
    {b : ℝ} (hn : 2 ≤ n) (hg : g.IsRegular A) (hb : 0 < b) :
    ContDiff ℝ 1 (ambientBlockProduct (n := n) site g b) := by
  have hk : ContDiff ℝ 1 (blockCost (n := n) g b) :=
    (BlockKernel.proof n g A b hn hg hb).1.of_le (by simp)
  exact contDiff_prod fun y _ => hk.comp (blockRead_smooth g site y)

theorem ambientTransition_contDiff {n : ℕ} (X : TorusChain) (g : StepGrid) {A : ℕ → ℝ}
    {b : ℝ} (hn : 2 ≤ n) (hg : g.IsRegular A) (hb : 0 < b) :
    ContDiff ℝ 1 (ambientTransition (n := n) X g b) :=
  ambientBlockProduct_smooth (fun y k => (X.per 0).siteOf g (X.per 1) y k) g hn hg hb

theorem ambientTransition_eq {n : ℕ} (X : TorusChain) (g : StepGrid) (b : ℝ)
    (q : Config (X.Grp 0) n) (V : Config (X.Grp 1) n) :
    ambientTransition X g b (Bg.ambientConfig q, Bg.ambientConfig V) =
      X.locTransition (fun _ => g) (fun _ => b) 0 q V := by
  classical
  unfold ambientTransition ambientBlockProduct TorusChain.locTransition
  refine Finset.prod_congr rfl fun y _ => ?_
  unfold blockCost
  apply observation_kernel_congr g b
  intro k hk
  exact dite_eq_left hk

theorem ambientTransition_pos {n : ℕ} (X : TorusChain) (g : StepGrid) {A : ℕ → ℝ}
    {b : ℝ} (hn : 2 ≤ n) (hg : g.IsRegular A) (hb : 0 < b)
    (q : Config (X.Grp 0) n) (V : Config (X.Grp 1) n) :
    0 < ambientTransition X g b (Bg.ambientConfig q, Bg.ambientConfig V) := by
  rw [ambientTransition_eq]
  unfold TorusChain.locTransition
  have hpos := (BlockKernel.proof n g A b hn hg hb).2
  refine Finset.prod_pos fun y _ => ?_
  let s : Lattice → Sph n := fun k => q ((X.per 0).siteOf g (X.per 1) y k)
  change 0 < g.blockKernel b (fun k => (s k : Amb n)) (V y)
  exact (hpos s).1 (V y)

end SigmaModel.SpinContraction
