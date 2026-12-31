module

public import SigmaModel.Proofs.Obs.Energy.BlockPaths
public import SigmaModel.Proofs.Obs.Energy.BlockSites
import SigmaModel.Proofs.Bg.Kernels.Resolvent.BlockPoincare
import Mathlib.Tactic.Ring

/-! Block Poincaré on period quotients for `PrecisionBounds` (L1239–L1242). -/

public section

open scoped Matrix

namespace SigmaModel.ObsEnergy

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  {g : StepGrid} {T : Periods G} {T' : Periods G'}

/-- The forward difference of a real field across a torus edge. -/
@[expose] def edgeDiff (T : Periods G) (f : G → ℝ) (e : EdgeOf G) : ℝ :=
  f (e.1 + T.step e.2) - f e.1

private theorem block_edge_step (hg : g.IsLawful) (hT : T.IsCoarse g T') (Y : G')
    (e : BlockEdge g) :
    blockSiteEquiv hg hT (Y, (blockEnds e).2) =
      blockSiteEquiv hg hT (Y, (blockEnds e).1) + T.step e.val.2 := by
  simp only [blockSiteEquiv_apply, blockEnds, Periods.siteOf, Periods.step, ← map_add]
  rw [add_assoc]

private theorem block_comparison {n N E m : ℝ} (hn : 0 ≤ n) (hN : 1 ≤ N)
    (hle : n ≤ N) (hE : 0 ≤ E) :
    2 * n * (n * E + m ^ 2) ≤ 2 * N ^ 2 * (E + m ^ 2) := by
  have hN' : 0 ≤ N := zero_le_one.trans hN
  calc
    _ ≤ 2 * N * (N * E + m ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hle zero_le_two)
        (add_le_add (mul_le_mul_of_nonneg_right hle hE) le_rfl) (by positivity) (by positivity)
    _ = 2 * N ^ 2 * (E + m ^ 2) - (2 * N * (N - 1)) * m ^ 2 := by ring
    _ ≤ _ := sub_le_self _ (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hN))
      (sq_nonneg _))

private theorem real_block_poincare {A : ℕ → ℝ} (hg : g.IsRegular A) (F : g.block → ℝ) :
    (∑ k : g.block, F k ^ 2) ≤ 2 * (Fintype.card g.block : ℝ) *
      ((Fintype.card g.block : ℝ) * ∑ e : BlockEdge g,
        (F (blockEnds e).1 - F (blockEnds e).2) ^ 2) +
        2 * (Fintype.card g.block : ℝ) * (∑ k : g.block, g.weight k * F k) ^ 2 := by
  classical
  have hp := (Bg.BlockPoincare.proof g.block (BlockEdge g) ℝ blockEnds
    (Fintype.card g.block) (fun k => g.weight k)
    (fun k => grid_weight_nonneg hg k) (grid_weight_sum hg) (block_paths hg) F).2
  simpa only [Real.norm_eq_abs, sq_abs, smul_eq_mul, mul_add] using hp

private theorem sum_block_poincare {A : ℕ → ℝ} (hg : g.IsRegular A)
    (hT : T.IsCoarse g T') (f : G → ℝ) {N : ℝ} (hN : 1 ≤ N)
    (hcard : (Fintype.card g.block : ℝ) ≤ N) (Y : G') :
    (∑ k : g.block, f (blockSiteEquiv hg.lawful hT (Y, k)) ^ 2) ≤
      2 * N ^ 2 *
        ((∑ e : BlockEdge g, edgeDiff T f
          (blockSiteEquiv hg.lawful hT (Y, e.val.1), e.val.2) ^ 2) +
          (∑ k : g.block, g.weight k * f (blockSiteEquiv hg.lawful hT (Y, k))) ^ 2) := by
  classical
  let F (k : g.block) := f (blockSiteEquiv hg.lawful hT (Y, k))
  let d (e : BlockEdge g) :=
    edgeDiff T f (blockSiteEquiv hg.lawful hT (Y, e.val.1), e.val.2)
  have he (e : BlockEdge g) : (F (blockEnds e).1 - F (blockEnds e).2) ^ 2 = d e ^ 2 := by
    have happly : F (blockEnds e).2 =
        f (blockSiteEquiv hg.lawful hT (Y, (blockEnds e).1) + T.step e.val.2) :=
      congrArg f (block_edge_step hg.lawful hT Y e)
    rw [happly]
    dsimp only [F, d, edgeDiff, blockEnds]
    ring
  have hp := real_block_poincare hg F
  simp only [he, ← mul_add] at hp
  exact hp.trans (block_comparison (Nat.cast_nonneg _) hN hcard
    (Finset.sum_nonneg fun e _ => sq_nonneg (d e)))

private theorem sum_grouped {X Y R I J : Type} [Fintype I] [Fintype J]
    (site : Y × I ≃ X) (edge : Y × J ↪ R) (a : X → ℝ) (b : R → ℝ) (q : Y → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (ha : Summable a) (hb : Summable b) (hq : Summable q)
    (hb₀ : ∀ e, 0 ≤ b e)
    (h : ∀ Y, (∑ k : I, a (site (Y, k))) ≤ M * ((∑ e : J, b (edge (Y, e))) + q Y)) :
    (∑' x, a x) ≤ M * ((∑' e, b e) + ∑' Y, q Y) := by
  classical
  have hss : Summable (fun p : Y × I => a (site p)) := ha.comp_injective site.injective
  have hed : Summable (fun p : Y × J => b (edge p)) := hb.comp_injective edge.injective
  have hb_le := Summable.tsum_le_tsum_of_inj edge edge.injective
    (fun e _ => hb₀ e) (fun _ => le_rfl) hed hb
  rw [hed.tsum_prod] at hb_le
  simp only [tsum_fintype] at hb_le
  have hsites : Summable (fun Y => ∑ k : I, a (site (Y, k))) := by
    simpa only [tsum_fintype] using hss.prod
  have hedges : Summable (fun Y => ∑ e : J, b (edge (Y, e))) := by
    simpa only [tsum_fintype] using hed.prod
  have hh := hsites.tsum_le_tsum h ((hedges.add hq).mul_left M)
  rw [tsum_mul_left, hedges.tsum_add hq] at hh
  rw [← site.tsum_eq a, hss.tsum_prod]
  simp only [tsum_fintype]
  exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add hb_le le_rfl) hM)

/-- The gradient and block average control every square-summable field for which their
images are square summable. -/
theorem grid_coercivity {A : ℕ → ℝ} (hg : g.IsRegular A) (hT : T.IsCoarse g T')
    {N : ℝ} (hN : 1 ≤ N) (hcard : (Fintype.card g.block : ℝ) ≤ N)
    (f : G → ℝ) (hf : Summable fun x => f x ^ 2)
    (hd : Summable fun e => edgeDiff T f e ^ 2) (q : G' → ℝ)
    (hq : Summable fun Y => q Y ^ 2)
    (hq' : ∀ Y, q Y = ∑ k : g.block, g.weight k * f (blockSiteEquiv hg.lawful hT (Y, k))) :
    (∑' x, f x ^ 2) ≤ 2 * N ^ 2 * ((∑' e, edgeDiff T f e ^ 2) + ∑' Y, q Y ^ 2) := by
  classical
  let site := blockSiteEquiv hg.lawful hT
  let edge (p : G' × BlockEdge g) : EdgeOf G := (site (p.1, p.2.val.1), p.2.val.2)
  have he : Function.Injective edge := by
    rintro ⟨Y, ⟨⟨x, i⟩, hx⟩⟩ ⟨Z, ⟨⟨y, j⟩, hy⟩⟩ h
    obtain ⟨h₀, h₁⟩ := Prod.mk.inj h
    obtain ⟨hY, hx'⟩ := Prod.mk.inj (site.injective h₀)
    change Y = Z at hY
    change x = y at hx'
    change i = j at h₁
    subst Z y j
    rfl
  refine sum_grouped site ⟨edge, he⟩ (fun x => f x ^ 2) (fun e => edgeDiff T f e ^ 2)
    (fun Y => q Y ^ 2) (by positivity) hf hd hq (fun _ => sq_nonneg _) ?_
  intro Y
  rw [hq']
  exact sum_block_poincare hg hT f hN hcard Y

end SigmaModel.ObsEnergy
