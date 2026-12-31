module

public import SigmaModel.Proofs.Obs.Isometry.Convolution
public import SigmaModel.Proofs.Tools.Kernels.BlockColumns
public import SigmaModel.Proofs.Obs.Energy.PrecisionKernel
public import SigmaModel.Proofs.Obs.Grid.Geometry
public import SigmaModel.Proofs.Obs.TorusStep.Grid
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Mixed fine/coarse weighted kernel estimates (Isometry, L982, L990–L1000,
L1006).
-/

public section

namespace SigmaModel.ObsIsometry

open Bg ObsFold ObsEdgeLift
open scoped Matrix

/-- Kernel bounds transfer along an inequality of the weighted costs. -/
theorem cost_weaken {X Y : Type} {K : X → Y → ℝ} {d d' : X → Y → ℝ}
    {a a' r c : ℝ} (h : KernelLe d a K r c) (he : ∀ x y, a' * d' x y ≤ a * d x y) :
    KernelLe d' a' K r c := by
  constructor
  · intro x
    have hle (y : Y) : Real.exp (a' * d' x y) * ‖K x y‖ ≤
        Real.exp (a * d x y) * ‖K x y‖ :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (he x y)) (norm_nonneg _)
    have hs := (h.1 x).1.of_nonneg_of_le (fun _ => by positivity) hle
    exact ⟨hs, (hs.tsum_le_tsum hle (h.1 x).1).trans (h.1 x).2⟩
  · intro y
    have hle (x : X) : Real.exp (a' * d' x y) * ‖K x y‖ ≤
        Real.exp (a * d x y) * ‖K x y‖ :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (he x y)) (norm_nonneg _)
    have hs := (h.2 y).1.of_nonneg_of_le (fun _ => by positivity) hle
    exact ⟨hs, (hs.tsum_le_tsum hle (h.2 y).1).trans (h.2 y).2⟩

/-- A product estimate in a common metric coordinate, allowing labels or repeated
positions in each of the three index types. -/
theorem position_mul {X Y Z : Type} (f : X → ℂ) (g : Y → ℂ) (h : Z → ℂ)
    {a r c s t : ℝ} {K : X → Y → ℝ} {J : Y → Z → ℝ}
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hc : 0 ≤ c) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hK : KernelLe (fun x y => ‖f x - g y‖) a K r c)
    (hJ : KernelLe (fun y z => ‖g y - h z‖) a J s t) :
    KernelLe (fun x z => ‖f x - h z‖) a (kerMul K J) (r * s) (c * t) :=
  (KernelProduct.proof X Y Z ℝ _ _ _ a K J r c s t ha hr hc hs ht
    (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
    (fun x y z => by
      rw [show f x - h z = (f x - g y) + (g y - h z) by abel]
      exact norm_add_le _ _) hK hJ).2

@[expose] noncomputable def finePlace (g : StepGrid) (x : Lattice) : ℂ :=
  latticePoint x / (g.side : ℝ)

@[expose] noncomputable def coarsePlace (g : StepGrid) (Y : Lattice) : ℂ :=
  ((g.centre Y 0 : ℂ) + (g.centre Y 1 : ℂ) * Complex.I) / (g.side : ℝ)

theorem finePlace_dist {g : StepGrid} (hg : g.IsLawful) (x y : Lattice) :
    ‖finePlace g x - finePlace g y‖ = euclNorm (x - y) / g.side := by
  have hl : 0 < (g.side : ℝ) := by exact_mod_cast hg.side_pos
  rw [finePlace, finePlace, ← sub_div, norm_div, norm_latticePoint,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]

theorem mixedPlace_dist {g : StepGrid} (hg : g.IsLawful) (x Y : Lattice) :
    ‖finePlace g x - coarsePlace g Y‖ = g.centreDist x Y / g.side := by
  have hl : 0 < (g.side : ℝ) := by exact_mod_cast hg.side_pos
  rw [finePlace, coarsePlace, ← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hl]
  congr 1
  rw [Complex.norm_def, Complex.normSq_apply, StepGrid.centreDist]
  congr 1
  simp [latticePoint, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im]
  ring

theorem coarsePlace_dist {g : StepGrid} (hg : g.IsLawful) (Y Z : Lattice) :
    ‖coarsePlace g Y - coarsePlace g Z‖ = euclNorm (Y - Z) := by
  have hl : 0 < (g.side : ℝ) := by exact_mod_cast hg.side_pos
  have he : coarsePlace g Y - coarsePlace g Z =
      latticePoint (g.mat *ᵥ (Y - Z)) / (g.side : ℝ) := by
    rw [coarsePlace, coarsePlace, ← sub_div, Matrix.mulVec_sub]
    congr 1
    unfold latticePoint StepGrid.centre
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im]
  rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl,
    ← sub_zero (latticePoint _), ← show latticePoint 0 = 0 by simp [latticePoint],
    norm_latticePoint, sub_zero, ObsTorus.norm_mat hg]
  exact mul_div_cancel_left₀ _ (ne_of_gt hl)

/-- Combine the two fine direction tags in the bounds of EdgeMap. -/
theorem edgeMap_full {g : StepGrid} {T : EdgeOf Lattice → EdgeOf Lattice → ℝ}
    {a B : ℝ} (h : EdgeMapBound g T a B) (ds : List (Fin 2))
    (hd : ds.length ≤ 1) :
    KernelLe (fun e f : EdgeOf Lattice => g.centreDist e.1 f.1 / g.side) a
      (fun e f => latticeDiff ds (fun x => T (x, e.2) f) e.1)
      (B / (g.side : ℝ) ^ (1 + ds.length)) (2 * (B * g.side)) := by
  constructor
  · intro e
    exact (h ds hd e.2).1 e.1
  · intro f
    let w (p : Lattice × Fin 2) :=
      Real.exp (a * (g.centreDist p.1 f.1 / g.side)) *
        ‖latticeDiff ds (fun x => T (x, p.2) f) p.1‖
    let E := Equiv.prodComm (Fin 2) Lattice
    have hs : Summable (w ∘ E) :=
      (summable_prod_of_nonneg (fun _ => by dsimp [w, E]; positivity)).mpr
        ⟨fun i => ((h ds hd i).2 f).1, Summable.of_finite⟩
    refine ⟨E.summable_iff.mp hs, ?_⟩
    change (∑' p, w p) ≤ _
    rw [← E.tsum_eq]
    change (∑' p, (w ∘ E) p) ≤ _
    rw [hs.tsum_prod, tsum_fintype, Fin.sum_univ_two]
    have hh := add_le_add ((h ds hd 0).2 f).2 ((h ds hd 1).2 f).2
    change (∑' z, (w ∘ E) (0, z)) + (∑' z, (w ∘ E) (1, z)) ≤ _ at hh
    simpa only [two_mul] using hh

theorem block_card_bound {g : StepGrid} (hg : g.IsLawful) :
    (g.block.card : ℝ) ≤ 25 * (g.side : ℝ) ^ 2 := by
  have h := ObsEnergy.block_card_le hg
  rw [Fintype.card_coe] at h
  have he : (ObsEnergy.blockBox g.side).card = (4 * g.side + 1) ^ 2 := by
    simp [ObsEnergy.blockBox, Pi.card_Icc, Int.card_Icc]
    omega
  rw [he] at h
  have h' : (g.block.card : ℝ) ≤ (4 * (g.side : ℝ) + 1) ^ 2 := by exact_mod_cast h
  have h1 : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  refine h'.trans ?_
  have h2 : 4 * (g.side : ℝ) + 1 ≤ 5 * (g.side : ℝ) := by linarith
  nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 4 * (g.side : ℝ) + 1) h2 2]

end SigmaModel.ObsIsometry
