module

public import SigmaModel.Proofs.Obs.Isometry.MixedBounds
public import SigmaModel.Proofs.Obs.Isometry.RowFactor
public import SigmaModel.Proofs.Obs.Isometry.FactorSymmetry
public import SigmaModel.Proofs.Obs.Isometry.FineCurl
public import SigmaModel.Proofs.Obs.Grid.IndexSpread

/-!
# Coarse curl divisions of fine-to-coarse rows with uniform column sums
(Isometry, L990–L993).
-/

public section

namespace SigmaModel.ObsIsometry

open Bg ObsFold
open scoped Matrix

theorem row_offset {X : Type} {f : X → ℝ} {d e : X → ℝ} {a r s : ℝ}
    (ha : 0 ≤ a) (he : ∀ x, e x ≤ d x + s)
    (h : Summable (fun x => Real.exp (a * d x) * ‖f x‖) ∧
      (∑' x, Real.exp (a * d x) * ‖f x‖) ≤ r) :
    Summable (fun x => Real.exp (a * e x) * ‖f x‖) ∧
      (∑' x, Real.exp (a * e x) * ‖f x‖) ≤ Real.exp (a * s) * r := by
  have hle (x : X) : Real.exp (a * e x) * ‖f x‖ ≤
      Real.exp (a * s) * (Real.exp (a * d x) * ‖f x‖) := by
    rw [← mul_assoc, ← Real.exp_add, ← mul_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by simpa [add_comm] using he x) ha)) (norm_nonneg _)
  have hs := (h.1.mul_left (Real.exp (a * s))).of_nonneg_of_le
    (fun _ => by positivity) hle
  refine ⟨hs, (hs.tsum_le_tsum hle (h.1.mul_left _)).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left h.2 (Real.exp_pos _).le

theorem anchor_distances {g : StepGrid} (hg : g.IsLawful) (x Y : Lattice) :
    euclNorm (g.index x - Y) ≤ g.centreDist x Y / g.side + 1 ∧
      g.centreDist x Y / g.side ≤ euclNorm (g.index x - Y) + 1 := by
  have hL : 0 < (g.side : ℝ) := by exact_mod_cast hg.side_pos
  have hnear := (IndexSpread.proof g hg x x).2.1
  have hn : ‖finePlace g x - coarsePlace g (g.index x)‖ ≤ 1 := by
    rw [mixedPlace_dist hg]
    exact (div_le_one hL).mpr hnear
  have hn' : ‖coarsePlace g (g.index x) - finePlace g x‖ ≤ 1 := by
    rw [norm_sub_rev]; exact hn
  constructor
  · rw [← coarsePlace_dist hg, ← mixedPlace_dist hg]
    have ht := norm_sub_le (coarsePlace g (g.index x) - finePlace g x)
      (coarsePlace g Y - finePlace g x)
    have he : (coarsePlace g (g.index x) - finePlace g x) -
        (coarsePlace g Y - finePlace g x) = coarsePlace g (g.index x) - coarsePlace g Y := by abel
    rw [he, norm_sub_rev (coarsePlace g Y) (finePlace g x)] at ht
    linarith
  · rw [← mixedPlace_dist hg, ← coarsePlace_dist hg]
    have ht := norm_sub_le (finePlace g x - coarsePlace g (g.index x))
      (coarsePlace g Y - coarsePlace g (g.index x))
    have he : (finePlace g x - coarsePlace g (g.index x)) -
        (coarsePlace g Y - coarsePlace g (g.index x)) = finePlace g x - coarsePlace g Y := by abel
    rw [he, norm_sub_rev (coarsePlace g Y) (coarsePlace g (g.index x))] at ht
    linarith

theorem centreDist_translate (g : StepGrid) (x Y Z : Lattice) :
    g.centreDist (x + g.mat *ᵥ Z) (Y + Z) = g.centreDist x Y := by
  unfold StepGrid.centreDist StepGrid.centre
  simp only [Matrix.mulVec_add, Pi.add_apply, Int.cast_add]
  congr 1
  ring

theorem plane_coarse (g : StepGrid) : Periods.IsCoarse g Periods.plane Periods.plane := by
  intro x
  simp [Periods.plane]

theorem block_column_bound {g : StepGrid} (hg : g.IsLawful)
    {a R : ℝ} {J : Lattice → Lattice → ℝ} (hR : 0 ≤ R)
    (hcov : ∀ x Y Z, J (x + g.mat *ᵥ Z) (Y + Z) = J x Y)
    (hrow : ∀ x, Summable (fun Y => Real.exp (a * (g.centreDist x Y / g.side)) * ‖J x Y‖) ∧
      (∑' Y, Real.exp (a * (g.centreDist x Y / g.side)) * ‖J x Y‖) ≤ R) :
    KernelLe (fun x Y => g.centreDist x Y / g.side) a J R (25 * (g.side : ℝ)^2 * R) := by
  let K (x Y : Lattice) := Real.exp (a * (g.centreDist x Y / g.side)) * ‖J x Y‖
  refine ⟨hrow, fun Y => ?_⟩
  have hh := Tools.column_sum_le_of_block_covariant hg (plane_coarse g) K
    (fun _ _ => by dsimp [K]; positivity) (fun x Y Z => by
      change K (x + g.mat *ᵥ Z) (Y + Z) = K x Y
      simp only [K, centreDist_translate, hcov]) hrow Y
  exact ⟨hh.1, hh.2.trans (mul_le_mul_of_nonneg_right (block_card_bound hg) hR)⟩

/-- A row curl factor for a block-covariant kernel, with the correct factor
of the block area in its column budget. The input row bound may itself
contain inverse powers of the side. -/
theorem mixed_curl_factor (a : ℝ) (ha : 0 < a) :
    ∃ (D : (Lattice → Fin 2 → ℝ) → Lattice → ℝ) (b C : ℝ), 0 < b ∧ 0 < C ∧
      ∀ (g : StepGrid), g.IsLawful → ∀ (K : Lattice → EdgeOf Lattice → ℝ) (R : ℝ),
      0 ≤ R → AbsBound K →
      (∀ x, Summable (fun e => Real.exp (a * (g.centreDist x e.1 / g.side)) * ‖K x e‖) ∧
        (∑' e, Real.exp (a * (g.centreDist x e.1 / g.side)) * ‖K x e‖) ≤ R) →
      kerMul K (gradKer unitStep) = 0 →
      (∀ x e Z, K (x + g.mat *ᵥ Z) (e.1 + Z, e.2) = K x e) →
      let J := fun x y => D (fun z i => K x (g.index x + z, i)) (y - g.index x)
      kerMul J curlKer = K ∧
        KernelLe (fun x Y => g.centreDist x Y / g.side) b J
          (C * R) (25 * (g.side : ℝ)^2 * (C * R)) ∧
        ∀ x Y Z, J (x + g.mat *ᵥ Z) (Y + Z) = J x Y := by
  obtain ⟨D, b, C, hb, hC, hD, _⟩ := kernel_curl_factor a ha
  refine ⟨D, b, Real.exp b * C * Real.exp a, hb, by positivity, ?_⟩
  intro g hg K R hR hK hrow hz hcov
  let J (x y : Lattice) := D (fun z i => K x (g.index x + z, i)) (y - g.index x)
  have he (x : Lattice) := row_offset ha.le
    (fun e : EdgeOf Lattice => (anchor_distances hg x e.1).1) (hrow x)
  obtain ⟨hf, hr⟩ := hD Lattice g.index K (Real.exp (a * 1) * R) hK he hz
  have hr' (x : Lattice) := row_offset hb.le
    (fun Y => (anchor_distances hg x Y).2) (hr x)
  have hrow' : ∀ x, Summable (fun Y => Real.exp (b * (g.centreDist x Y / g.side)) * ‖J x Y‖) ∧
      (∑' Y, Real.exp (b * (g.centreDist x Y / g.side)) * ‖J x Y‖) ≤
        (Real.exp b * C * Real.exp a) * R := by
    intro x
    simpa only [J, mul_one, mul_assoc] using hr' x
  have hs (x : Lattice) : Summable (J x) := by
    apply Summable.of_norm
    apply (hrow' x).1.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro y
    exact le_mul_of_one_le_left (norm_nonneg _)
      (Real.one_le_exp (mul_nonneg hb.le (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))))
  have hc (x Y Z : Lattice) : J (x + g.mat *ᵥ Z) (Y + Z) = J x Y := by
    let eY := Equiv.addRight Z
    let eE := (Equiv.addRight Z).prodCongr (Equiv.refl (Fin 2))
    have h := factor_equivariant (J := J) (J' := J) (K := K) (K' := K)
      (fun x => x + g.mat *ᵥ Z) eY eE (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (fun _ => one_mul _) (fun _ => one_mul _) (fun _ => one_mul _)
      (fun _ => norm_one) hs hs hf hf
      (fun y e => by simpa only [one_mul] using
        (show curlKer (eY y) (eE e) = curlKer y e from curl_translate y e.1 Z e.2))
      (fun x e => by simpa only [one_mul] using
        (show K (x + g.mat *ᵥ Z) (eE e) = K x e from hcov x e Z)) x Y
    change J (x + g.mat *ᵥ Z) (Y + Z) = 1 * 1 * J x Y at h
    simpa only [one_mul] using h
  exact ⟨hf, block_column_bound hg (by positivity) hc hrow', hc⟩

end SigmaModel.ObsIsometry
