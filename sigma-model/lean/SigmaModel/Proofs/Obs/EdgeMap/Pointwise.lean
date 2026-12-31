module

public import SigmaModel.Proofs.Obs.Trace.RowEstimates
public import SigmaModel.Proofs.Drift.MapRegularity.Localization
public import SigmaModel.Proofs.Tools.Kernels.BlockColumns
public import SigmaModel.Proofs.Obs.FreeStep.Grid
public import SigmaModel.Proofs.Bg.Kernels.Fourier.BlockFourier
public import SigmaModel.Proofs.Lift.FlatCost.PolySupport

/-! From exponential pointwise estimates to row and column sums in coarse units
(L973, L982, L6738). -/

public section

open scoped Matrix

namespace SigmaModel.ObsEdgeMap

/-- The coarse exponential mass is uniform in the side length and fine base point. -/
theorem coarse_exp_sum {g : StepGrid} (hg : g.IsLawful) {a : ℝ} (ha : 0 < a)
    (x : Lattice) :
    Summable (fun Y => Real.exp (-a * (g.centreDist x Y / g.side))) ∧
    (∑' Y, Real.exp (-a * (g.centreDist x Y / g.side))) ≤
      Real.exp a * ∑' z : Lattice, Real.exp (-a * euclNorm z) := by
  let f (z : Lattice) := Real.exp (-a * euclNorm z)
  let e := Equiv.subRight (g.index x)
  have hf : Summable f := DriftMapRegularity.summable_exp_lattice ha
  have hs : Summable (fun Y => f (e Y)) := e.summable_iff.mpr hf
  have hb (Y : Lattice) : Real.exp (-a * (g.centreDist x Y / g.side)) ≤
      Real.exp a * f (e Y) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hd := ObsTrace.ancestor_distance g hg x x Y
    rw [sub_self, show euclNorm (0 : Lattice) = 0 by simp [euclNorm],
      zero_div, add_zero] at hd
    change -a * (g.centreDist x Y / g.side) ≤ a + -a * euclNorm (Y - g.index x)
    linarith only [mul_le_mul_of_nonneg_left hd ha.le]
  have hs' := (hs.mul_left (Real.exp a)).of_nonneg_of_le (fun _ => Real.exp_nonneg _) hb
  refine ⟨hs', (hs'.tsum_le_tsum hb (hs.mul_left (Real.exp a))).trans_eq ?_⟩
  rw [tsum_mul_left, e.tsum_eq f]

/-- A pointwise exponential bound gives a row norm at half the exponent, including
a finite set of column labels. -/
theorem coarse_pointwise_row {g : StepGrid} (hg : g.IsLawful) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) {J : Type} [Fintype J] (x : Lattice)
    (f : Lattice × J → ℝ)
    (hf : ∀ y, |f y| ≤ b * Real.exp (-(2*a) * (g.centreDist x y.1 / g.side))) :
    Summable (fun y => Real.exp (a * (g.centreDist x y.1 / g.side)) * ‖f y‖) ∧
    (∑' y, Real.exp (a * (g.centreDist x y.1 / g.side)) * ‖f y‖) ≤
      (Fintype.card J : ℝ) * b * (Real.exp a * ∑' z : Lattice, Real.exp (-a * euclNorm z)) := by
  let v (y : Lattice) := Real.exp (-a * (g.centreDist x y / g.side))
  let W (y : Lattice × J) := b * v y.1
  have hv := coarse_exp_sum hg ha x
  have hw : Summable W := by
    have h : Summable (fun y : Lattice × J => v y.1 * (1 : ℝ)) :=
      hv.1.mul_of_nonneg (Summable.of_finite) (fun _ => Real.exp_nonneg _) (fun _ => zero_le_one)
    exact (h.mul_left b).congr (fun y => by simp [W])
  have hle (y : Lattice × J) :
      Real.exp (a * (g.centreDist x y.1 / g.side)) * ‖f y‖ ≤ W y := by
    rw [Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (hf y) (Real.exp_nonneg _)).trans_eq ?_
    dsimp only [W, v]
    rw [mul_comm _ (b * _), mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hs := hw.of_nonneg_of_le (fun _ => by positivity) hle
  refine ⟨hs, (hs.tsum_le_tsum hle hw).trans ?_⟩
  rw [hw.tsum_prod]
  simp only [W, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, tsum_mul_left]
  rw [mul_assoc (↑(Fintype.card J) * b) (Real.exp a)]
  exact mul_le_mul_of_nonneg_left hv.2 (by positivity : 0 ≤ (Fintype.card J : ℝ) * b)

/-- Regular lattice cells contain precisely the square of the side many residues. -/
theorem grid_card {g : StepGrid} (hg : g.IsLawful) : g.block.card = g.side ^ 2 := by
  rw [(Bg.GridDigits.proof g.mat (FreeStep.grid_det_ne hg)).2 g.block
    (FreeStep.block_digits hg), FreeStep.grid_det hg]
  simp

/-- Covariant pointwise estimates give the volume factor for the column bound. -/
theorem coarse_kernel_of_pointwise {g : StepGrid} (hg : g.IsLawful) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) {I J : Type} [Fintype I] [Fintype J]
    (K : Lattice × I → Lattice × J → ℝ)
    (hK : ∀ x y, |K x y| ≤ b * Real.exp (-(2*a) * (g.centreDist x.1 y.1 / g.side)))
    (hc : ∀ x y Z, K (x.1 + g.mat *ᵥ Z,x.2) (y.1 + Z,y.2) = K x y) :
    let r := (Fintype.card J : ℝ) * b *
      (Real.exp a * ∑' z : Lattice, Real.exp (-a * euclNorm z))
    KernelLe (fun x y => g.centreDist x.1 y.1 / g.side) a K r
      ((g.side : ℝ)^2 * (Fintype.card I : ℝ) * r) := by
  let r := (Fintype.card J : ℝ) * b *
    (Real.exp a * ∑' z : Lattice, Real.exp (-a * euclNorm z))
  let W (x : Lattice × I) (y : Lattice × J) :=
    Real.exp (a * (g.centreDist x.1 y.1 / g.side)) * ‖K x y‖
  have hr (x : Lattice × I) : Summable (W x) ∧ (∑' y, W x y) ≤ r :=
    coarse_pointwise_row hg ha hb x.1 (K x) (hK x)
  have hp : Periods.plane.IsCoarse g Periods.plane := by
    intro x
    change x = 0 ↔ ∃ Y : Lattice, Y = 0 ∧ x = g.mat *ᵥ Y
    constructor
    · rintro rfl; exact ⟨0,rfl,by simp⟩
    · rintro ⟨Y,rfl,hY⟩; simpa using hY
  have hcov (x : Lattice × I) (y : Lattice × J) (Z : Lattice) :
      W (x.1 + Periods.plane.proj (g.mat *ᵥ Z),x.2)
        (y.1 + Periods.plane.proj Z,y.2) = W x y := by
    change W (x.1 + g.mat *ᵥ Z,x.2) (y.1 + Z,y.2) = W x y
    simp only [W, hc, LiftFlat.centreDist_shift]
  refine ⟨hr, fun y => ?_⟩
  obtain ⟨hs,hb'⟩ := Tools.column_sum_le_of_block_covariant_tagged hg hp W
    (fun _ _ => by dsimp [W]; positivity) hcov hr y
  rw [grid_card hg, Nat.cast_pow] at hb'
  exact ⟨hs,hb'⟩

end SigmaModel.ObsEdgeMap
