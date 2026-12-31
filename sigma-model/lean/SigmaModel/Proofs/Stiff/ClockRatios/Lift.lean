module

public import SigmaModel.Statements.Stiff.ClockSupply
public import SigmaModel.Proofs.Pred.ShortestLift.Geometry
import SigmaModel.Proofs.Lift.Chart.Fourier
import SigmaModel.Proofs.Obs.Fold.NormalEquations
import SigmaModel.Proofs.Drift.Schur.CovarianceStructure
import SigmaModel.Proofs.Drift.FiniteSide.Grid
import SigmaModel.Proofs.Pred.FinitePrecision.EqualGrid
import SigmaModel.Proofs.Pred.Prediction.RowProduct
import SigmaModel.Proofs.Pred.WeightedInverse.Uniqueness

/-!
# The lifted reference kernel, for `ClockRatios`

P2:L2995–3032. The affine coefficient of the lifted kernel is continuous in the trial ratio, the
lifted kernel has the symmetries of the square, and on a grid without a remainder the Schur form
of any decaying plane inverse is that of the ordinary covariance.
-/

public section

namespace SigmaModel.ClockRatios

open SigmaModel.Pred SigmaModel.Stiff SigmaModel.Compact ObsFold

/-- A weighted summable kernel has a summable second moment. -/
theorem summable_sq_mul {h : ℝ} (hh : 0 < h) {f : Lattice → ℝ}
    (hf : Summable fun x => |f x| * Real.exp (h * stepNorm x)) :
    Summable fun x => (x 0 : ℝ) ^ 2 * f x := by
  refine Summable.of_norm_bounded (hf.mul_left (2 / h ^ 2)) fun x => ?_
  have h0 : |(x 0 : ℝ)| ≤ (stepNorm x : ℝ) := by
    have h1 : (x 0).natAbs ≤ stepNorm x := by
      unfold stepNorm
      omega
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast h1
  have hn : (0 : ℝ) ≤ stepNorm x := Nat.cast_nonneg _
  have h1 : (x 0 : ℝ) ^ 2 ≤ 2 / h ^ 2 * Real.exp (h * stepNorm x) := by
    have h2 : (x 0 : ℝ) ^ 2 ≤ (stepNorm x : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h0 2
    have he := Real.quadratic_le_exp_of_nonneg (mul_nonneg hh.le hn)
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hh 2)]
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg h), mul_nonneg hh.le hn]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans_eq (by ring)

/-- The sites of the plane within a given graph distance of the origin are finitely many. -/
private theorem finite_ball (N : ℕ) : {y : Lattice | stepNorm y ≤ N}.Finite := by
  have hb : (Set.univ.pi fun _ : Fin 2 => Set.Icc (-(N : ℤ)) N).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine hb.subset fun y hy j _ => ?_
  have h : (y j).natAbs ≤ N := by
    refine le_trans ?_ (show stepNorm y ≤ N from hy)
    unfold stepNorm
    fin_cases j
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_left _ _
  exact ⟨by omega, by omega⟩

/-- A shortest lift vanishes beyond the side of the square. -/
private theorem shortestLift_far {s : ℕ} [NeZero s] (D : Matrix (Site s s) (Site s s) ℝ)
    {y : Lattice} (hy : y ∉ (finite_ball s).toFinset) : shortestLift s D 0 y = 0 := by
  have h : s < stepNorm y := by simpa using hy
  unfold shortestLift
  simp only [sub_zero]
  refine ite_eq_right fun he => ?_
  have := ShortestLift.norm_le_side ((Periods.square s s).proj y)
  omega

/-- The weighted summability of the lifted kernel is that of its main part. -/
theorem summable_referenceLift {s : ℕ} [NeZero s] {h : ℝ} {W : Lattice → ℝ}
    (hW : Summable fun x => |W x| * Real.exp (h * stepNorm x))
    (D : Matrix (Site s s) (Site s s) ℝ) :
    Summable fun x => |referenceLift s W D x| * Real.exp (h * stepNorm x) := by
  have hl : Summable fun y : Lattice =>
      |shortestLift s (D - planeFold s (convKer W)) 0 y| * Real.exp (h * stepNorm y) :=
    summable_of_ne_finset_zero (s := (finite_ball s).toFinset) fun y hy => by
      rw [shortestLift_far _ hy, abs_zero, zero_mul]
  refine (hW.add hl).of_nonneg_of_le (fun _ => by positivity) fun x => ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le

/-- The affine coefficient of the lifted kernel depends continuously on the matrix. -/
theorem continuousOn_affine {s : ℕ} [NeZero s] {W : Lattice → ℝ}
    (hW : Summable fun x => (x 0 : ℝ) ^ 2 * W x) {S : Set ℝ}
    {D : ℝ → Matrix (Site s s) (Site s s) ℝ}
    (hD : ∀ z, ContinuousOn (fun θ => D θ 0 z) S) :
    ContinuousOn (fun θ => driftAffine (referenceLift s W (D θ))) S := by
  let B := (finite_ball s).toFinset
  let ℓ := fun θ => shortestLift s (D θ - planeFold s (convKer W)) 0
  have hzero (θ : ℝ) (y : Lattice) (hy : y ∉ B) : (y 0 : ℝ) ^ 2 * ℓ θ y = 0 := by
    have : ℓ θ y = 0 := shortestLift_far _ hy
    rw [this, mul_zero]
  have he : (fun θ => driftAffine (referenceLift s W (D θ))) =
      fun θ => -((∑' x : Lattice, (x 0 : ℝ) ^ 2 * W x) +
        ∑ y ∈ B, (y 0 : ℝ) ^ 2 * ℓ θ y) / 2 := by
    funext θ
    have hs : Summable fun y : Lattice => (y 0 : ℝ) ^ 2 * ℓ θ y :=
      summable_of_ne_finset_zero (hzero θ)
    unfold driftAffine
    rw [← tsum_eq_sum (L := SummationFilter.unconditional Lattice) (hzero θ), ← hW.tsum_add hs]
    congr 2
    refine tsum_congr fun x => ?_
    rw [← mul_add]
    rfl
  rw [he]
  refine ((continuousOn_const.add (continuousOn_finsetSum _ fun y _ =>
    continuousOn_const.mul ?_)).neg).div_const _
  simp only [ℓ, shortestLift, sub_zero, map_zero]
  split_ifs
  · exact ((hD _).sub continuousOn_const).div_const _
  · exact continuousOn_const

/-! ### Symmetries -/

/-- A fold of a plane convolution inherits a symmetry of its kernel. -/
private theorem planeFold_sym {s : ℕ} {W : Lattice → ℝ} (e : Lattice ≃+ Lattice)
    (σ : Site s s ≃+ Site s s)
    (he : ∀ z, (Periods.square s s).proj (e z) = σ ((Periods.square s s).proj z))
    (hW : ∀ z, W (e z) = W z) (x y : Site s s) :
    planeFold s (convKer W) (σ x) (σ y) = planeFold s (convKer W) x y := by
  unfold planeFold
  rw [LiftChartBounds.fold_conv_displacement, LiftChartBounds.fold_conv_displacement]
  let f : {z : Lattice // (Periods.square s s).proj z = y - x} ≃
      {z : Lattice // (Periods.square s s).proj z = σ y - σ x} :=
    e.toEquiv.subtypeEquiv fun z => by
      change _ ↔ (Periods.square s s).proj (e z) = σ y - σ x
      rw [he, ← map_sub]
      exact σ.injective.eq_iff.symm
  rw [← f.tsum_eq]
  exact tsum_congr fun z => hW z.val

/-- The reflection of the first axis on the plane. -/
private def reflectPlane : Lattice ≃+ Lattice where
  toFun v j := if j = 0 then -v j else v j
  invFun v j := if j = 0 then -v j else v j
  left_inv v := by
    funext j
    fin_cases j <;> simp
  right_inv v := by
    funext j
    fin_cases j <;> simp
  map_add' v w := by
    funext j
    fin_cases j <;> simp [add_comm]

private def swapPlane : Lattice ≃+ Lattice where
  toFun := swapAxes
  invFun := swapAxes
  left_inv v := by
    funext j
    fin_cases j <;> rfl
  right_inv v := by
    funext j
    fin_cases j <;> rfl
  map_add' v w := by
    funext j
    fin_cases j <;> rfl

/-- The reflection of the first axis of a square. -/
@[expose] def reflectSite (s : ℕ) : Site s s ≃+ Site s s where
  toFun x := (-x.1, x.2)
  invFun x := (-x.1, x.2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by
    ext <;> simp [add_comm]

/-- The exchange of the axes of a square. -/
@[expose] def swapSite (s : ℕ) : Site s s ≃+ Site s s where
  toFun x := (x.2, x.1)
  invFun x := (x.2, x.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] theorem reflectSite_apply {s : ℕ} (x : Site s s) : reflectSite s x = (-x.1, x.2) := rfl

@[simp] theorem swapSite_apply {s : ℕ} (x : Site s s) : swapSite s x = (x.2, x.1) := rfl

/-- The lifted kernel has the symmetries of the square. -/
theorem referenceLift_sym {s : ℕ} [NeZero s] (hs : 3 ≤ s) {W : Lattice → ℝ}
    (hW : ∀ x, W (quarterTurn x) = W x ∧ W (swapAxes x) = W x)
    {D : Matrix (Site s s) (Site s s) ℝ}
    (hr : ∀ x y, D (reflectSite s x) (reflectSite s y) = D x y)
    (hw : ∀ x y, D (swapSite s x) (swapSite s y) = D x y) (x : Lattice) :
    referenceLift s W D (quarterTurn x) = referenceLift s W D x ∧
      referenceLift s W D (swapAxes x) = referenceLift s W D x := by
  have : Fact (1 < s) := ⟨by omega⟩
  have hWr (z : Lattice) : W (reflectPlane z) = W z := by
    have h : reflectPlane z = quarterTurn (swapAxes z) := by
      funext j
      fin_cases j <;> rfl
    rw [h, (hW _).1, (hW _).2]
  have hpr (z : Lattice) : (Periods.square s s).proj (reflectPlane z) =
      reflectSite s ((Periods.square s s).proj z) := by
    simp [reflectPlane, Periods.square]
  have hps (z : Lattice) : (Periods.square s s).proj (swapPlane z) =
      swapSite s ((Periods.square s s).proj z) := by
    simp [swapPlane, swapAxes, Periods.square]
  obtain ⟨_, _, _, _, _, _, _, hR, hS⟩ :=
    CutShortestLift.proof s hs (D - planeFold s (convKer W))
  have hr' := hR (fun a b => by
    have h1 := hr a b
    have h2 := planeFold_sym reflectPlane (reflectSite s) hpr hWr a b
    simp only [reflectSite_apply] at h1 h2
    rw [Matrix.sub_apply, Matrix.sub_apply, h1, h2])
  have hs' := hS (fun a b => by
    have h1 := hw a b
    have h2 := planeFold_sym swapPlane (swapSite s) hps (fun z => (hW z).2) a b
    simp only [swapSite_apply] at h1 h2
    rw [Matrix.sub_apply, Matrix.sub_apply, h1, h2])
  have hswap (z : Lattice) : referenceLift s W D (swapAxes z) = referenceLift s W D z := by
    have h := hs' 0 z
    have h0 : swapAxes (0 : Lattice) = 0 := by
      funext j
      fin_cases j <;> rfl
    rw [h0] at h
    unfold referenceLift
    rw [(hW z).2, h]
  have hrefl (z : Lattice) : referenceLift s W D (reflectPlane z) = referenceLift s W D z := by
    have h := hr' 0 z
    have h0 : (fun j : Fin 2 => if j = 0 then -(0 : Lattice) j else (0 : Lattice) j) = 0 := by
      funext j
      fin_cases j <;> simp
    rw [h0] at h
    unfold referenceLift
    rw [hWr z]
    exact congrArg (W z + ·) h
  refine ⟨?_, hswap x⟩
  have h : quarterTurn x = reflectPlane (swapAxes x) := by
    funext j
    fin_cases j <;> rfl
  rw [h, hrefl, hswap]

/-! ### The Schur form on a grid without a remainder -/

/-- The Schur form of any decaying plane inverse is that of the ordinary covariance. -/
theorem liftSchur_eq {φ : ℝ → ℝ} (hφ : IsBump φ) {g : Grid} (hg : g.Legal)
    (hr : g.remainder = 0) (hL : 8 ≤ g.L) {κ : Lattice → ℝ} (hκ : Summable fun x => |κ x|)
    {C : Lattice → Lattice → ℝ} (hC : (ordinaryGrid φ g.L).IsCovariance κ C)
    {Cl : Lattice → Lattice → ℝ} {a B : ℝ} (ha : 0 < a)
    (hi : g.IsLiftInverse φ (convKer κ) Cl)
    (hb : ∀ x y, |Cl x y| ≤ B * Real.exp (-a * stepNorm (x - y))) (y : Lattice) :
    LiftSchur g φ Cl 0 y = (ordinaryGrid φ g.L).nextForm C y := by
  obtain ⟨A, hA⟩ := DriftFiniteSide.ordinary_grid_regular hφ hL
  have hidx := PredFinite.liftIndex_eq φ g hg hr
  have hq := PredFinite.equal_liftQ hg hr φ
  obtain ⟨hinv, _, _, hschur⟩ := PredFinite.equal_covariance hA hidx hq hκ hC
  have hAabs : AbsBound (g.liftA φ (convKer κ)) := by
    have he : g.liftA φ (convKer κ) = (ordinaryGrid φ g.L).precision κ :=
      funext fun x => funext fun z => PredFinite.equal_precision hidx hq κ x z
    rw [he]
    exact DriftSchur.precision_abs_of_summable hA hκ
  have hB : 0 ≤ B := by
    have h := (abs_nonneg _).trans (hb 0 0)
    exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)
  have hplane {G : Lattice → Lattice → ℝ} (h : g.IsLiftInverse φ (convKer κ) G) :
      IsPlaneInverse (g.liftA φ (convKer κ)) G := by
    intro x z
    have he : kerOne x z = if x = z then (1 : ℝ) else 0 := by
      unfold kerOne
      split_ifs <;> rfl
    rw [he]
    exact h x z
  have hbound (x z : Lattice) : |Cl x z| ≤ B := by
    refine (hb x z).trans (mul_le_of_le_one_right hB ?_)
    rw [Real.exp_le_one_iff, neg_mul]
    exact neg_nonpos.mpr (mul_nonneg ha.le (Nat.cast_nonneg _))
  have he : Cl = C :=
    CutInverse.inverse_unique hAabs (ObsFold.cov_abs hC) (hplane hinv) (hplane hi) hbound
  rw [he, hschur]
  exact congrArg _ (sub_zero y)

end SigmaModel.ClockRatios
