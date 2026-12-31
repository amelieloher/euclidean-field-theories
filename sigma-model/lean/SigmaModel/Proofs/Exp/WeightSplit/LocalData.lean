module

public import SigmaModel.Proofs.Exp.WeightSplit.Means
public import SigmaModel.Proofs.Exp.Marginals.Mean

/-!
# Retained data for WeightSplit (L1501–L1505)

In a common region, the union pattern and the isolated pattern have
identical local membership, mean and window data.
-/

public section

namespace SigmaModel.ExpWeightSplit

open Bg.Polymer ExpMarginals MeasureTheory

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

/-- The geometric data shared by the retained reads of one of two disjoint selections. -/
structure LocalData (C D : Finset (StepLabel G G')) (U : Finset G') : Prop where
  grid : X.g.IsLawful
  coarse : X.T.IsCoarse X.g X.T'
  avg : X.O.avg = X.g.avg
  scale : 100 * (X.g.side : ℝ) ≤ X.M
  disj : Disjoint (supportUnion X.supp C) (supportUnion X.supp D)
  buffer : wide X.g X.T' X.M 1 U ⊆ supportUnion X.supp C

namespace LocalData

variable {X} {C D : Finset (StepLabel G G')} {U : Finset G'}
  (h : LocalData X C D U)

open Classical

local notation "S" => supportUnion X.supp C
local notation "B" => supportUnion X.supp C ∪ supportUnion X.supp D
local notation "m" => StepOn.patternOf C
local notation "mU" => StepOn.patternOf (C ∪ D)

include h

theorem free_near {x z : G} (hx : x ∈ X.sites U) (hz : X.T.dist x z ≤ X.M / 2) :
    z ∈ X.free B mU ↔ z ∈ X.free B m := by
  classical
  have hzs := local_site X h.grid h.coarse h.scale h.buffer hx (site_close X.T hz)
  exact (free_union_iff X h.grid h.coarse h.scale h.disj hzs).trans
    (ExpMarginals.free_near X h.grid h.coarse h.scale
      Finset.subset_union_left h.buffer hx hz m).symm

theorem free_eq {x : G} (hx : x ∈ X.sites U) :
    x ∈ X.free B mU ↔ x ∈ X.free B m := by
  apply h.free_near hx
  have hd : X.T.dist x x ≤ 0 := by
    simpa [euclNorm] using ObsTorus.dist_le X.T (x := x) (y := x) (z := 0) (by simp)
  exact hd.trans (by positivity)

theorem mean_eq {x : G} (hx : x ∈ X.sites U) (V : Config G' n) (q : Config G n) :
    X.mu ⟨B, mU, V, q⟩ x = X.mu ⟨B, m, V, q⟩ x := by
  classical
  exact (mu_union_eq X h.grid h.coarse h.avg h.scale h.disj h.buffer hx V q).trans
    (mu_local X h.grid h.coarse h.avg h.scale Finset.subset_union_left h.buffer hx m V q
      (fixed_eq X h.grid h.coarse h.scale Finset.subset_union_left)).symm

theorem window_eq {x : G} (hx : x ∈ X.sites U) :
    window X.T.dist (X.free B mU) X.range x =
      window X.T.dist (X.free B m) X.range x := by
  classical
  ext z
  simp only [window, Finset.mem_filter]
  apply and_congr_left
  intro hz
  apply h.free_near hx
  rw [ObsEnergy.dist_symm X.T x z]
  linarith [range_le X, Nat.cast_nonneg (α := ℝ) X.M]

omit h in
private theorem inverse_congr (E F : Finset G) (x y : G) (v : ℝ)
    (he : window X.T.dist E X.range y = window X.T.dist F X.range y) :
    windowInv X.prec X.T.dist E X.range v x y =
      windowInv X.prec X.T.dist F X.range v x y := by
  classical
  let entry (W : Finset G) : ℝ := if hb : x ∈ W ∧ y ∈ W then
    (Matrix.of fun a b : W => X.prec a b + if a = b then v else 0)⁻¹
      ⟨x,hb.1⟩ ⟨y,hb.2⟩ else 0
  exact congrArg entry he

theorem inv_eq {x : G} (hx : x ∈ X.sites U) (v : ℝ) (z : G) :
    windowInv X.prec X.T.dist (X.free B mU) X.range v z x =
      windowInv X.prec X.T.dist (X.free B m) X.range v z x :=
  inverse_congr _ _ z x v (h.window_eq hx)

theorem nu_eq {x : G} (hx : x ∈ X.sites U) : X.nu B mU x = X.nu B m x := by
  unfold StepOn.nu windowLog
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun v => by
    dsimp only
    rw [h.inv_eq hx v x])

theorem covariance_eq {x y : G} (hx : x ∈ X.sites U) (hy : y ∈ X.sites U) (v : ℝ) :
    windowCov X.prec X.T.dist (X.free B mU) X.range v x y =
      windowCov X.prec X.T.dist (X.free B m) X.range v x y := by
  unfold windowCov
  rw [h.inv_eq hy v x, h.inv_eq hx v y]

omit h in
private theorem cov_far_v (E : Finset G) (v : ℝ) {x y : G}
    (hd : ¬ X.T.dist x y ≤ X.range) :
    windowCov X.prec X.T.dist E X.range v x y = 0 := by
  classical
  simp [windowCov, windowInv, window, hd, ObsEnergy.dist_symm X.T y x]

theorem defect_eq {x y : G} (hx : x ∈ X.sites U) (hy : y ∈ X.sites U) (v : ℝ) :
    windowDefect X.prec X.T.dist (X.free B mU) X.range v x y =
      windowDefect X.prec X.T.dist (X.free B m) X.range v x y := by
  classical
  let E := X.free B mU
  let F := X.free B m
  have hfree (z : G) (hz : X.T.dist y z ≤ 2 * X.range) : z ∈ E ↔ z ∈ F :=
    h.free_near hy (by linarith [range_le X, Nat.cast_nonneg (α := ℝ) X.M])
  have hc (z : G) (hz : X.T.dist z y ≤ X.range) :
      windowCov X.prec X.T.dist E X.range v z y =
        windowCov X.prec X.T.dist F X.range v z y := by
    have hw : window X.T.dist E X.range z = window X.T.dist F X.range z := by
      ext w
      simp only [window, Finset.mem_filter]
      apply and_congr_left
      intro hd
      apply hfree
      rw [ObsEnergy.dist_symm X.T z y] at hz
      rw [ObsEnergy.dist_symm X.T w z] at hd
      linarith [ObsEnergy.dist_triangle X.T y z w]
    unfold windowCov
    rw [show windowInv X.prec X.T.dist E X.range v z y =
        windowInv X.prec X.T.dist F X.range v z y from h.inv_eq hy v z,
      inverse_congr E F y z v hw]
  change windowDefect X.prec X.T.dist E X.range v x y =
    windowDefect X.prec X.T.dist F X.range v x y
  unfold windowDefect
  have hf : (x ∈ E ∧ y ∈ E) ↔ (x ∈ F ∧ y ∈ F) :=
    and_congr (h.free_eq hx) (h.free_eq hy)
  by_cases he : x ∈ E ∧ y ∈ E
  · rw [ite_eq_left he, ite_eq_left (hf.mp he)]
    congr 1
    let W (A : Finset G) := A.filter fun z => X.T.dist z y ≤ X.range
    have hw : W E = W F := by
      ext z
      simp only [W, Finset.mem_filter]
      apply and_congr_left
      intro hz
      apply hfree
      rw [ObsEnergy.dist_symm X.T y z]
      linarith [Nat.cast_nonneg (α := ℝ) X.range]
    have hsum (A : Finset G) :
        (∑ z ∈ A, (X.prec x z + if x = z then v else 0) *
          windowCov X.prec X.T.dist A X.range v z y) =
        ∑ z ∈ W A, (X.prec x z + if x = z then v else 0) *
          windowCov X.prec X.T.dist A X.range v z y := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro z hz hzw
      have hn : ¬ X.T.dist z y ≤ X.range :=
        fun hh => hzw (Finset.mem_filter.mpr ⟨hz, hh⟩)
      rw [cov_far_v A v hn, mul_zero]
    rw [hsum E, hsum F]
    exact Finset.sum_congr hw fun z hz => by rw [hc z (Finset.mem_filter.mp hz).2]
  · rw [ite_eq_right he, ite_eq_right (fun hf' => he (hf.mpr hf'))]

end LocalData

end SigmaModel.ExpWeightSplit
