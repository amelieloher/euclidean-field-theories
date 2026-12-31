module

public import SigmaModel.Proofs.Step.LowExpansion.MatrixIdentity
public import SigmaModel.Proofs.Step.LowExpansion.SampleContext
public import SigmaModel.Proofs.Step.LowExpansion.MatrixBlocks
public import SigmaModel.Proofs.Exp.ReferenceWindows.PrecisionSupport
public import SigmaModel.Proofs.Step.LowExpansion.WalkGather

/-! The matrix window contains every short walk starting in the origin block (L2040–L2055). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical ExpCentreMean FarPrediction

variable {n : ℕ} {X₀ : StepData} {Y : Lattice} {B : Finset Lattice} {V : Config Lattice n}
local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "I" => X₀.shortIn n

variable (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ)
  (D : SampleContext (X₀ := X₀) (B := B) (Y := Y) (V := V) Z)
local notation "st" => StepOn.calmState (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B V Z

variable (h : FormalInput.PathValues (X₀.shortIn n) (readLegs X₀ Y V (B := B) Z) X₀.eps)

local notation "R" => matrixBlocks X₀ Y
local notation "S" => StepOn.freeIn (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩)
  (StepOn.calmState (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B V Z) (matrixBlocks X₀ Y)

include D in
theorem matrix_parent_window (x : S) :
    wide (X).g (X).T' (X).M 1 {(I).parent x} ⊆ Periods.plane.ball X₀.M' Y := by
  obtain ⟨A,hA⟩ := D.gridRegular
  have hx := x.property
  simp only [StepOn.freeIn,Finset.mem_inter] at hx
  have hs := hx.2
  have hp := (Tools.step_mem_sites_iff X hA.lawful (FormalContraction.plane_coarse (X).g)
    R x).mp hs
  exact (IntegralBase.wide_mono (X).g (X).T' (X).M (show (1:ℝ) ≤ 20 by norm_num)
    (Finset.Subset.refl _)).trans (Finset.mem_filter.mp hp).2

include D h in
theorem matrix_covariance_read (x y : S) :
    (X).covK B ∅ x y = (I).ops.cov x y := by
  obtain ⟨A,hA⟩ := D.gridRegular
  have hc : (X).T.IsCoarse (X).g (X).T' := FormalContraction.plane_coarse (X).g
  have hW := matrix_parent_window Z D x
  have D' := sample_context_readout Z D h ((I).parent x) hW (st).q
  apply covariance_read D.cov x
  intro z hz
  have hz' := (Tools.mem_plane_ball _ _ _).mp hz
  have hz'' : PlaceWithin (X).T (3*(X).range+3) ((X).T.sitePlace x) ((X).T.sitePlace z) := by
    apply site_within
    change Periods.plane.dist x z ≤ _
    rwa [FormalContraction.plane_dist_eq]
  have hp := site_parent_within hA.lawful hc (x : Lattice)
  exact free_of_close X _ ((I).parent x) hA.lawful hc D'.region D'.far
    (by
      linarith [D.stepScale,D.scale,Nat.cast_nonneg (α := ℝ) (X).g.side,
        Nat.cast_nonneg (α := ℝ) X₀.g.side])
    ((hp.symm.trans hz'').mono (by
      change (X₀.g.side:ℝ)+(3*X₀.range+3) ≤ X₀.M/2
      have hr : (X₀.range:ℝ) ≤ X₀.M/100000 := range_le X
      linarith [hr,D.scale,Nat.cast_nonneg (α := ℝ) X₀.g.side]))

include D in
theorem retained_parent (x y : Lattice) (hx : (I).parent x = Y)
    (hY : wide X₀.g Periods.plane X₀.M 21 {Y} ⊆ Periods.plane.ball X₀.M' Y)
    (hy : (I).fine.dist x y ≤ (X).M/20) :
    (I).parent y ∈ R := by
  obtain ⟨A,hA⟩ := D.gridRegular
  have hc : (X).T.IsCoarse (X).g (X).T' := FormalContraction.plane_coarse (X).g
  have hxy : PlaceWithin (X).T ((X).M/20 : ℝ) ((X).T.sitePlace x) ((X).T.sitePlace y) :=
    site_within hy
  have ha := site_parent_within hA.lawful hc x
  change PlaceWithin (X).T (X₀.g.side:ℝ) ((X).T.sitePlace x)
    ((X).g.blockPlace ((X).T'.lift ((I).parent x))) at ha
  rw [hx] at ha
  have hb := site_parent_within hA.lawful hc y
  have hh := ((ha.symm.trans hxy).trans hb).dist_le
  have hW : (I).parent y ∈ wide (X).g (X).T' (X).M (1/2:ℝ) {Y} := by
    apply (Tools.wide_mem_iff hA.lawful hc (X).M (1/2) {Y} ((I).parent y)).mpr
    refine ⟨Y,Finset.mem_singleton_self _,?_⟩
    exact hh.trans (by
      change (X₀.g.side:ℝ)+X₀.M/20+X₀.g.side ≤ (1/2:ℝ)*X₀.M+3*X₀.g.side
      linarith [D.scale,Nat.cast_nonneg (α := ℝ) X₀.g.side])
  have hside : (0:ℝ) < (X).g.side := by exact_mod_cast hA.lawful.side_pos
  have hchain : (1/2:ℝ)*(X).M/(X).g.side+3+(20*(X).M/(X).g.side+3) ≤
      21*(X).M/(X).g.side+3 := by
    change (1/2:ℝ)*X₀.M/X₀.g.side+3+(20*X₀.M/X₀.g.side+3) ≤
      21*X₀.M/X₀.g.side+3
    have hs : (0:ℝ) < X₀.g.side := hside
    field_simp
    nlinarith only [D.scale]
  have hwide := (IntegralBase.wide_chain (X).g (X).T' (X).M hchain hW).trans hY
  exact Finset.mem_filter.mpr ⟨hwide (IntegralBase.wide_place_subset (X).g (X).T' (X).M
    (by norm_num : (0:ℝ) ≤ 20) _ (Finset.mem_singleton_self _)),hwide⟩

include D h in
theorem matrix_domain (x : Lattice) (hx : (I).parent x = Y)
    (hY : wide X₀.g Periods.plane X₀.M 21 {Y} ⊆ Periods.plane.ball X₀.M' Y) :
    FormalInput.MatrixReadDomain I S x ((X).M/100) := by
  obtain ⟨A,hA⟩ := D.gridRegular
  have hc : (X).T.IsCoarse (X).g (X).T' := FormalContraction.plane_coarse (X).g
  refine ⟨by positivity,?_,?_,?_⟩
  · intro y hy
    have hp := retained_parent Z D x y hx hY (by linarith)
    have hW : wide (X).g (X).T' (X).M 1 {(I).parent y} ⊆ Periods.plane.ball X₀.M' Y :=
      (IntegralBase.wide_mono (X).g (X).T' (X).M (show (1:ℝ) ≤ 20 by norm_num)
        (Finset.Subset.refl _)).trans (Finset.mem_filter.mp hp).2
    have D' := sample_context_readout Z D h ((I).parent y) hW (st).q
    have hy' := site_parent_within hA.lawful hc y
    simp only [StepOn.freeIn,Finset.mem_inter]
    exact ⟨free_of_close X _ ((I).parent y) hA.lawful hc D'.region
      D'.far (by
        linarith [D.stepScale,D.scale,Nat.cast_nonneg (α := ℝ) (X).g.side,
          Nat.cast_nonneg (α := ℝ) X₀.g.side]) (hy'.symm.mono (by
        change (X₀.g.side:ℝ) ≤ X₀.M/2
        linarith [D.scale,Nat.cast_nonneg (α := ℝ) X₀.g.side])),
      (Tools.step_mem_sites_iff X hA.lawful hc R y).mpr hp⟩
  · intro u v huv
    have hd : (I).fine.dist u v ≤ (X).range := by
      by_contra hn
      have hn' : ¬ (I).fine.dist v u ≤ (X).range := by rwa [Tools.dist_symm]
      apply huv
      rw [short_ops_eq]
      exact short_cov_zero (X₀ := X₀) u v hn hn'
    exact hd.trans (by linarith [range_le X])
  · intro u v huv
    have hp : ((X).O.cut (X).g (cutRange (X).M)).gram unitStep (X).S.c₀ u v ≠ 0 := by
      rwa [SigmaModel.FormalInput.prec,short_ops_eq] at huv
    have hd := ExpReferenceWindows.cut_gram_support hA.lawful
      (Nat.cast_nonneg (α := ℝ) (cutRange (X).M)) D.avg hp
    change Periods.plane.dist u v ≤ _
    rw [Tools.dist_symm Periods.plane u v,FormalContraction.plane_dist_eq]
    exact hd.trans (by
      change 2*(cutRange X₀.M:ℝ)+4*X₀.g.side+4 ≤ (X₀.M:ℝ)/100
      have hc' : (cutRange X₀.M:ℝ) ≤ (X₀.M:ℝ)/1000000 := cutRange_le X
      linarith [hc',D.scale,Nat.cast_nonneg (α := ℝ) X₀.g.side])

include D h in
theorem matrix_sample_fields :
    (∀ x : S, ((X).walkT st R x : Amb n) = FormalInput.pathRef I
        (readLegs X₀ Y V (B := B) Z) x X₀.eps) ∧
    (∀ x : S, (X).coord V (st).q x = FormalInput.pathChart I
        (readLegs X₀ Y V (B := B) Z) x X₀.eps) ∧
    (∀ x : S, (X).mu st x = FormalInput.pathMean I (readLegs X₀ Y V (B := B) Z) x X₀.eps) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    exact sample_context_parent Z D h x (matrix_parent_window Z D x)
  · intro x
    exact sample_context_coord Z D h x (matrix_parent_window Z D x)
  · intro x
    exact sample_context_mean Z D h x (matrix_parent_window Z D x)

include D h in
theorem matrix_read_kernels :
    (X).walkC st R = FormalInput.restrictedC I S ∧
    (X).walkA st R = FormalInput.restrictedH I S ∧
    chordMat ((X).walkA st R) ((X).walkT st R) = FormalInput.restrictedN I
        (readLegs X₀ Y V (B := B) Z) X₀.eps S := by
  have hC : (X).walkC st R = FormalInput.restrictedC I S := by
    ext x y
    exact matrix_covariance_read Z D h x y
  have hH : (X).walkA st R = FormalInput.restrictedH I S := by
    ext x y
    exact congrFun (congrFun (short_prec_eq (n := n) X₀).symm x) y
  refine ⟨hC,hH,?_⟩
  rw [hH]
  exact FormalInput.restricted_chord I (readLegs X₀ Y V (B := B) Z) X₀.eps
    ((X).walkT st R)
    (matrix_sample_fields Z D h).1

end SigmaModel.LowExpansionAux
