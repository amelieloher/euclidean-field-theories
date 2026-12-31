module

public import SigmaModel.Proofs.Step.LowExpansion.MatrixWindow

/-! Common-pole matrix read at arbitrary inner origins, LowWindowRetainedBound,
L2036–L2055. Adapts this repository's LowExpansion.MatrixWindow and MatrixTermsRead. -/

public section

namespace SigmaModel.WindowRetained.CommonRead

open Classical ExpCentreMean FarPrediction LowExpansionAux

variable {n : ℕ} {X₀ : StepData} {Y o₀ : Lattice} {B : Finset Lattice} {V : Config Lattice n}
local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "I" => X₀.shortIn n

variable (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ) (D : SampleContext
    (X₀ := X₀) (B := B) (Y := Y) (V := V) Z)
local notation "st" => StepOn.calmState (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B V Z

variable (h : FormalInput.PathValues (X₀.shortIn n) (readLegs X₀ Y V (B := B) Z) X₀.eps)

local notation "R" => matrixBlocks X₀ Y
local notation "S" => StepOn.freeIn (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩)
  (StepOn.calmState (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B V Z) (matrixBlocks X₀ Y)

include D in
theorem retained_parent (x y : Lattice) (hx : (I).parent x = o₀)
    (hY : wide X₀.g Periods.plane X₀.M 21 {o₀} ⊆ Periods.plane.ball X₀.M' Y)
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
  have hW : (I).parent y ∈ wide (X).g (X).T' (X).M (1/2:ℝ) {o₀} := by
    apply (Tools.wide_mem_iff hA.lawful hc (X).M (1/2) {o₀} ((I).parent y)).mpr
    refine ⟨o₀,Finset.mem_singleton_self _,?_⟩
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
theorem matrix_domain (x : Lattice) (hx : (I).parent x = o₀)
    (hY : wide X₀.g Periods.plane X₀.M 21 {o₀} ⊆ Periods.plane.ball X₀.M' Y) :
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
theorem matrix_read_terms (x : S) (hx : (I).parent x = o₀)
    (hY : wide X₀.g Periods.plane X₀.M 21 {o₀} ⊆ Periods.plane.ball X₀.M' Y) :
    (X).matAt st R 0 x = (1/2:ℝ) * FormalInput.pathCovRadial I (readLegs X₀ Y V (B := B) Z) x x
        X₀.eps -
      (X).b/2 * (FormalInput.tangentLow I (readLegs X₀ Y V (B := B) Z) (FormalInput.pathChart I
          (readLegs X₀ Y V (B := B) Z)) x X₀.eps -
        FormalInput.tangentLow I (readLegs X₀ Y V (B := B) Z) (FormalInput.pathMean I (readLegs
            X₀ Y V (B := B) Z)) x X₀.eps) ∧
    (X).matAt st R 1 x = -(1/4:ℝ) * FormalInput.traceHigh I (readLegs X₀ Y V (B := B) Z) x X₀.eps +
      (X).b/2 * (FormalInput.tangentHigh I (readLegs X₀ Y V (B := B) Z) (FormalInput.pathChart I
          (readLegs X₀ Y V (B := B) Z)) x X₀.eps -
        FormalInput.tangentHigh I (readLegs X₀ Y V (B := B) Z) (FormalInput.pathMean I (readLegs
            X₀ Y V (B := B) Z)) x X₀.eps) := by
  obtain ⟨hC,hH,hN⟩ := matrix_read_kernels Z D h
  obtain ⟨hT,hξ,hμ⟩ := matrix_sample_fields Z D h
  have D' := matrix_domain Z D h x hx hY
  have hξt (i : S) : inner ℝ ((X).walkT st R i : Amb n)
      (FormalInput.pathChart I (readLegs X₀ Y V (B := B) Z) i X₀.eps) = 0 := by
    rw [hT]
    exact FormalInput.pathChart_tangent_at I (readLegs X₀ Y V (B := B) Z) h i
  have hμt (i : S) : inner ℝ ((X).walkT st R i : Amb n)
      (FormalInput.pathMean I (readLegs X₀ Y V (B := B) Z) i X₀.eps) = 0 := by
    rw [hT]
    have hu : inner ℝ (FormalInput.pathRef I (readLegs X₀ Y V (B := B) Z) i X₀.eps)
        (FormalInput.pathRef I (readLegs X₀ Y V (B := B) Z) i X₀.eps) = 1 := by
      rw [real_inner_self_eq_norm_sq,h.ref_unit,one_pow]
    unfold FormalInput.pathMean
    rw [inner_neg_right,tang,inner_sub_right,real_inner_smul_right,hu,mul_one,sub_self,neg_zero]
  have eξ : (fun y : S => (X).coord V (st).q y) =
      fun y : S => FormalInput.pathChart I (readLegs X₀ Y V (B := B) Z) y X₀.eps := funext hξ
  have eμ : (fun y : S => (X).mu st y) =
      fun y : S => FormalInput.pathMean I (readLegs X₀ Y V (B := B) Z) y X₀.eps := funext hμ
  constructor
  · unfold StepOn.matAt
    rw [hN,hH,hC]
    dsimp only
    rw [show (st).V = V from rfl,eξ,eμ,FormalInput.traceTerm_zero I (readLegs X₀ Y V (B := B) Z)
        X₀.eps D' x rfl,
      FormalInput.tangentTerm_zero I (readLegs X₀ Y V (B := B) Z) X₀.eps D' _ hT
          (FormalInput.pathChart I (readLegs X₀ Y V (B := B) Z)) hξt x rfl (X).b,
      FormalInput.tangentTerm_zero I (readLegs X₀ Y V (B := B) Z) X₀.eps D' _ hT
          (FormalInput.pathMean I (readLegs X₀ Y V (B := B) Z)) hμt x rfl (X).b]
    ring
  · unfold StepOn.matAt
    rw [hN,hH,hC]
    dsimp only
    rw [show (st).V = V from rfl,eξ,eμ,FormalInput.traceTerm_one I (readLegs X₀ Y V (B := B) Z)
        X₀.eps D' x rfl,
      FormalInput.tangentTerm_one I (readLegs X₀ Y V (B := B) Z) X₀.eps D' _ hT
          (FormalInput.pathChart I (readLegs X₀ Y V (B := B) Z)) hξt x rfl (X).b,
      FormalInput.tangentTerm_one I (readLegs X₀ Y V (B := B) Z) X₀.eps D' _ hT
          (FormalInput.pathMean I (readLegs X₀ Y V (B := B) Z)) hμt x rfl (X).b]
    ring

end SigmaModel.WindowRetained.CommonRead
