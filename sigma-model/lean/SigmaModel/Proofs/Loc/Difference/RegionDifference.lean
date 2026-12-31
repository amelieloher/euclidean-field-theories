module

public import SigmaModel.Statements.Loc.CoverAssembly
import SigmaModel.Proofs.Loc.Difference.LocalCosts
import SigmaModel.Proofs.Loc.Difference.FootprintCosts
import SigmaModel.Proofs.Loc.Regions.RegionGeometry
import SigmaModel.Proofs.Loc.Partition.CoverPartition
import SigmaModel.Proofs.Loc.Tree.CoverTree
import SigmaModel.Proofs.Loc.Switching.Switching
import SigmaModel.Proofs.Loc.SiteSums.CoverRatio

/-! # LocRegionDifference (L2932–L2974) -/

public section

namespace SigmaModel

open scoped BigOperators Classical
noncomputable local instance (priority := high) regionDecidableEq (H : Type) [AddCommGroup H] :
    DecidableEq (Finset H) := Classical.decEq _
open LocRegionDifference

private theorem partition_empty {A : Type} [Fintype A] (C : Finset A → ℝ) :
    locPartitionSum C ∅ = 1 := by
  have he : locPartitions (∅ : Finset A) = {∅} := by
    ext p
    simp only [locPartitions, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, _, h⟩
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro U hU
      obtain ⟨x, hx⟩ := hp U hU
      exact Finset.notMem_empty x (h ▸ Finset.mem_biUnion.mpr ⟨U, hU, hx⟩)
    · rintro rfl
      simp [Set.PairwiseDisjoint]
  simp [locPartitionSum, he]

private theorem erase_decEq {A : Type} (d₁ d₂ : DecidableEq A) (S : Finset A) (a : A) :
    @Finset.erase A d₁ S a = @Finset.erase A d₂ S a :=
  congrArg (fun d => @Finset.erase A d S a) (Subsingleton.elim _ _)

private theorem footprint_constants {b E C A₀ G : ℝ} (hb : 1 ≤ b) (hE : 1 ≤ E)
    (hC : 0 ≤ C) (hA₀ : 0 ≤ A₀) (hG : 0 ≤ G) :
    let c := max 50 (4 * G * (1 + 8 * C + 2 * A₀))
    let m := ⌈b ^ 2⌉₊
    let B := 2 * C * b ^ E
    G * (m : ℝ) ^ 2 ≤ c * b ^ 4 ∧
      (4 * B + 2 * A₀) * G * (m : ℝ) ^ 2 ≤ c * b ^ (E + 4) := by
  intro c m B
  have hb2 : 1 ≤ b ^ (2 : ℕ) := one_le_pow₀ hb
  have hm : (m : ℝ) ≤ 2 * b ^ 2 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ b ^ (2 : ℕ) by positivity)
    exact h.le.trans (by linarith)
  have hp : G * (m : ℝ) ^ 2 ≤ 4 * G * b ^ 4 := calc
    _ ≤ G * (2 * b ^ 2) ^ 2 := by gcongr
    _ = _ := by ring
  have hc : 4 * G * (1 + 8 * C + 2 * A₀) ≤ c := le_max_right _ _
  have hsum : 1 ≤ 1 + 8 * C + 2 * A₀ := by linarith
  have hE' : 1 ≤ b ^ E := Real.one_le_rpow hb (by linarith)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨hp.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)), ?_⟩
  · calc
      4 * G = 4 * G * 1 := (mul_one _).symm
      _ ≤ 4 * G * (1 + 8 * C + 2 * A₀) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ c := hc
  calc
    _ = (4 * B + 2 * A₀) * (G * (m : ℝ) ^ 2) := by ring
    _ ≤ (4 * B + 2 * A₀) * (4 * G * b ^ 4) := by gcongr
    _ ≤ (4 * G * (1 + 8 * C + 2 * A₀)) * (b ^ E * b ^ (4 : ℕ)) := by
      dsimp only [B]
      have hh := mul_le_mul_of_nonneg_right hE' (show 0 ≤ 2 * A₀ by positivity)
      nlinarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ 4 * G * b ^ 4 by positivity),
        show 0 ≤ 4 * G * b ^ 4 * b ^ E by positivity]
    _ ≤ _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (zero_lt_one.trans_le hb)]
      norm_num
      exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem LocRegionDifference.proof : LocRegionDifference.Stmt := by
  intro n hn C E C_M ε hC hE hCM hε hε1
  obtain ⟨Cgeo, hgeo, geometry⟩ := marked_enlargements LocRegionGeometry.proof
  obtain ⟨A₀, bTree, hA₀, hbTree, htree⟩ := LocCoverTree.proof C_M hCM
  let C' : ℝ := max 50 (4 * Cgeo * (1 + 8 * C + 2 * A₀))
  have hC' : 50 ≤ C' := le_max_left _ _
  refine ⟨C', max 2 bTree, (by norm_num : (0 : ℝ) < 50).trans_le hC',
    one_lt_two.trans_le (le_max_left _ _), ?_⟩
  intro b u ω t w M _ _ hb hu _ hM hMb hω T K hK U X hosc hdens base I A fill hfill hshort
  have hbTree' : bTree ≤ b := (le_max_right _ _).trans hb
  have hb1 : 1 ≤ b := (by norm_num : (1 : ℝ) ≤ 2).trans ((le_max_left _ _).trans hb)
  let m := ⌈b ^ 2⌉₊
  let B := 2 * C * b ^ E
  have hm : 1 ≤ m := Nat.one_le_ceil_iff.mpr (by positivity)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  obtain ⟨R⟩ := geometry T I m hm
  have hweights := htree T n M hn b u ω hbTree' hu hMb hω K hK I
  obtain ⟨coeff, hlocal, hcoeff, hpartition⟩ :=
    LocCoverPartition.proof T n M m hn u ε ω hu hε hε1 hm K hK base fill hfill hshort
  let Z := fun q => locRegionCover T K u A fill q
  have hZ (q : Config (Site t w) n) (S : Finset (Finset (Site t w))) : 0 < Z q S := by
    obtain ⟨c, hc⟩ := hdens
    simp only [Z, locRegionCover, hc]
    exact Real.exp_pos _
  have hfull (q : Config (Site t w) n) : Z q A = T.coverSum K u q := by
    simp only [Z, locRegionCover, Finset.sdiff_self, Finset.toList_empty,
      locFillOutside, List.foldl_nil]
  have hpartitionZ (q : Config (Site t w) n) (hq : LocRegionNear base q ε u)
      (S : Finset (Finset (Site t w))) (hS : S ⊆ A) :
      Z q S = locPartitionSum (fun U => ∑ D ∈ regionTreeChoices A U, coeff D q) S := by
    simpa only [Z, regionTreeChoices] using hpartition q hq S hS
  have hempty (q : Config (Site t w) n) (hq : LocRegionNear base q ε u) : Z q ∅ = 1 :=
    (hpartitionZ q hq ∅ (Finset.empty_subset _)).trans (partition_empty _)
  let logRatio (S : Finset (Finset (Site t w))) (a : Finset (Site t w)) q :=
    Real.log (Z q S / Z q (S.erase a))
  have hlog (S) (a) (q : Config (Site t w) n) :
      logRatio S a q = Real.log (Z q S) - Real.log (Z q (S.erase a)) :=
    Real.log_div (hZ q S).ne' (hZ q (S.erase a)).ne'
  let size := Cgeo * (m : ℝ) ^ 2
  let penalty := (4 * B + 2 * A₀) * Cgeo * (m : ℝ) ^ 2
  have hpen : 0 ≤ penalty := by dsimp only [penalty]; positivity
  have hA₀z : 0 ≤ A₀ := zero_le_one.trans hA₀.le
  obtain ⟨hsize, hpenalty⟩ := footprint_constants hb1 hE hC hA₀z hgeo.le
  have hscale : (4 : ℝ) ≤ C' := (by norm_num : (4 : ℝ) ≤ 50).trans hC'
  have site_cost (S) (hS : S ⊆ A) (a) (ha : a ∈ S) (x : Site t w)
      (q q' : Config (Site t w) n) (hq : LocRegionNear base q ε u)
      (hq' : LocRegionNear base q' ε u) (heq : Set.EqOn q q' ({x} : Set (Site t w))ᶜ) :
      LocalFootprintCost T I M 1 size penalty 4 2 a {x}
        |logRatio S a q' - logRatio S a q| := by
    refine ⟨abs_nonneg _, fun hd => ?_⟩
    let p : Bool → Config (Site t w) n := fun j => match j with
      | true => q'
      | false => q
    have hp (j) : LocRegionNear base (p j) ε u := by cases j <;> assumption
    have noRead (V) (hV : V ⊆ locTreeVertices A) (hxV : x ∉ locTreeReadout T A V) :
        coeff V (p true) = coeff V (p false) :=
      (hlocal V hV q q' hq hq' (fun x' hx' => heq (by
        intro h
        exact hxV ((Set.mem_singleton_iff.mp h) ▸ hx')))).symm
    have hbnd (j : Bool) (S' : Finset (Finset (Site t w))) (hS' : S' ⊆ S)
        (r : Finset (Site t w)) (hr : r ∈ S') :
        |Real.log (Z (p j) S' / Z (p j) (S'.erase r))| ≤ B * r.card := by
      have hr' := (LocCoverRatio.proof T n K u b C E hb1 hE hC U X hosc hdens
        A R.disjoint_regions fill (p j) S' (hS'.trans hS) r hr).2
      let d := @Finset.decidableEq (Site t w) (Classical.decEq (Site t w))
      change |Real.log (Z (p j) S' / Z (p j) (@Finset.erase _ d S' r))| ≤ B * r.card at hr'
      rw [erase_decEq d (Classical.decEq _) S' r] at hr'
      exact hr'
    obtain ⟨Q, h, hc, haQ, hxQ, he, hcard, hcost⟩ := local_log_footprint
      LocSwitching.proof T hM I A hgeo.le R K hK A₀ B hA₀z hB hweights
      (fun j V => coeff V (p j)) (fun j S => Z (p j) S) x S a ha noRead
      (fun j V hV => hcoeff V hV (p j) (hp j)) (fun j => hZ (p j))
      (fun j V hV => hpartitionZ (p j) (hp j) V (hV.trans hS)) hbnd hd
    exact ⟨Q, h, (locMarksIn T I Q).card, hc, haQ, Finset.singleton_subset_iff.mpr hxQ,
      he, by simp, hcard, hcost⟩
  intro f x q v hq hqx
  let qx := Function.update q x v
  have hxeq : Set.EqOn q qx ({x} : Set (Site t w))ᶜ := by
    intro r hr
    exact (Function.update_of_ne (by simpa using hr) _ _).symm
  constructor
  · let F S := Real.log (Z qx S) - Real.log (Z q S)
    let valid a d := LocalFootprintCost T I M 1 size penalty 4 2 a {x} d
    obtain ⟨D, hD, hcost⟩ := exists_erase_sum_bound A F valid
      (fun a => local_cost_zero T I M 1 size penalty 4 2 a {x}) (by
        intro S hS a ha
        have he : |F S - F (S.erase a)| = |logRatio S a qx - logRatio S a q| := by
          rw [hlog, hlog]
          dsimp only [F]
          ring_nf
        rw [he]
        exact ⟨_, site_cost S hS a ha x q qx hq hqx hxeq, le_rfl⟩)
    refine ⟨D, local_cost_sum_to_footprint (by norm_num) hC' hsize hpenalty
      (by norm_num) ((by norm_num : (2 : ℝ) ≤ 4).trans hscale) hD, ?_⟩
    simpa [F, hfull, hempty q hq, hempty qx hqx, f] using hcost
  · intro y z hxy hqy hqxy
    let qy := Function.update q y z
    let qxy := Function.update qx y z
    have hyeq (p : Config (Site t w) n) :
        Set.EqOn p (Function.update p y z) ({y} : Set (Site t w))ᶜ := by
      intro r hr
      exact (Function.update_of_ne (by simpa using hr) _ _).symm
    have hxeq' : Set.EqOn qy qxy ({x} : Set (Site t w))ᶜ := by
      intro r hr
      by_cases he : r = y
      · subst r
        simp [qy, qxy]
      · simpa only [qy, qxy, Function.update_of_ne he] using hxeq hr
    let F S := Real.log (Z qxy S) - Real.log (Z qx S) - Real.log (Z qy S) + Real.log (Z q S)
    let valid a d := LocalFootprintCost T I M 2 size penalty 2 4 a {x, y} d
    obtain ⟨D, hD, hcost⟩ := exists_erase_sum_bound A F valid
      (fun a => local_cost_zero T I M 2 size penalty 2 4 a {x, y}) (by
        intro S hS a ha
        have he : |F S - F (S.erase a)| =
            |logRatio S a qxy - logRatio S a qx - logRatio S a qy + logRatio S a q| := by
          simp only [hlog, F]
          ring_nf
        rw [he]
        refine ⟨_, ?_, le_rfl⟩
        change LocalFootprintCost T I M 2 size penalty 2 4 a {x, y}
          |logRatio S a qxy - logRatio S a qx - logRatio S a qy + logRatio S a q|
        exact local_cost_rectangle (x := x) (y := y) hpen
          (logRatio S a q) (logRatio S a qx) (logRatio S a qy) (logRatio S a qxy)
          (site_cost S hS a ha x q qx hq hqx hxeq)
          (site_cost S hS a ha x qy qxy hqy hqxy hxeq')
          (site_cost S hS a ha y q qy hq hqy (hyeq q))
          (site_cost S hS a ha y qx qxy hqx hqxy (hyeq qx))
          (fun r hr => by simpa only [Finset.mem_insert, Finset.mem_singleton] using hr))
    refine ⟨D, local_cost_sum_to_footprint (by norm_num) hC' hsize hpenalty
      (by norm_num) hscale hD, ?_⟩
    simpa [F, hfull, hempty q hq, hempty qx hqx, hempty qy hqy, hempty qxy hqxy, f] using hcost

end SigmaModel
