module

public import SigmaModel.Proofs.Exp.WeightSplit.MarkTests

/-!
# Compulsory normalization for WeightSplit (L1437–L1444, L1501–L1505)

The fixed-site normalization, changed window diagonals and marked
cutoffs separate on disjoint supports.
-/

public section

namespace SigmaModel.ExpWeightSplit

open Classical Bg.Polymer ExpMarginals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

variable {X} {C D : Finset (StepLabel G G')}
  (h : LocalData X C D (readBlocks X C))

local notation "S" => supportUnion X.supp C
local notation "T" => supportUnion X.supp D
local notation "B" => S ∪ T
local notation "m" => StepOn.patternOf C
local notation "m'" => StepOn.patternOf D
local notation "mU" => StepOn.patternOf (C ∪ D)

include h

theorem fixed_common_union : X.fixed B mU = X.fixed B m ∪ X.fixed B m' := by
  rw [fixed_union X h.grid h.coarse h.scale h.disj,
    fixed_eq X h.grid h.coarse h.scale (C := C) Finset.subset_union_left,
    fixed_eq X h.grid h.coarse h.scale (C := D) Finset.subset_union_right]

theorem fixed_common_disjoint : Disjoint (X.fixed B m) (X.fixed B m') := by
  rw [fixed_eq X h.grid h.coarse h.scale (C := C) Finset.subset_union_left,
    fixed_eq X h.grid h.coarse h.scale (C := D) Finset.subset_union_right]
  exact (sites_disjoint X h.grid h.coarse h.disj).mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private noncomputable def nearFree (v : ℝ) (a : Finset (Mark G G')) :=
  (X.free B a).filter fun x => X.Near a v (X.T.sitePlace x)

private theorem nearFree_union {v : ℝ} (hv : v ≤ 20) :
    nearFree (X := X) (C := C) (D := D) v mU =
      nearFree (X := X) (C := C) (D := D) v m ∪ nearFree (X := X) (C := C) (D := D) v m' := by
  ext x
  simp only [nearFree, StepOn.free, Finset.mem_filter, Finset.mem_union,
    near_union X]
  by_cases hC : X.Near m v (X.T.sitePlace x)
  · have hn : ¬ X.Near m' 3 (X.T.sitePlace x) :=
      fun hh => near_disjoint X h.grid h.coarse h.scale h.disj hv (by norm_num) hC hh
    have hn' : ¬ X.Near m' v (X.T.sitePlace x) :=
      fun hh => near_disjoint X h.grid h.coarse h.scale h.disj hv hv hC hh
    simp [hC,hn,hn']
  · by_cases hD : X.Near m' v (X.T.sitePlace x)
    · have hn : ¬ X.Near m 3 (X.T.sitePlace x) :=
        fun hh => near_disjoint X h.grid h.coarse h.scale h.disj (by norm_num) hv hh hD
      simp [hC,hD,hn]
    · simp [hC,hD]

private theorem nearFree_disjoint {v : ℝ} (hv : v ≤ 20) :
    Disjoint (nearFree (X := X) (C := C) (D := D) v m)
      (nearFree (X := X) (C := C) (D := D) v m') := by
  rw [Finset.disjoint_left]
  intro x hx hy
  exact near_disjoint X h.grid h.coarse h.scale h.disj hv hv (Finset.mem_filter.mp hx).2
    (Finset.mem_filter.mp hy).2

theorem prod_nearFree {v : ℝ} (hv : v ≤ 20) (f : G → ℝ) :
    (∏ x ∈ (X.free B mU).filter (fun x => X.Near mU v (X.T.sitePlace x)), f x) =
      (∏ x ∈ (X.free B m).filter (fun x => X.Near m v (X.T.sitePlace x)), f x) *
      (∏ x ∈ (X.free B m').filter (fun x => X.Near m' v (X.T.sitePlace x)), f x) := by
  change (∏ x ∈ nearFree (X := X) (C := C) (D := D) v mU, f x) = _
  rw [nearFree_union h hv]
  exact Finset.prod_union (nearFree_disjoint h hv)

theorem nu_near_same {x : G} (hx : X.Near m 4 (X.T.sitePlace x)) :
    X.nu B mU x = X.nu B m x := by
  apply h.nu_eq
  apply site_read X h.grid h.coarse h.scale
    (core_mark X h.grid h.coarse h.scale (near_mono X (by norm_num) hx))
  exact ⟨0,map_zero _,by simp [euclNorm]; positivity⟩

theorem changed_windows_split
    (h' : LocalData X D C (readBlocks X D)) :
    (∑ x ∈ X.free B mU, X.within mU 4 (X.T.sitePlace x)
      (X.nu B mU x - X.nuFree n (X.T.lift x))) =
      (∑ x ∈ X.free B m, X.within m 4 (X.T.sitePlace x)
        (X.nu B m x - X.nuFree n (X.T.lift x))) +
      (∑ x ∈ X.free B m', X.within m' 4 (X.T.sitePlace x)
        (X.nu B m' x - X.nuFree n (X.T.lift x))) := by
  have he (a : Finset (Mark G G')) :
      (∑ x ∈ X.free B a, X.within a 4 (X.T.sitePlace x)
        (X.nu B a x - X.nuFree n (X.T.lift x))) =
      ∑ x ∈ nearFree (X := X) (C := C) (D := D) 4 a, (X.nu B a x - X.nuFree n (X.T.lift x)) := by
    unfold nearFree StepOn.within
    rw [Finset.sum_filter]
  rw [he, he, he, nearFree_union h (by norm_num),
    Finset.sum_union (nearFree_disjoint h (v := 4) (by norm_num))]
  congr 1
  · exact Finset.sum_congr rfl fun x hx => by rw [nu_near_same h (Finset.mem_filter.mp hx).2]
  · apply Finset.sum_congr rfl
    intro x hx
    have hnu := nu_near_same h' (Finset.mem_filter.mp hx).2
    rw [Finset.union_comm (supportUnion X.supp D) S, Finset.union_comm D C] at hnu
    rw [hnu]

theorem marked_split
    (h' : LocalData X D C (readBlocks X D))
    (V : Config G' n) (q : Config G n)
    (hC : X.selections.test X.T' X.u' V C) (hD : X.selections.test X.T' X.u' V D)
    (A AC AD : G' → Option Lattice)
    (hAC : ∀ Y ∈ B, X.Near m 14 (X.g.blockPlace (X.T'.lift Y)) → A Y = AC Y)
    (hAD : ∀ Y ∈ B, X.Near m' 14 (X.g.blockPlace (X.T'.lift Y)) → A Y = AD Y)
    (hAssigned : X.assigned ⟨B,mU,V,q⟩ A =
      X.assigned ⟨B,m,V,q⟩ AC + X.assigned ⟨B,m',V,q⟩ AD) :
    X.marked ⟨B,mU,V,q⟩ (activeBonds X B (C ∪ D)) A =
      X.marked ⟨B,m,V,q⟩ (activeBonds X B C) AC *
      X.marked ⟨B,m',V,q⟩ (activeBonds X B D) AD := by
  have hcard : (X.fixed B mU).card = (X.fixed B m).card + (X.fixed B m').card := by
    rw [fixed_common_union h, Finset.card_union_of_disjoint (fixed_common_disjoint h)]
  have hsum : (∑ x ∈ X.fixed B mU, X.nuFree n (X.T.lift x)) =
      (∑ x ∈ X.fixed B m, X.nuFree n (X.T.lift x)) +
        ∑ x ∈ X.fixed B m', X.nuFree n (X.T.lift x) := by
    rw [fixed_common_union h, Finset.sum_union (fixed_common_disjoint h)]
  unfold StepOn.marked
  dsimp only
  rw [hcard, pow_add, hsum, changed_windows_split h h', hAssigned,
    markTests_split X h.grid h.coarse h.scale h.disj B V q hC hD A AC AD hAC hAD,
    prod_nearFree h (v := 14) (by norm_num), prod_nearFree h (v := 20) (by norm_num)]
  rw [show -X.b * (X.assigned ⟨B,m,V,q⟩ AC + X.assigned ⟨B,m',V,q⟩ AD) -
      ((∑ x ∈ X.fixed B m, X.nuFree n (X.T.lift x)) +
        ∑ x ∈ X.fixed B m', X.nuFree n (X.T.lift x)) +
      ((∑ x ∈ X.free B m, X.within m 4 (X.T.sitePlace x)
        (X.nu B m x - X.nuFree n (X.T.lift x))) +
      (∑ x ∈ X.free B m', X.within m' 4 (X.T.sitePlace x)
        (X.nu B m' x - X.nuFree n (X.T.lift x)))) =
      (-X.b * X.assigned ⟨B,m,V,q⟩ AC -
      (∑ x ∈ X.fixed B m, X.nuFree n (X.T.lift x)) +
      (∑ x ∈ X.free B m, X.within m 4 (X.T.sitePlace x)
        (X.nu B m x - X.nuFree n (X.T.lift x)))) +
      (-X.b * X.assigned ⟨B,m',V,q⟩ AD -
      (∑ x ∈ X.fixed B m', X.nuFree n (X.T.lift x)) +
      (∑ x ∈ X.free B m', X.within m' 4 (X.T.sitePlace x)
        (X.nu B m' x - X.nuFree n (X.T.lift x)))) by ring,
    Real.exp_add]
  ring

end SigmaModel.ExpWeightSplit

