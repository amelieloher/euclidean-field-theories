module

public import SigmaModel.Proofs.Cost.LabelTwo.Geometry
public import SigmaModel.Proofs.Cost.Separation.Count

/-! First separation and area counts for CostLabelTwoCopy, L4867–L4874 and L4911. -/

public section

namespace SigmaModel.CostLabelTwo

open CostTuples

variable {L J : ℕ} {φ : ℝ → ℝ} {t : ℕ → ℕ} [∀ i, NeZero (t i)]
local notation "X" => rectChain t t
local notation "g" => fun _ : ℕ => ordinaryGrid φ L
local notation "G" => Site (t 0) (t 0)

private theorem full_square : square (0 : G) (t 0) = Finset.univ := by
  classical
  ext x
  simp only [Finset.mem_univ, iff_true]
  exact mem_square_coords.mpr ⟨x.1.val, ZMod.val_lt _, x.2.val, ZMod.val_lt _, by
    simp [squareCorner]⟩

/-- First separation is constant on the finer products of cells which it contains. -/
theorem level_owner_iff (hL : 2 ≤ L) (hX : (X).IsCompatible g J)
    {l i k : ℕ} (hli : l ≤ i) (hik : i ≤ k) (hk : k ≤ J) (x y : G) :
    costLevel 0 L k x y = some i ↔
      costLevel 0 L k
        (blockOrigin (φ := φ) (L := L) l ((X).liftAncestor g 0 l x))
        (blockOrigin (φ := φ) (L := L) l ((X).liftAncestor g 0 l y)) = some i := by
  classical
  have hL' : 0 < L := by omega
  have hl := hli.trans (hik.trans hk)
  have hd : L ^ k ∣ t 0 := ⟨t k, side_eq hX hk⟩
  have hP := CostLevelPartition.proof L (t 0) (t 0) (t 0) k hL
    (NeZero.pos _) hd (Or.inr le_rfl) (Or.inr le_rfl) (0 : G)
  rw [full_square] at hP
  let o (x : G) := blockOrigin (φ := φ) (L := L) l ((X).liftAncestor g 0 l x)
  have hcell (x : G) : o x ∈ costCell 0 (L ^ l) x := by
    rw [← blockSquare_eq_costCell hL' hX hl x, mem_blockSquare hL' hX hl]
    exact owner_origin hL' hX hl _
  have hback (x : G) : x ∈ costCell 0 (L ^ l) (o x) := by
    rw [← blockSquare_eq_costCell hL' hX hl (o x), mem_blockSquare hL' hX hl]
    exact (owner_origin hL' hX hl _).symm
  constructor
  · intro h
    exact ((hP.2 x (Finset.mem_univ _) y (Finset.mem_univ _)).2 i h).2.2.2
      l hli _ (hcell x) _ (hcell y)
  · intro h
    exact ((hP.2 (o x) (Finset.mem_univ _) (o y) (Finset.mem_univ _)).2 i h).2.2.2
      l hli _ (hback x) _ (hback y)

/-- Finer cells of a separated product are still ten widths apart. -/
theorem finer_separation (hL : 2 ≤ L) (hX : (X).IsCompatible g J)
    {l i k : ℕ} (hli : l ≤ i) (hik : i ≤ k) (hk : k ≤ J)
    {x y : G} (hsep : costLevel 0 L k x y = some i) :
    ∀ x' ∈ square (blockOrigin (φ := φ) (L := L) l ((X).liftAncestor g 0 l x)) (L ^ l),
      ∀ y' ∈ square (blockOrigin (φ := φ) (L := L) l ((X).liftAncestor g 0 l y)) (L ^ l),
        10 * L ^ l ≤ siteMaxDist x' y' := by
  have hL' : 0 < L := by omega
  have hd : L ^ k ∣ t 0 := ⟨t k, side_eq hX hk⟩
  have hP := CostLevelPartition.proof L (t 0) (t 0) (t 0) k hL
    (NeZero.pos _) hd (Or.inr le_rfl) (Or.inr le_rfl) (0 : G)
  rw [full_square] at hP
  have h := ((hP.2 x (Finset.mem_univ _) y (Finset.mem_univ _)).2 i hsep).2.1
  intro x' hx' y' hy'
  unfold costApart at h
  rw [← blockSquare_eq_costCell hL' hX (hik.trans hk) x,
    ← blockSquare_eq_costCell hL' hX (hik.trans hk) y] at h
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL' hli)).trans
    (h x' (blockSquare_nested hL' hX hli (hik.trans hk) x hx') y'
      (blockSquare_nested hL' hX hli (hik.trans hk) y hy'))

/-- Weighted counting by fibres of a finite map. -/
theorem sum_weighted_fibres {ι κ : Type} [Fintype κ] [DecidableEq κ] (s : Finset ι)
    (f : ι → κ) (w : κ → ℝ) (hw : ∀ a, 0 ≤ w a) (M : ℕ)
    (hM : ∀ a, (s.filter fun x => f x = a).card ≤ M) :
    ∑ x ∈ s, w (f x) ≤ (M : ℝ) * ∑ a, w a := by
  classical
  rw [← Finset.sum_fiberwise s f (fun x => w (f x)), Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [show (∑ x ∈ s with f x = a, w (f x)) =
      ∑ x ∈ s with f x = a, w a from
    Finset.sum_congr rfl fun x hx => congrArg w (Finset.mem_filter.mp hx).2,
      Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM a) (hw a)

/-- The area bounds with arbitrary nonnegative weights on the original pairs. -/
theorem weighted_site_count (L : ℕ) (hL : 2 ≤ L) :
    ∃ D : ℕ, 1 ≤ D ∧
    ∀ {J : ℕ} {φ : ℝ → ℝ} {t : ℕ → ℕ} [∀ i, NeZero (t i)]
      (_hX : (rectChain t t).IsCompatible (fun _ => ordinaryGrid φ L) J)
      (k : ℕ) (_hk : k ≤ J)
      (w : (rectChain t t).Grp (0 + k) × (rectChain t t).Grp (0 + k) → ℝ),
      (∀ a, 0 ≤ w a) →
      let owner := (rectChain t t).liftAncestor (fun _ => ordinaryGrid φ L) 0 k
      (∀ i ≤ k, (∑ z : Site (t 0) (t 0) × Site (t 0) (t 0),
        if costLevel 0 L k z.1 z.2 = some i then w (owner z.1, owner z.2) else 0) ≤
          (D : ℝ) * ((L : ℝ) ^ k) ^ 2 * ((L : ℝ) ^ i) ^ 2 * ∑ a, w a) ∧
      ((∑ z : Site (t 0) (t 0) × Site (t 0) (t 0),
        if costLevel 0 L k z.1 z.2 = none then w (owner z.1, owner z.2) else 0) ≤
          (D : ℝ) * ((L : ℝ) ^ k) ^ 2 * ∑ a, w a) := by
  classical
  obtain ⟨C, hC, hc⟩ := CostLevelCount.proof L hL
  let D := max C (19 ^ 2)
  have hD : 1 ≤ D := hC.trans (le_max_left _ _)
  refine ⟨D, hD, ?_⟩
  intro J φ t _ hX k hk w hw owner
  let E (a : (rectChain t t).Grp (0 + k)) :=
    square (blockOrigin (φ := φ) (L := L) k a) (L ^ k)
  have hL' : 0 < L := by omega
  have hE a := blockSquare_card hL' hX hk a
  have hmem a x := mem_blockSquare hL' hX hk a x
  have hd : L ^ k ∣ t 0 := ⟨t k, side_eq hX hk⟩
  let o (z : Site (t 0) (t 0) × Site (t 0) (t 0)) := (owner z.1, owner z.2)
  have hc' (a : (rectChain t t).Grp (0 + k)) :=
    hc (t 0) (t 0) (t 0) k (NeZero.pos _) hd (Or.inr le_rfl) (Or.inr le_rfl)
      (0 : Site (t 0) (t 0)) (E a) (by rw [full_square]; exact Finset.subset_univ _)
  constructor
  · intro i hi
    let S := Finset.univ.filter (fun z : Site (t 0) (t 0) × Site (t 0) (t 0) =>
      costLevel 0 L k z.1 z.2 = some i)
    have hf (a : (rectChain t t).Grp (0 + k) × (rectChain t t).Grp (0 + k)) :
        ((S.filter fun z => o z = a).card) ≤ D * (L ^ k) ^ 2 * (L ^ i) ^ 2 := by
      rcases lt_or_eq_of_le hi with hlt | rfl
      · have h := (hc' a.1).1 i hlt
        rw [full_square, hE] at h
        refine (Finset.card_le_card (t := ((E a.1 ×ˢ Finset.univ).filter
          fun z => costLevel 0 L k z.1 z.2 = some i)) ?_).trans ?_
        · intro z hz
          obtain ⟨hz, he⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨(hmem _ _).2 (congrArg Prod.fst he),
              Finset.mem_univ _⟩, (Finset.mem_filter.mp hz).2⟩
        · refine h.trans ?_
          rw [show L ^ (2 * i) = (L ^ i) ^ 2 by rw [Nat.mul_comm 2 i, pow_mul]]
          gcongr
          exact le_max_left _ _
      · refine (Finset.card_le_card (t := E a.1 ×ˢ E a.2) ?_).trans ?_
        · intro z hz
          have he := (Finset.mem_filter.mp hz).2
          exact Finset.mem_product.mpr ⟨(hmem _ _).2 (congrArg Prod.fst he),
            (hmem _ _).2 (congrArg Prod.snd he)⟩
        · rw [Finset.card_product, hE, hE]
          simpa only [one_mul] using
            Nat.mul_le_mul_right ((L ^ i) ^ 2) (Nat.mul_le_mul_right ((L ^ i) ^ 2) hD)
    have hh := sum_weighted_fibres S o w hw _ hf
    rw [Finset.sum_filter] at hh
    push_cast at hh
    exact hh
  · let S := Finset.univ.filter (fun z : Site (t 0) (t 0) × Site (t 0) (t 0) =>
      costLevel 0 L k z.1 z.2 = none)
    have hf (a : (rectChain t t).Grp (0 + k) × (rectChain t t).Grp (0 + k)) :
        ((S.filter fun z => o z = a).card) ≤ D * (L ^ k) ^ 2 := by
      have h := (hc' a.1).2.2
      rw [full_square, hE] at h
      refine (Finset.card_le_card (t := ((E a.1 ×ˢ Finset.univ).filter
        fun z => costLevel 0 L k z.1 z.2 = none)) ?_).trans ?_
      · intro z hz
        obtain ⟨hz, he⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨(hmem _ _).2 (congrArg Prod.fst he),
            Finset.mem_univ _⟩, (Finset.mem_filter.mp hz).2⟩
      · exact h.trans (Nat.mul_le_mul_right _ (le_max_right _ _))
    have hh := sum_weighted_fibres S o w hw _ hf
    rw [Finset.sum_filter] at hh
    push_cast at hh
    exact hh

/-- The weighted l-cell sum times its product area is the weighted site sum. -/
theorem owner_weight_eq (hL : 2 ≤ L) (hX : (X).IsCompatible g J)
    {l i k : ℕ} (hli : l ≤ i) (hik : i ≤ k) (hk : k ≤ J)
    (w : (X).Grp (0 + k) × (X).Grp (0 + k) → ℝ) :
    let o := blockOrigin (φ := φ) (L := L) l
    let f := (X).liftAncestor g 0 k
    let _u := (X).liftAncestor g 0 l
    ((L : ℝ) ^ l) ^ 4 *
      (∑ z : (X).Grp (0 + l) × (X).Grp (0 + l),
        if costLevel 0 L k (o z.1) (o z.2) = some i then w (f (o z.1), f (o z.2)) else 0) =
      ∑ z : G × G, if costLevel 0 L k z.1 z.2 = some i then w (f z.1, f z.2) else 0 := by
  classical
  intro o f u
  have hL' : 0 < L := by omega
  have hl := hli.trans (hik.trans hk)
  rw [← sum_owner_pair hL' hX hl]
  apply Finset.sum_congr rfl
  intro z _
  have hlevel := level_owner_iff hL hX hli hik hk z.1 z.2
  change (costLevel 0 L k z.1 z.2 = some i ↔
    costLevel 0 L k (o (u z.1)) (o (u z.2)) = some i) at hlevel
  have hf (x : G) : f (o (u x)) = f x :=
    owner_nested hL' hX (hli.trans hik) hk (owner_origin hL' hX hl (u x))
  change (if costLevel 0 L k (o (u z.1)) (o (u z.2)) = some i then
    w (f (o (u z.1)), f (o (u z.2))) else 0) = _
  by_cases h : costLevel 0 L k z.1 z.2 = some i
  · simp [h, hlevel.mp h, hf]
  · have hn : ¬costLevel 0 L k (o (u z.1)) (o (u z.2)) = some i :=
      fun h' => h (hlevel.mpr h')
    simp [h, hn]

end SigmaModel.CostLabelTwo
