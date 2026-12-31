module

public import SigmaModel.Proofs.Cost.LabelOne.Geometry
public import SigmaModel.Proofs.Cost.LabelOne.ExteriorBound
public import SigmaModel.Proofs.Cost.LabelOne.Fields
public import SigmaModel.Proofs.Cost.LabelOne.Pairing

/-! L4913: the one-label area accounting for each level. -/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel.CostLabelOne

open FormCalc CostTuples

variable {n L J : ℕ} {φ : ℝ → ℝ} {t : ℕ → ℕ} [∀ i, NeZero (t i)]
  {β r m p : ℝ} {Q : Finset (Site (t 0) (t 0))}

local notation "g" => (fun _ : ℕ => ordinaryGrid φ L)
local notation "Ω" => Config (Site (t 0) (t 0)) n
local notation "ν" => torusLaw β (t 0) (t 0) n

/-- Microscopic cell of a coarse label. -/
noncomputable def cell (φ : ℝ → ℝ) (L : ℕ) (t : ℕ → ℕ) [∀ i, NeZero (t i)]
    (l : ℕ) (y : (rectChain t t).Grp (0 + l)) : Finset (Site (t 0) (t 0)) :=
  (rectChain t t).liftResamplingSites (fun _ => ordinaryGrid φ L) l {y}

theorem mem_cell (l : ℕ) (y : (rectChain t t).Grp (0 + l)) (x : Site (t 0) (t 0)) :
    x ∈ cell φ L t l y ↔ (rectChain t t).liftAncestor g 0 l x = y := by
  classical
  simp [cell, TorusChain.liftResamplingSites]

/-- The microscopic cell containing a site at a finer level is contained in its larger cell. -/
theorem cell_subset (hL : 0 < L) (hX : (rectChain t t).IsCompatible g J)
    {l k : ℕ} (hlk : l ≤ k) (hk : k ≤ J) (x : Site (t 0) (t 0)) :
    cell φ L t l ((rectChain t t).liftAncestor g 0 l x) ⊆
      cell φ L t k ((rectChain t t).liftAncestor g 0 k x) := by
  intro y hy
  rw [mem_cell] at hy ⊢
  rw [ancestor_nested hL hX hlk hk y, ancestor_nested hL hX hlk hk x, hy]

/-- At a fixed level, the field may be tested on the cells inside the box.
The squared count is expressed directly as a sum over microscopic sites. -/
theorem layer_bound (hL : 2 ≤ L) (hX : (rectChain t t).IsCompatible g J)
    (hn : 3 ≤ n) (hR : 3 ≤ t 0) (hβ : 0 < β) (hr : 0 < r)
    (S : OneTest n (t 0) β r m Q) (hm : 1 < m) (hmp : m < p)
    (l : ℕ) (hl : l ≤ J) (hDiv : L ^ l ∣ t 0)
    (h T : ℝ) (hh : 0 < h) (hhr : h ≤ r) (hT : 0 ≤ T)
    (htrace : ∀ o : Site (t 0) (t 0), eLpNorm (traceRatio (n := n) β h o (L ^ l))
      (ENNReal.ofReal p) ν ≤ ENNReal.ofReal (2 * T))
    (τ : Bg.RotPlane n) (a : Site (t 0) (t 0) → Ω → ℝ)
    (ha : ∀ x, Measurable (a x) ∧ MemLp (a x) (ENNReal.ofReal (coefficientOrder p m)) ν ∧
      DependsOn (a x) ((cell φ L t l ((rectChain t t).liftAncestor g 0 l x) :
        Set (Site (t 0) (t 0)))ᶜ))
    (hconst : ∀ x y, (rectChain t t).liftAncestor g 0 l x =
        (rectChain t t).liftAncestor g 0 l y → a x = a y)
    (hsupp : ∀ x, ¬ cell φ L t l ((rectChain t t).liftAncestor g 0 l x) ⊆ Q → a x = 0) :
    |costBoxPairing β Q S.v (planeField τ a) S.V| ^ 2 ≤
      (2 * ((n : ℝ) - 1) * T) *
        ∑ x, lpNorm (a x) (ENNReal.ofReal (coefficientOrder p m)) ν ^ 2 := by
  classical
  let Y := (rectChain t t).Grp (0 + l)
  let E : Y → Finset (Site (t 0) (t 0)) := cell φ L t l
  let corner (y : Y) := ((rectChain t t).per 0).proj ((ordinaryGrid φ (L ^ l)).mat *ᵥ
    ((rectChain t t).per (0 + l)).lift y)
  have hL0 : 0 < L := by omega
  have hsq (y : Y) : E y = square (corner y) (L ^ l) :=
    resampling_square hL0 hX l hl y
  have hpos : 0 < L ^ l := pow_pos hL0 _
  have hsize : L ^ l ≤ t 0 := Nat.le_of_dvd (NeZero.pos _) hDiv
  have hne (y : Y) : (E y).Nonempty := by
    rw [hsq]
    exact ⟨corner y, mem_square_coords.mpr ⟨0, hpos, 0, hpos, by simp [squareCorner]⟩⟩
  let x (y : Y) : Site (t 0) (t 0) := (hne y).choose
  have hx (y : Y) : (rectChain t t).liftAncestor g 0 l (x y) = y :=
    (mem_cell l y _).mp (hne y).choose_spec
  let I := {y : Y // E y ⊆ Q}
  let f (y : I) := a (x y.val)
  have hfa (y : I) : Measurable (f y) ∧
      MemLp (f y) (ENNReal.ofReal (coefficientOrder p m)) ν ∧
      DependsOn (f y) ((square (corner y.val) (L ^ l) : Set (Site (t 0) (t 0)))ᶜ) := by
    have h := ha (x y.val)
    rwa [hx, show cell φ L t l y.val = square (corner y.val) (L ^ l) from hsq _] at h
  have hdis (i j : I) (hij : i ≠ j) : Disjoint (square (corner i.val) (L ^ l))
      (square (corner j.val) (L ^ l)) := by
    rw [← hsq, ← hsq]
    apply Finset.disjoint_left.mpr
    intro z hi hj
    exact hij (Subtype.ext (((mem_cell l i.val z).mp hi).symm.trans
      ((mem_cell l j.val z).mp hj)))
  have hb := exterior_plane hn hR hβ hr hm hmp hh hhr hT (L ^ l) hpos hsize
    (fun i : I => corner i.val) (fun i => hsq i.val ▸ i.property) hdis
    (fun i => htrace (corner i.val)) τ f hfa S.v S.hv S.V S.D S.hV S.hD S.graph S.norm_le
  have hU : (fun η J => ∑ i : I, rotArr (𝕜 := ℝ)
      (fun z => if z ∈ square (corner i.val) (L ^ l) then f i η else 0)
      (fun _ => planeGen τ.1.1 τ.1.2) η J) = planeField τ a := by
    funext η J'
    let z := (J' 0).1
    let y := (rectChain t t).liftAncestor g 0 l z
    simp only [rotArr, oneArr, planeField_apply, RCLike.ofReal_real_eq_id]
    change (∑ i : I, (if z ∈ square (corner i.val) (L ^ l) then f i η else 0) *
      rotField (planeGen τ.1.1 τ.1.2) η z (J' 0).2) = _
    simp_rw [← hsq, show ∀ i : I, z ∈ E i.val ↔ y = i.val from fun i => mem_cell l i.val z]
    by_cases hy : E y ⊆ Q
    · let i : I := ⟨y, hy⟩
      rw [Finset.sum_eq_single i]
      · simp only [i, ite_true]
        rw [show f i = a z from hconst _ _ ((hx _).trans rfl)]
      · intro j _ hj
        have hne : y ≠ j.val := fun h => hj (Subtype.ext h.symm)
        simp [hne]
      · simp
    · have hz : a z = 0 := hsupp z hy
      have hne (i : I) : y ≠ i.val := fun h => hy (h ▸ i.property)
      have hz' : a (J' 0).1 = 0 := hz
      simp [hne, hz']
  rw [hU] at hb
  let c (y : Y) : ℝ := lpNorm (a (x y)) (ENNReal.ofReal (coefficientOrder p m)) ν ^ 2
  have he : ∑ z, lpNorm (a z) (ENNReal.ofReal (coefficientOrder p m)) ν ^ 2 =
      (L : ℝ) ^ (2 * l) * ∑ y : Y, c y := by
    rw [← LiftBandFine.sum_ancestor hL0 hX 0 l (by omega) c]
    apply Finset.sum_congr rfl
    intro z _
    change lpNorm (a z) (ENNReal.ofReal (coefficientOrder p m)) ν ^ 2 =
      lpNorm (a (x ((rectChain t t).liftAncestor g 0 l z)))
        (ENNReal.ofReal (coefficientOrder p m)) ν ^ 2
    rw [hconst _ _ ((hx _).symm)]
  have hsum : ∑ i : I, lpNorm (f i) (ENNReal.ofReal (coefficientOrder p m)) ν ^ 2 ≤
      ∑ y : Y, c y := by
    change (∑ i : I, c i.val) ≤ ∑ y : Y, c y
    have heq : (∑ i : I, c i.val) = ∑ i ∈ Finset.univ.filter (fun y : Y => E y ⊆ Q), c i := by
      simpa using (Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset Y))
        (p := fun y : Y => E y ⊆ Q) c)
    rw [heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)
  apply hb.trans
  rw [he, Nat.cast_pow, mul_comm 2 l, pow_mul]
  have hd : 0 ≤ (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  calc
    _ ≤ ((L : ℝ) ^ l) ^ 2 * (2 * ((n : ℝ) - 1) * T) * ∑ y : Y, c y := by gcongr
    _ = _ := by ring

end SigmaModel.CostLabelOne
