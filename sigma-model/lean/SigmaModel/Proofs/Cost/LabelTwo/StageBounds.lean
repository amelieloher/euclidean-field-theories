module

public import SigmaModel.Proofs.Cost.LabelTwo.Stages
public import SigmaModel.Proofs.Cost.LabelTwo.Exterior

/-! Area-weighted coefficient estimates for the first-separation decomposition,
L4894–L4911. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostLabelTwo

variable {n L J k : ℕ} {φ : ℝ → ℝ} {t : ℕ → ℕ} [∀ i, NeZero (t i)]
local notation "X" => rectChain t t
local notation "g" => fun _ : ℕ => ordinaryGrid φ L
local notation "G" => Site (t 0) (t 0)
local notation "Ω" => Config G n
variable {β q acc C : ℝ} {Q inner : Finset (Site (t 0) (t 0))}
variable (D : CopyData n L J k φ t β q acc C Q inner)
local notation "ν" => torusLaw β (t 0) (t 0) n

/-- Norm of the majorant on original pairs. -/
@[expose] noncomputable def CopyData.majorant : ℝ :=
  Real.sqrt (∑ z : (X).Grp (0 + k) × (X).Grp (0 + k), (D.bound z.1 z.2) ^ 2)

@[expose] noncomputable def CopyData.stageSquareSum (i l : ℕ) : ℝ :=
  ∑ z : (X).Grp (0 + l) × (X).Grp (0 + l),
    (lpNorm (D.stage i l (blockOrigin (φ := φ) (L := L) l z.1)
      (blockOrigin (φ := φ) (L := L) l z.2)) (ENNReal.ofReal q) ν) ^ 2

/-- The stage coefficient is controlled by the weighted number of microscopic pairs. -/
theorem CopyData.stage_area {i l : ℕ} (hli : l ≤ i) (hi : i ≤ k) {K : ℝ}
    (hK : 0 ≤ K)
    (hcount : (∑ z : G × G, if costLevel 0 L k z.1 z.2 = some i then
      (D.size z.1 z.2) ^ 2 else 0) ≤ K * ((L : ℝ) ^ k) ^ 2 * ((L : ℝ) ^ i) ^ 2 *
      ∑ z : (X).Grp (0 + k) × (X).Grp (0 + k), (D.bound z.1 z.2) ^ 2) :
    ((L : ℝ) ^ l) ^ 2 * Real.sqrt (D.stageSquareSum i l) ≤
      (max 1 (C * (1 + 2 ^ acc))) * (if l = i then 1 else (1 + (k - l : ℕ) : ℝ) ^ (-acc)) *
        (Real.sqrt K * (L : ℝ) ^ k * (L : ℝ) ^ i) * D.majorant := by
  classical
  let M := max 1 (C * (1 + 2 ^ acc))
  let b := if l = i then (1 : ℝ) else (1 + (k - l : ℕ) : ℝ) ^ (-acc)
  let o := blockOrigin (t := t) (φ := φ) (L := L) l
  let f := (X).liftAncestor g 0 k
  let w (z : (X).Grp (0 + k) × (X).Grp (0 + k)) := (D.bound z.1 z.2) ^ 2
  have hM : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
  have hb : 0 ≤ b := by unfold b; split_ifs <;> positivity
  have hs (z : (X).Grp (0 + l) × (X).Grp (0 + l)) :
      (lpNorm (D.stage i l (o z.1) (o z.2)) (ENNReal.ofReal q) ν) ^ 2 ≤
        (M * b) ^ 2 *
          (if costLevel 0 L k (o z.1) (o z.2) = some i then w (f (o z.1), f (o z.2)) else 0) := by
    have hh := (D.stage_control hli hi (o z.1) (o z.2)).2.2
    by_cases h : costLevel 0 L k (o z.1) (o z.2) = some i
    · rw [ite_eq_left h] at hh ⊢
      change lpNorm _ _ _ ≤ M * b * D.size (o z.1) (o z.2) at hh
      have hh' := pow_le_pow_left₀ lpNorm_nonneg hh 2
      rwa [mul_pow] at hh'
    · rw [ite_eq_right h] at hh ⊢
      exact (pow_le_pow_left₀ lpNorm_nonneg hh 2).trans (by simp)
  have hs' := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hs z
  rw [← Finset.mul_sum] at hs'
  have he := owner_weight_eq D.largeL D.compatible hli hi D.level w
  have hmul : ((L : ℝ) ^ l) ^ 4 * D.stageSquareSum i l ≤
      (M * b) ^ 2 * (K * ((L : ℝ) ^ k) ^ 2 * ((L : ℝ) ^ i) ^ 2 * ∑ z, w z) := by
    calc
      _ ≤ ((L : ℝ) ^ l) ^ 4 * ((M * b) ^ 2 *
          ∑ z : (X).Grp (0 + l) × (X).Grp (0 + l),
            if costLevel 0 L k (o z.1) (o z.2) = some i then w (f (o z.1), f (o z.2)) else 0) :=
        mul_le_mul_of_nonneg_left hs' (by positivity)
      _ = (M * b) ^ 2 * ((L : ℝ) ^ l) ^ 4 *
          (∑ z : (X).Grp (0 + l) × (X).Grp (0 + l),
            if costLevel 0 L k (o z.1) (o z.2) = some i then w (f (o z.1), f (o z.2)) else 0) :=
        by ring
      _ ≤ _ := by
        rw [mul_assoc, he]
        exact mul_le_mul_of_nonneg_left hcount (sq_nonneg _)
  have hl0 : 0 ≤ (L : ℝ) ^ l := by positivity
  have hk0 : 0 ≤ (L : ℝ) ^ k := by positivity
  have hi0 : 0 ≤ (L : ℝ) ^ i := by positivity
  have h := Real.sqrt_le_sqrt hmul
  rw [show ((L : ℝ) ^ l) ^ 4 = (((L : ℝ) ^ l) ^ 2) ^ 2 by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hM hb),
    Real.sqrt_mul (by positivity : 0 ≤ K * ((L : ℝ) ^ k) ^ 2 * ((L : ℝ) ^ i) ^ 2),
    Real.sqrt_mul (by positivity : 0 ≤ K * ((L : ℝ) ^ k) ^ 2),
    Real.sqrt_mul hK, Real.sqrt_sq hk0, Real.sqrt_sq hi0] at h
  refine h.trans_eq ?_
  change M * b * (Real.sqrt K * (L : ℝ) ^ k * (L : ℝ) ^ i * D.majorant) =
    M * b * (Real.sqrt K * (L : ℝ) ^ k * (L : ℝ) ^ i) * D.majorant
  ring

/-- The near pairs and the resampling error at level zero, L4890–L4892 and L4911. -/
theorem CopyData.remainder_area {K : ℝ} (hK : 0 ≤ K)
    (hcount : (∑ z : G × G, if costLevel 0 L k z.1 z.2 = none then
      (D.size z.1 z.2) ^ 2 else 0) ≤ K * ((L : ℝ) ^ k) ^ 2 *
      ∑ z : (X).Grp (0 + k) × (X).Grp (0 + k), (D.bound z.1 z.2) ^ 2) :
    Real.sqrt (∑ z : G × G, (lpNorm (D.remainder z.1 z.2) (ENNReal.ofReal q) ν) ^ 2) ≤
      (Real.sqrt K * (L : ℝ) ^ k +
        C * (1 + (k : ℝ)) ^ (-acc) * ((L : ℝ) ^ k) ^ 2) * D.majorant := by
  classical
  let b := C * (1 + (k : ℝ)) ^ (-acc)
  let w (z : (X).Grp (0 + k) × (X).Grp (0 + k)) := (D.bound z.1 z.2) ^ 2
  let W := ∑ z, w z
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ b := mul_nonneg D.constant_nonneg (by positivity)
  have he := sum_owner_pair (by have := D.largeL; omega : 0 < L) D.compatible D.level w
  have hs (z : G × G) :
      (lpNorm (D.remainder z.1 z.2) (ENNReal.ofReal q) ν) ^ 2 ≤
        (if costLevel 0 L k z.1 z.2 = none then (D.size z.1 z.2) ^ 2 else 0) +
          b ^ 2 * (D.size z.1 z.2) ^ 2 := by
    have hh := (D.remainder_control z.1 z.2).2.2
    by_cases h : costLevel 0 L k z.1 z.2 = none
    · rw [ite_eq_left h] at hh ⊢
      exact (pow_le_pow_left₀ lpNorm_nonneg hh 2).trans
        (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    · rw [ite_eq_right h] at hh ⊢
      have hh' := pow_le_pow_left₀ lpNorm_nonneg hh 2
      simpa only [zero_add, b, mul_pow] using hh'
  have hsum := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hs z
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have he' : (∑ z : G × G, (D.size z.1 z.2) ^ 2) = ((L : ℝ) ^ k) ^ 4 * W := he
  rw [he'] at hsum
  have h := hsum.trans (add_le_add hcount le_rfl)
  have hsq : K * ((L : ℝ) ^ k) ^ 2 * W + b ^ 2 * (((L : ℝ) ^ k) ^ 4 * W) ≤
      ((Real.sqrt K * (L : ℝ) ^ k + b * ((L : ℝ) ^ k) ^ 2) * Real.sqrt W) ^ 2 := by
    have heq : ((Real.sqrt K * (L : ℝ) ^ k + b * ((L : ℝ) ^ k) ^ 2) *
        Real.sqrt W) ^ 2 =
        K * ((L : ℝ) ^ k) ^ 2 * W + b ^ 2 * (((L : ℝ) ^ k) ^ 4 * W) +
          2 * (Real.sqrt K * (L : ℝ) ^ k) * (b * ((L : ℝ) ^ k) ^ 2) * W := by
      rw [show ((Real.sqrt K * (L : ℝ) ^ k + b * ((L : ℝ) ^ k) ^ 2) *
          Real.sqrt W) ^ 2 = ((Real.sqrt K * (L : ℝ) ^ k) ^ 2 +
          (b * ((L : ℝ) ^ k) ^ 2) ^ 2 +
          2 * (Real.sqrt K * (L : ℝ) ^ k) * (b * ((L : ℝ) ^ k) ^ 2)) *
          Real.sqrt W ^ 2 by ring,
        Real.sq_sqrt hW, mul_pow, Real.sq_sqrt hK]
      ring
    rw [heq]
    exact le_add_of_nonneg_right (by positivity)
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (add_nonneg (by positivity)
    (mul_nonneg hb (sq_nonneg _))) (Real.sqrt_nonneg W), h.trans hsq⟩

include D in
/-- Reindex the stage on the finite list of its level's cells. -/
@[expose] noncomputable def CopyData.stageCells {i l : ℕ} (hli : l ≤ i) (hi : i ≤ k) :
    ExteriorCells (t 0) (Fintype.card ((X).Grp (0 + l))) (L ^ l) n β q Q := by
  classical
  let e := Fintype.equivFin ((X).Grp (0 + l))
  let o := blockOrigin (t := t) (φ := φ) (L := L) l
  have hL : 0 < L := by have := D.largeL; omega
  have hl := hli.trans (hi.trans D.level)
  refine ⟨e ∘ (X).liftAncestor g 0 l, o ∘ e.symm, ?_,
    fun a b => D.stage i l (o (e.symm a)) (o (e.symm b)), ?_, ?_, ?_⟩
  · intro a x
    rw [Function.comp_apply, mem_blockSquare hL D.compatible hl]
    exact ⟨fun he => by simp [he], fun he => e.injective (by simpa using he)⟩
  · intro a b
    exact (D.stage_control hli hi _ _).1
  · intro a b
    exact (D.stage_control hli hi _ _).2.1
  · intro a b hab
    obtain ⟨η, hη⟩ := hab
    let x := o (e.symm a)
    let y := o (e.symm b)
    have he := D.stage_nonzero x y hη
    have hx : (X).liftAncestor g 0 l x = e.symm a :=
      owner_origin hL D.compatible hl _
    have hy : (X).liftAncestor g 0 l y = e.symm b :=
      owner_origin hL D.compatible hl _
    have hsep := finer_separation D.largeL D.compatible hli hi D.level he.1
    rw [hx, hy] at hsep
    have hreg := D.region_inside (hli.trans hi) x y he.2
    have hdep := D.stage_exterior hli hi x y
    unfold pairRegion at hreg hdep
    rw [hx, hy] at hreg hdep
    change _ at hreg
    have hn : a ≠ b := by
      intro h
      subst b
      have hx' : x ∈ square (o (e.symm a)) (L ^ l) :=
        (mem_blockSquare hL D.compatible hl _ _).2 hx
      have hd := hsep x hx' x hx'
      rw [ScreenChains.maxDist_self] at hd
      have := pow_pos hL l
      omega
    exact ⟨hn, Finset.union_subset_iff.mp hreg |>.1,
      Finset.union_subset_iff.mp hreg |>.2, hsep, hdep⟩

theorem CopyData.stageCells_field {i l : ℕ} (hli : l ≤ i) (hi : i ≤ k) (x y : G) :
    let E := D.stageCells hli hi
    E.coeff (E.owner x) (E.owner y) = D.stage i l x y := by
  classical
  change D.stage i l (blockOrigin (φ := φ) (L := L) l
    ((Fintype.equivFin ((X).Grp (0 + l))).symm
      ((Fintype.equivFin ((X).Grp (0 + l))) ((X).liftAncestor g 0 l x))))
    (blockOrigin (φ := φ) (L := L) l
      ((Fintype.equivFin ((X).Grp (0 + l))).symm
        ((Fintype.equivFin ((X).Grp (0 + l))) ((X).liftAncestor g 0 l y)))) = _
  simp only [Equiv.symm_apply_apply]
  exact D.stage_owner hli hi x y

theorem CopyData.stageCells_sum {i l : ℕ} (hli : l ≤ i) (hi : i ≤ k) :
    let E := D.stageCells hli hi
    (∑ z : Fin (Fintype.card ((X).Grp (0 + l))) × Fin (Fintype.card ((X).Grp (0 + l))),
      (lpNorm (E.coeff z.1 z.2) (ENNReal.ofReal q) ν) ^ 2) = D.stageSquareSum i l := by
  classical
  let e := Fintype.equivFin ((X).Grp (0 + l))
  exact (e.symm.prodCongr e.symm).sum_comp
    (fun z : (X).Grp (0 + l) × (X).Grp (0 + l) =>
      (lpNorm (D.stage i l (blockOrigin (φ := φ) (L := L) l z.1)
        (blockOrigin (φ := φ) (L := L) l z.2)) (ENNReal.ofReal q) ν) ^ 2)

end SigmaModel.CostLabelTwo

