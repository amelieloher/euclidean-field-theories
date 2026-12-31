module

public import Phi44.Statements.S7.ReferenceInequalities
public import Phi44.Defs.S7.Capacity
import Phi44.Proofs.S7.Capacity.Matrix
import Phi44.Proofs.Foundations.S7.RefMat.BlockAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Sobolev lower bound for the capacity

The block mass estimate of Proposition 7.7, paper lines 1078–1087.
-/

open Finset Matrix
open scoped Matrix

namespace Phi44.Proofs

private theorem capacityLower_split {ι : Type*} [Fintype ι] (B : Finset ι)
    (w u χ : ι → ℝ) (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) (hχ : ∀ i ∈ B, χ i = 1) :
    (∑ i ∈ B, w i) ≤ 2 * (∑ i, w i * u i ^ 2) +
      2 * Real.sqrt (∑ i ∈ B, w i) * Real.sqrt (∑ i, (u i - χ i) ^ 4) := by
  have hsq (i) : w i ^ 2 ≤ w i := by
    simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right (hw i).2 (hw i).1
  have hCS : (∑ i ∈ B, w i * (u i - χ i) ^ 2) ≤
      Real.sqrt (∑ i ∈ B, w i) * Real.sqrt (∑ i, (u i - χ i) ^ 4) := by
    calc
      _ ≤ Real.sqrt (∑ i ∈ B, w i ^ 2) * Real.sqrt (∑ i ∈ B, (u i - χ i) ^ 4) := by
        have h := Real.sum_mul_le_sqrt_mul_sqrt B w (fun i => (u i - χ i) ^ 2)
        rw [show (∑ i ∈ B, ((u i - χ i) ^ 2) ^ 2) = ∑ i ∈ B, (u i - χ i) ^ 4 from
          sum_congr rfl fun _ _ => by ring] at h
        exact h
      _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt (sum_le_sum fun i _ => hsq i))
        (Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg (subset_univ B) fun i _ _ => by positivity))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hU : (∑ i ∈ B, w i * u i ^ 2) ≤ ∑ i, w i * u i ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ B) fun i _ _ =>
      mul_nonneg (hw i).1 (sq_nonneg _)
  calc
    _ ≤ ∑ i ∈ B, (2 * (w i * u i ^ 2) + 2 * (w i * (u i - χ i) ^ 2)) := by
      apply sum_le_sum
      intro i hi
      have h := mul_nonneg (hw i).1 (sq_nonneg (2 * u i - 1))
      rw [hχ i hi]
      nlinarith only [h]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      linarith only [hU, hCS]

private theorem capacityLower_min {A γ C M S : ℝ}
    (hA : 0 ≤ A) (hγ : 0 < γ) (hC : 0 < C) (hM : 0 ≤ M) (hS : 0 ≤ S)
    (hs : A ≤ 2 * (M / γ) + 2 * Real.sqrt A * (C * S)) :
    min (γ * A) (Real.sqrt A) ≤ 2 * (1 + C) * (M + S) := by
  rcases hA.eq_or_lt with rfl | hA
  · simp only [mul_zero, Real.sqrt_zero, min_self]
    positivity
  let L := min (γ * A) (Real.sqrt A)
  have hL : 0 ≤ L := le_min (mul_nonneg hγ.le hA.le) (Real.sqrt_nonneg _)
  have h₁ : L / γ ≤ A := (div_le_iff₀ hγ).2 ((min_le_left _ _).trans_eq (mul_comm γ A))
  have h₂ : L * Real.sqrt A ≤ A := by
    calc
      _ ≤ Real.sqrt A * Real.sqrt A := mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)
      _ = A := Real.mul_self_sqrt hA.le
  have h := mul_le_mul_of_nonneg_left hs hL
  have h₁' := mul_le_mul_of_nonneg_right h₁ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hM)
  have h₂' := mul_le_mul_of_nonneg_right h₂ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (mul_nonneg hC.le hS))
  have h' : L * A ≤ (2 * M + 2 * C * S) * A := by
    refine h.trans ?_
    linear_combination h₁' + h₂'
  have h'' : L ≤ 2 * M + 2 * C * S := (mul_le_mul_iff_left₀ hA).1 h'
  nlinarith only [h'', hM, hS, mul_nonneg hC.le hM]

private theorem cutoff_on_block {b N' : ℕ} [NeZero b]
    (y : TorusSite N') (x : TorusSite (b * N')) (hx : inBlock b y x) :
    blockCutoff b y x = 1 := by
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have he : torusDist x x = 0 := by
    simp [torusDist, cdist, ZMod.val_zero]
  let s := (fun x' => torusDist x x') '' {x' | inBlock b y x'}
  have hz : (0 : ℝ) ∈ s := ⟨x, hx, he⟩
  have hn : ∀ a ∈ s, (0 : ℝ) ≤ a := by
    rintro a ⟨z, _, rfl⟩
    exact Real.sqrt_nonneg _
  have hd : distToBlock b y x = 0 :=
    le_antisymm (csInf_le ⟨0, hn⟩ hz) (le_csInf ⟨0, hz⟩ hn)
  unfold blockCutoff
  rw [hd, sub_zero, min_eq_left]
  refine le_trans ?_ (le_max_right _ _)
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

/-- Sobolev estimate for the capacity of a single block, as in paper line 1085. -/
public theorem capacity_sobolev_of (hSob : GaussianReference.inequalities.Stmt) :
    ∃ c > (0 : ℝ), ∀ (b N' : ℕ) [NeZero b] [NeZero N'] (γ δ Λ ϱ : ℝ),
      0 < γ → ∀ (D : Matrix (TorusSite (b * N')) (TorusSite (b * N')) ℝ)
        (w : TorusField (b * N')), IsWeight w → CurvatureBounds γ δ Λ ϱ D w →
        CapacityAttained b ϱ δ D w → ∀ y : TorusSite N',
        let p := ((b : ℝ) ^ 4)⁻¹ * ∑ x ∈ univ.filter (inBlock b y), w x
        c * min (γ * (b : ℝ) ^ 2 * p) (Real.sqrt p) ≤ capacityWeight b ϱ δ D w y := by
  obtain ⟨C, hC, hSob⟩ := hSob.2
  have hconst : 0 < capacityConst := by
    unfold capacityConst
    norm_num
  let K := 2 * (1 + C)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨capacityConst / K, div_pos hconst hK, ?_⟩
  intro b N' _ _ γ δ Λ ϱ hγ D w hw hD hAtt y p
  let A := ∑ x ∈ univ.filter (inBlock b y), w x
  have hA : 0 ≤ A := sum_nonneg fun x _ => (hw x).1
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hp : 0 ≤ p := mul_nonneg (by positivity) hA
  have hAp : A = (b : ℝ) ^ 4 * p := by
    change A = (b : ℝ) ^ 4 * (((b : ℝ) ^ 4)⁻¹ * A)
    rw [← mul_assoc, mul_inv_cancel₀ (pow_pos hb 4).ne', one_mul]
  have hroot : Real.sqrt A = (b : ℝ) ^ 2 * Real.sqrt p := by
    rw [hAp, Real.sqrt_mul (by positivity), show (b : ℝ) ^ 4 = ((b : ℝ) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  let M := D - δ • weightedLaplacian ϱ w
  let Q : Matrix (TorusSite (b * N')) (TorusSite (b * N')) ℝ :=
    -laplacian (b * N') + ((b : ℝ) ^ 2)⁻¹ • 1
  let χ := blockCutoff b y
  obtain ⟨u, _, hu⟩ := hAtt y
  let B := u ⬝ᵥ (M *ᵥ u)
  let E := (u - χ) ⬝ᵥ (Q *ᵥ (u - χ))
  have hsize : b ≤ b * N' := Nat.le_mul_of_pos_right b (NeZero.pos N')
  have hSob' : Real.sqrt (∑ x, (u x - χ x) ^ 4) ≤ C * E := by
    have H := hSob b (NeZero.pos b) (b * N') hsize 0 (u - χ)
    exact (le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)).trans H
  have hE : 0 ≤ E := nonneg_of_mul_nonneg_right ((Real.sqrt_nonneg _).trans hSob') hC
  have hm := capacity_compensated_form_lower hD u
  have hB : 0 ≤ B := (mul_nonneg hγ.le (sum_nonneg fun x _ =>
    mul_nonneg (hw x).1 (sq_nonneg _))).trans hm
  have hmass : (∑ x, w x * u x ^ 2) ≤ B / γ := (le_div_iff₀ hγ).mpr
    ((mul_comm _ _).le.trans hm)
  have hsplit := (capacityLower_split (univ.filter (inBlock b y)) w u χ hw
      (fun x hx => cutoff_on_block y x (mem_filter.mp hx).2)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hmass (by norm_num))
      (mul_le_mul_of_nonneg_left hSob' (by positivity : 0 ≤ 2 * Real.sqrt A)))
  have hmain := capacityLower_min hA hγ hC hB hE hsplit
  rw [hroot, show γ * A = (b : ℝ) ^ 2 * (γ * (b : ℝ) ^ 2 * p) by rw [hAp]; ring,
    ← mul_min_of_nonneg _ _ (by positivity)] at hmain
  change capacityWeight b ϱ δ D w y = capacityConst / (b : ℝ) ^ 2 * (B + E) at hu
  rw [hu]
  apply (mul_le_mul_iff_right₀ (show 0 < K * (b : ℝ) ^ 2 by positivity)).mp
  calc
    _ = capacityConst * ((b : ℝ) ^ 2 * min (γ * (b : ℝ) ^ 2 * p) (Real.sqrt p)) := by
      field_simp [hK.ne']
    _ ≤ capacityConst * (K * (B + E)) := mul_le_mul_of_nonneg_left hmain hconst.le
    _ = _ := by
      field_simp [hb.ne']

private theorem capacity_block_card {b N' : ℕ} [NeZero b] [NeZero N']
    (hb : Odd b) (y : TorusSite N') :
    (univ.filter (inBlock b y)).card = b ^ 4 := by
  have he := congrFun (congrFun (blockAvgMulTranspose b hb N') y) y
  simp only [Matrix.mul_apply, Matrix.transpose_apply, blockAvg, Matrix.of_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at he
  replace he : (∑ x with inBlock b y x, ((b : ℝ) ^ 3)⁻¹ * ((b : ℝ) ^ 3)⁻¹) =
      ((b : ℝ) ^ 2)⁻¹ := by
    rw [sum_filter]
    simpa only [apply_ite₂ (· * ·) (inBlock b y _) _ _ _ _, mul_zero] using he
  rw [sum_const, nsmul_eq_mul] at he
  have hb₀ : (b : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne b
  field_simp [hb₀] at he
  exact_mod_cast he

/-- The block mean estimate, paper lines 1084–1087 and conclusion (e.blockmean). -/
public theorem capacity_block_mean_of (hSob : GaussianReference.inequalities.Stmt) :
    ∃ C > (0 : ℝ), ∀ (b N' : ℕ) [NeZero b] [NeZero N'], Odd b →
      ∀ (γ δ Λ ϱ : ℝ), 0 < γ → 1 ≤ γ * (b : ℝ) ^ 2 →
        ∀ (D : Matrix (TorusSite (b * N')) (TorusSite (b * N')) ℝ)
          (w : TorusField (b * N')), IsWeight w → CurvatureBounds γ δ Λ ϱ D w →
          CapacityAttained b ϱ δ D w → ∀ y : TorusSite N',
            ((b : ℝ) ^ 4)⁻¹ * ∑ x ∈ univ.filter (inBlock b y), w x ≤
              C * capacityWeight b ϱ δ D w y := by
  obtain ⟨c, hc, hcap⟩ := capacity_sobolev_of hSob
  refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
  intro b N' _ _ hb γ δ Λ ϱ hγ hbγ D w hw hD hAtt y
  let p := ((b : ℝ) ^ 4)⁻¹ * ∑ x ∈ univ.filter (inBlock b y), w x
  have hp0 : 0 ≤ p := mul_nonneg (by positivity) (sum_nonneg fun x _ => (hw x).1)
  have hp1 : p ≤ 1 := by
    have hsum : (∑ x ∈ univ.filter (inBlock b y), w x) ≤ (b : ℝ) ^ 4 := by
      calc
        _ ≤ ∑ _x ∈ univ.filter (inBlock b y), (1 : ℝ) := sum_le_sum fun x _ => (hw x).2
        _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one, capacity_block_card hb, Nat.cast_pow]
    have hb₀ : (b : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne b
    change ((b : ℝ) ^ 4)⁻¹ * _ ≤ _
    simpa only [inv_mul_cancel₀ (pow_ne_zero 4 hb₀)] using
      mul_le_mul_of_nonneg_left hsum (show 0 ≤ ((b : ℝ) ^ 4)⁻¹ by positivity)
  have hmin : p ≤ min (γ * (b : ℝ) ^ 2 * p) (Real.sqrt p) := by
    refine le_min ?_ (Real.le_sqrt_of_sq_le ?_)
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right hbγ hp0
    · nlinarith only [mul_nonneg hp0 (sub_nonneg.mpr hp1)]
  exact (le_inv_mul_iff₀ hc).mpr ((mul_le_mul_of_nonneg_left hmin hc.le).trans
    (hcap b N' γ δ Λ ϱ hγ D w hw hD hAtt y))

end Phi44.Proofs
