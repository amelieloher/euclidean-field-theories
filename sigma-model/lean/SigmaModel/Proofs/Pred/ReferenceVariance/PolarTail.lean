module

public import SigmaModel.Statements.Pred.MatrixFacts
public import SigmaModel.Proofs.Bg.Kernels.LogSum.LatticeLogSum
public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.EnergyBounds

/-!
# Cut polar tail
P2:L5461–5463, L919–924. Compare the removed disk with a centered
square of side `R / (2 * L)`, using the full logarithmic sum on both squares.
-/

public section

namespace SigmaModel

open Bg Bg.GreenBounds Finset

namespace CutPolarTail

private noncomputable def q {s : ℕ} (x : Site s s) : ℝ :=
  ∑ j, torusMomentum x j ^ 2

private theorem q_eq {s : ℕ} [NeZero s] (x : Site s s) :
    q x = ((2 * Real.pi) ^ 2 / (s : ℝ) ^ 2) * latticeRadius (centeredSite x) ^ 2 := by
  have hs : (s : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
  rw [q, latticeRadius_sq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [torusMomentum, centeredSite, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp

private theorem q_zero (s : ℕ) : q (0 : Site s s) = 0 := by
  simp [q, torusMomentum]

private theorem centered_embed (m R : ℕ) [NeZero m] [NeZero R] (hm : 2 * m < R)
    (x : Site m m) :
    centeredSite (reduceSite R R (centeredSite x)) = centeredSite x := by
  apply centeredSite_reduce_of_radius_lt
  exact (latticeRadius_centeredSite_le m x).trans_lt (by
    have h : 2 * (m : ℝ) < R := by exact_mod_cast hm
    linarith)

private def embed (m R : ℕ) [NeZero m] [NeZero R] (hm : 2 * m < R) :
    Site m m ↪ Site R R :=
  ⟨fun x => reduceSite R R (centeredSite x), fun {x y} h => by
    have he := congrArg centeredSite h
    change centeredSite (reduceSite R R (centeredSite x)) =
      centeredSite (reduceSite R R (centeredSite y)) at he
    rw [centered_embed m R hm, centered_embed m R hm] at he
    simpa only [reduce_centeredSite] using congrArg (reduceSite m m) he⟩

private theorem embed_weight (m R : ℕ) [NeZero m] [NeZero R] (hm : 2 * m < R)
    (x : Site m m) :
    (q (embed m R hm x))⁻¹ / (R : ℝ)^2 = (q x)⁻¹ / (m : ℝ)^2 := by
  have h : centeredSite (embed m R hm x) = centeredSite x := centered_embed m R hm x
  rw [q_eq, q_eq, h]
  rw [mul_inv, mul_inv, inv_div, inv_div]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hR0 : (R : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne R
  field_simp [Real.pi_ne_zero]

private theorem mem_embed_of_small (m R : ℕ) [NeZero m] [NeZero R]
    (hm : 2 * m < R) (x : Site R R) (hx : latticeRadius (centeredSite x) < (m : ℝ)/2) :
    x ∈ univ.map (embed m R hm) := by
  let y := reduceSite m m (centeredSite x)
  have hy : centeredSite y = centeredSite x := centeredSite_reduce_of_radius_lt m _ hx
  refine mem_map.mpr ⟨y, mem_univ _, ?_⟩
  change reduceSite R R (centeredSite y) = x
  rw [hy, reduce_centeredSite]

private theorem disk_radius {L R m : ℕ} [NeZero R] [NeZero m]
    (hL : 0 < L) (hRm : R ≤ 3 * m * L) (x : Site R R)
    (hx : q x < 1 / (L : ℝ)^2) : latticeRadius (centeredSite x) < (m : ℝ)/2 := by
  have hR : 0 < (R : ℝ) := by exact_mod_cast NeZero.pos R
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hm : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
  have hRm' : (R : ℝ) ≤ 3 * (m : ℝ) * L := by exact_mod_cast hRm
  have hpi : 3 < Real.pi := Real.pi_gt_three
  rw [q_eq, div_mul_eq_mul_div] at hx
  have h := (lt_div_iff₀ (by positivity : 0 < (L : ℝ)^2)).mp hx
  have h' : ((2 * Real.pi) * latticeRadius (centeredSite x) * L)^2 < (R : ℝ)^2 := by
    have he : (2 * Real.pi)^2 * latticeRadius (centeredSite x)^2 * (L : ℝ)^2 /
        (R : ℝ)^2 < 1 := by convert h using 1; ring
    have hh := (div_lt_iff₀ (by positivity : 0 < (R : ℝ)^2)).mp he
    nlinarith only [hh]
  have hprod : (2 * Real.pi) * latticeRadius (centeredSite x) * L < R := by
    by_contra! hc
    exact (not_lt_of_ge (pow_le_pow_left₀ hR.le hc 2)) h'
  by_contra! hn
  have ht := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hn (show 0 ≤ 2 * Real.pi by positivity)) hL'.le
  have ht' := mul_lt_mul_of_pos_right hpi (mul_pos hm hL')
  nlinarith only [hprod, ht, ht', hRm']

private theorem normalized_full_sum (C : ℝ)
    (hlog : ∀ (s : ℕ) [NeZero s],
      |(∑ k ∈ univ.erase (0 : Site s s), (q k)⁻¹) / (s : ℝ)^2 -
        Real.log s / (2 * Real.pi)| ≤ C)
    (s : ℕ) [NeZero s] :
    |(∑ k : Site s s, (q k)⁻¹ / (s : ℝ)^2) - Real.log s / (2 * Real.pi)| ≤ C := by
  rw [← sum_div, ← sum_erase_add _ _ (mem_univ (0 : Site s s)), q_zero, inv_zero, add_zero]
  exact hlog s

private theorem box_tail (L R m : ℕ) [NeZero R] [NeZero m]
    (hL : 0 < L) (hmR : 2 * m < R) (hmL : m * L ≤ R) (hRm : R ≤ 3 * m * L) :
    let e := embed m R hmR
    let D := univ.filter (fun x : Site R R => q x < 1 / (L : ℝ)^2)
    let I := univ.filter (fun x : Site R R => 1 / (L : ℝ)^2 ≤ q x)
    let w := fun x : Site R R => (q x)⁻¹ / (R : ℝ)^2
    (∑ x ∈ I, w x) = (∑ x, w x) -
      (∑ x : Site m m, (q x)⁻¹ / (m : ℝ)^2) +
      (∑ x ∈ univ.map e \ D, w x) ∧
    0 ≤ (∑ x ∈ univ.map e \ D, w x) ∧
    (∑ x ∈ univ.map e \ D, w x) ≤ 1 ∧
    (D.card : ℝ) * (L : ℝ)^2 / (R : ℝ)^2 ≤ 1 := by
  classical
  dsimp only
  let e := embed m R hmR
  let D := univ.filter (fun x : Site R R => q x < 1 / (L : ℝ)^2)
  let I := univ.filter (fun x : Site R R => 1 / (L : ℝ)^2 ≤ q x)
  let w := fun x : Site R R => (q x)⁻¹ / (R : ℝ)^2
  let B : Finset (Site R R) := univ.map e
  have hD : D ⊆ B := by
    intro x hx
    exact mem_embed_of_small m R hmR x (disk_radius hL hRm x (mem_filter.mp hx).2)
  have hI : univ \ D = I := by
    ext x
    simp [D, I, not_lt]
  have hs₁ := sum_sdiff (f := w) (subset_univ D)
  rw [hI] at hs₁
  have hs₂ := sum_sdiff (f := w) hD
  have hs₃ : ∑ x ∈ B, w x = ∑ x : Site m m, (q x)⁻¹ / (m : ℝ)^2 := by
    rw [show B = univ.map e from rfl, sum_map]
    exact sum_congr rfl fun x _ => embed_weight m R hmR x
  have hcard : B.card = m^2 := by
    simp [B, Fintype.card_prod, ZMod.card, pow_two]
  have hmL' : (m : ℝ) * L ≤ R := by exact_mod_cast hmL
  have hcount : (B.card : ℝ) * (L : ℝ)^2 / (R : ℝ)^2 ≤ 1 := by
    have hr : 0 < (R : ℝ) := by exact_mod_cast NeZero.pos R
    rw [hcard, Nat.cast_pow, div_le_iff₀ (by positivity : 0 < (R : ℝ)^2)]
    nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ (m : ℝ)*L) hmL' 2]
  refine ⟨by linarith, sum_nonneg (fun x _ => by dsimp [w, q]; positivity), ?_, ?_⟩
  · calc
      ∑ x ∈ B \ D, w x ≤ ∑ _x ∈ B \ D, (L : ℝ)^2 / (R : ℝ)^2 := by
        apply sum_le_sum
        intro x hx
        have hq : 1 / (L : ℝ)^2 ≤ q x := le_of_not_gt (fun h =>
          (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _, h⟩))
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hp : 0 < 1 / (L : ℝ)^2 := by positivity
        simpa only [one_div, inv_inv] using inv_anti₀ hp hq
      _ ≤ (B.card : ℝ) * (L : ℝ)^2 / (R : ℝ)^2 := by
        rw [sum_const, nsmul_eq_mul, ← mul_div_assoc]
        gcongr
        exact sdiff_subset
      _ ≤ 1 := hcount
  · exact (by gcongr : _ ≤
      (B.card : ℝ) * (L : ℝ)^2 / (R : ℝ)^2).trans hcount

end CutPolarTail

open CutPolarTail in
theorem CutPolarTail.proof : CutPolarTail.Stmt := by
  classical
  obtain ⟨C, hC, hlog⟩ := Bg.LatticeLogSum.proof
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  refine ⟨2*C + Real.log 3 / (2*Real.pi) + 1, by positivity, ?_⟩
  intro L R _ hL hR
  let m := R / (2 * L)
  have hm₂ : 2 ≤ m := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  let _ : NeZero m := ⟨by omega⟩
  have hdiv : m * (2 * L) ≤ R := Nat.div_mul_le_self _ _
  have hrem := Nat.mod_lt R (show 0 < 2*L by omega)
  have hsum : R % (2*L) + 2*L*m = R := Nat.mod_add_div R (2*L)
  have hmR : 2 * m < R := by nlinarith only [hdiv, hm₂, hL]
  have hmL : m * L ≤ R := by nlinarith only [hdiv]
  have hRm : R ≤ 3 * m * L := by
    have ht' : 2*L ≤ m*L := Nat.mul_le_mul_right L hm₂
    nlinarith only [hrem, hsum, ht']
  obtain ⟨he, hl, hu, hc⟩ := box_tail L R m (by omega) hmR hmL hRm
  have hlogR := normalized_full_sum C hlog R
  have hlogm := normalized_full_sum C hlog m
  have hL' : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
  have hR' : 0 < (R : ℝ) := by exact_mod_cast NeZero.pos R
  have hp : 0 < 2 * Real.pi := by positivity
  have hlow : 1 ≤ (R : ℝ) / ((m : ℝ)*L) :=
    (le_div_iff₀ (by positivity)).mpr (by simpa only [one_mul] using
      (show (m : ℝ)*L ≤ R by exact_mod_cast hmL))
  have hhigh : (R : ℝ) / ((m : ℝ)*L) ≤ 3 :=
    (div_le_iff₀ (by positivity)).mpr (by
      rw [← mul_assoc]
      exact_mod_cast hRm)
  have hlogq := Real.log_le_log (by positivity : 0 < (R : ℝ)/((m : ℝ)*L)) hhigh
  have hlogq₀ := Real.log_nonneg hlow
  rw [Real.log_div hR'.ne' (by positivity), Real.log_mul hm'.ne' hL'.ne'] at hlogq hlogq₀
  have hd : |Real.log R / (2*Real.pi) - Real.log m / (2*Real.pi) -
      Real.log L / (2*Real.pi)| ≤ Real.log 3 / (2*Real.pi) := by
    rw [← sub_div, ← sub_div, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hp.le
  change |(∑ x ∈ univ.filter (fun x : Site R R => 1 / (L : ℝ)^2 ≤ q x),
      (q x)⁻¹) / (R : ℝ)^2 - Real.log L / (2*Real.pi)| ≤ _ ∧ _
  rw [sum_div, he]
  refine ⟨?_, hc.trans (by linarith [show 0 ≤ Real.log 3 / (2*Real.pi) by positivity])⟩
  rw [abs_le] at hlogR hlogm hd ⊢
  constructor <;> linarith

end SigmaModel
