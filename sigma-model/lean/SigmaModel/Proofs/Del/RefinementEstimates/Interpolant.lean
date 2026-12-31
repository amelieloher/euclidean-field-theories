module

public import SigmaModel.Statements.Del.RefinementPieces
import SigmaModel.Proofs.Del.PairedReverse.Tools

/-!
# DelRefinementEstimates: local affine fields
Nodal errors control values of the interpolants, and nodal agreement gives agreement
outside an enlarged disk, P2:L4461 and P2:L4474.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Compact Del

private theorem affine_combination_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u₀ u₁ u₂ v₀ v₁ v₂ : E} {a b c ε : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a+b+c = 1)
    (h₀ : ‖u₀-v₀‖ ≤ ε) (h₁ : ‖u₁-v₁‖ ≤ ε) (h₂ : ‖u₂-v₂‖ ≤ ε) :
    ‖(a • u₀ + b • u₁ + c • u₂) - (a • v₀ + b • v₁ + c • v₂)‖ ≤ ε := by
  rw [show (a • u₀ + b • u₁ + c • u₂) - (a • v₀ + b • v₁ + c • v₂) =
    a • (u₀-v₀) + b • (u₁-v₁) + c • (u₂-v₂) by simp only [smul_sub]; abel]
  calc
    _ ≤ ‖a • (u₀-v₀) + b • (u₁-v₁)‖ + ‖c • (u₂-v₂)‖ := norm_add_le _ _
    _ ≤ ‖a • (u₀-v₀)‖ + ‖b • (u₁-v₁)‖ + ‖c • (u₂-v₂)‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ a*ε + b*ε + c*ε := by
      simp only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
        Real.norm_of_nonneg hc]
      gcongr
    _ = ε := by rw [← add_mul, ← add_mul, h, one_mul]

/-- Nodal agreement up to an error implies the same bound at the interpolated point. -/
theorem affineField_point_error {R : ℕ} [NeZero R] {h : ℝ} (o : Site R R)
    (q q' : Config (Site R R) 3) (z : E2) {ε : ℝ}
    (hn : let p := o + (((⌊z 0/h⌋ : ℤ) : ZMod R), ((⌊z 1/h⌋ : ℤ) : ZMod R))
      ∀ a b : ℕ, a ≤ 1 → b ≤ 1 → ‖(q (p+((a : ZMod R),(b : ZMod R))) : Amb 3) -
        q' (p+((a : ZMod R),(b : ZMod R)))‖ ≤ ε) :
    ‖affineField h o q z - affineField h o q' z‖ ≤ ε := by
  let x := z 0/h - ⌊z 0/h⌋
  let y := z 1/h - ⌊z 1/h⌋
  have hx : 0 ≤ x ∧ x < 1 := ⟨sub_nonneg.mpr (Int.floor_le _),
    Int.fract_lt_one _⟩
  have hy : 0 ≤ y ∧ y < 1 := ⟨sub_nonneg.mpr (Int.floor_le _),
    Int.fract_lt_one _⟩
  unfold affineField
  dsimp only
  by_cases hxy : x+y ≤ 1
  · rw [ite_eq_left hxy, ite_eq_left hxy]
    exact affine_combination_sub_le (by linarith) hx.1 hy.1 (by ring)
      (by simpa [show ((0,0) : Site R R) = 0 from rfl] using hn 0 0 (by decide) (by decide))
      (by simpa using hn 1 0 (by decide) (by decide))
      (by simpa using hn 0 1 (by decide) (by decide))
  · rw [ite_eq_right hxy, ite_eq_right hxy]
    exact affine_combination_sub_le (by linarith) (by linarith) (by linarith) (by ring)
      (by simpa using hn 1 1 (by decide) (by decide))
      (by simpa using hn 1 0 (by decide) (by decide))
      (by simpa using hn 0 1 (by decide) (by decide))

private theorem offset_abs_le {R : ℕ} [NeZero R] {o : ZMod R} {d : ℤ} {b : ℕ}
    (hd : |(d : ℝ)| * 2 < R) (hm : ∃ a < 2*b+1, o+(d : ZMod R) = o-b+a) :
    |(d : ℝ)| ≤ b := by
  have hd' : |d| * 2 < (R : ℤ) := by exact_mod_cast hd
  have hval : ((d : ZMod R).valMinAbs) = d := by
    apply (ZMod.valMinAbs_spec _ _).mpr
    refine ⟨rfl, ?_⟩
    have hlo := le_abs_self d
    have hhi := neg_le_abs d
    exact ⟨by omega, by omega⟩
  obtain ⟨a, ha, h⟩ := hm
  have hda : (d : ZMod R) = (↑((a : ℤ)-b) : ZMod R) := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    apply add_left_cancel (a := o)
    calc
      _ = o-b+a := h
      _ = _ := by ring
  have hab := ZMod.natAbs_min_of_le_div_two R d ((a : ℤ)-b) hda
    (hval ▸ ZMod.natAbs_valMinAbs_le (d : ZMod R))
  have he : |d| ≤ (b : ℤ) := by rw [Int.abs_eq_natAbs]; omega
  exact_mod_cast he

private theorem floor_offset_error {t h : ℝ} (hh : 0 < h) {a : ℕ} (ha : a ≤ 1) :
    |t-h*((⌊t/h⌋ : ℤ)+a)| ≤ h := by
  have hlo := (le_div_iff₀ hh).mp (Int.floor_le (t/h))
  have hhi := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (t/h))
  have ha' : (a : ℝ) ≤ 1 := by exact_mod_cast ha
  have hapos := Nat.cast_nonneg (α := ℝ) a
  rw [abs_le]
  constructor <;> nlinarith

private theorem norm_le_abs_coords (z : E2) : ‖z‖ ≤ |z 0|+|z 1| := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs]
  nlinarith [mul_nonneg (abs_nonneg (z 0)) (abs_nonneg (z 1))]

/-- A point outside the physical change disk has the same interpolant at both endpoints. -/
theorem affineField_eq_of_agreesOff {R : ℕ} [NeZero R] {h : ℝ} (hh : 0 < h)
    (o : Site R R) (q q' : Config (Site R R) 3) {b : ℕ}
    (hag : agreesOff (ball o b) q q') (z : E2)
    (hin : 2*(‖z‖+h) < R*h) (hout : 2*(b+1)*h < ‖z‖) :
    affineField h o q z = affineField h o q' z := by
  have h := affineField_point_error (h := h) o q q' z (ε := 0) ?_
  · exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  · dsimp only
    intro a c ha hc
    have hcoord (i : Fin 2) (s : ℕ) (hs : s ≤ 1) :
        |((⌊z i/h⌋ : ℤ) : ℝ)+(s : ℝ)| * 2 < R := by
      have hb : |z i| ≤ ‖z‖ := PiLp.norm_apply_le z i
      have hd := floor_offset_error hh (t := z i) hs
      have ht := abs_sub_abs_le_abs_sub (h*((↑⌊z i/h⌋ : ℝ)+(s : ℝ))) (z i)
      rw [abs_sub_comm] at ht
      rw [abs_mul, abs_of_pos hh] at ht
      exact lt_of_mul_lt_mul_right (show
        (|((⌊z i/h⌋ : ℤ) : ℝ)+(s : ℝ)| * 2)*h < R*h by nlinarith) hh.le
    rw [hag _ ?_, sub_self, norm_zero]
    intro hmem
    obtain ⟨h₀, h₁⟩ := DelPairedReverse.mem_ball_iff.mp hmem
    have bound (oi : ZMod R) (i : Fin 2) (s : ℕ) (hs : s ≤ 1)
        (hm : ∃ a < 2*b+1, oi+((⌊z i/h⌋ : ℤ) : ZMod R)+s = oi-b+a) :
        |z i| ≤ (b+1)*h := by
      have hd := hcoord i s hs
      have hb := offset_abs_le (d := (⌊z i/h⌋ : ℤ)+s) (by simpa only
        [Int.cast_add, Int.cast_natCast] using hd) (by simpa only
        [Int.cast_add, Int.cast_natCast, ← add_assoc] using hm)
      have hf := floor_offset_error hh (t := z i) hs
      have ht := abs_sub_abs_le_abs_sub (z i) (h*((⌊z i/h⌋ : ℤ)+s))
      rw [abs_mul, abs_of_pos hh] at ht
      push_cast at hb hf ht
      nlinarith
    have h0 : |z 0| ≤ (b+1)*h := bound o.1 0 a ha h₀
    have h1 : |z 1| ≤ (b+1)*h := bound o.2 1 c hc h₁
    linarith [norm_le_abs_coords z]

end SigmaModel.DelRefinementEstimates
