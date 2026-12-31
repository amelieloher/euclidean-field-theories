module

public import SigmaModel.Statements.Compact.Geometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith

/-!
# CompactFoldContract (P2:L1023–1027)

Compare the radial and angular contributions to the inner product before and
after folding and contracting the polar angles.
-/

public section

namespace SigmaModel
namespace CompactFold

open Compact

noncomputable section

private def foldAngle (v : ℝ) : ℝ := min (min v (Real.pi - v)) (Real.pi / 4)

private theorem foldAngle_bounds {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ Real.pi) :
    0 ≤ foldAngle v ∧ foldAngle v ≤ Real.pi / 4 ∧
      foldAngle v ≤ v ∧ foldAngle v ≤ Real.pi - v := by
  unfold foldAngle
  exact ⟨le_min (le_min hv (by linarith)) (by positivity), min_le_right _ _,
    (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _)⟩

private theorem foldAngle_sin {v t : ℝ} (hv : 0 ≤ v) (hv' : v ≤ Real.pi)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ t * foldAngle v ∧ t * foldAngle v ≤ Real.pi / 4 ∧
      0 ≤ Real.sin (t * foldAngle v) ∧ Real.sin (t * foldAngle v) ≤ Real.sin v := by
  obtain ⟨ha, ha', hav, hav'⟩ := foldAngle_bounds hv hv'
  have hb : 0 ≤ t * foldAngle v := mul_nonneg ht.1 ha
  have hba : t * foldAngle v ≤ foldAngle v := by
    simpa using mul_le_mul_of_nonneg_right ht.2 ha
  have hbp := hba.trans ha'
  refine ⟨hb, hbp, Real.sin_nonneg_of_nonneg_of_le_pi hb (by linarith [Real.pi_pos]), ?_⟩
  by_cases h : v ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h
      (hba.trans hav)
  · rw [← Real.sin_pi_sub v]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith) (hba.trans hav')

private theorem foldAngle_diff (v w : ℝ) :
    |foldAngle v - foldAngle w| ≤ |v - w| := by
  unfold foldAngle
  have h := abs_min_sub_min_le_max v (Real.pi - v) w (Real.pi - w)
  rw [show Real.pi - v - (Real.pi - w) = -(v - w) by ring, abs_neg, max_self] at h
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
  exact h

private theorem foldAngle_cos {v w t : ℝ} (hv : 0 ≤ v) (hv' : v ≤ Real.pi)
    (hw : 0 ≤ w) (hw' : w ≤ Real.pi) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Real.cos (v - w) ≤ Real.cos (t * foldAngle v - t * foldAngle w) := by
  have hdiff : |t * foldAngle v - t * foldAngle w| ≤ |v - w| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg ht.1]
    calc
      t * |foldAngle v - foldAngle w| ≤ 1 * |foldAngle v - foldAngle w| :=
        mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
      _ ≤ |v - w| := by simpa only [one_mul] using foldAngle_diff v w
  rw [← Real.cos_abs (v - w), ← Real.cos_abs (t * foldAngle v - t * foldAngle w)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith)
    hdiff

private def polarAngle {n : ℕ} (e q : Sph n) : ℝ :=
  Real.arccos (inner ℝ (e : Amb n) (q : Amb n))

private def polarDir {n : ℕ} (e q : Sph n) : Amb n :=
  hat ((q : Amb n) - inner ℝ (e : Amb n) (q : Amb n) • (e : Amb n))

private structure PolarFacts {n : ℕ} (e q : Sph n) : Prop where
  angle_nonneg : 0 ≤ polarAngle e q
  angle_le : polarAngle e q ≤ Real.pi
  orthogonal : inner ℝ (e : Amb n) (polarDir e q) = 0
  dir_le : ‖polarDir e q‖ ≤ 1
  dir_unit : Real.sin (polarAngle e q) ≠ 0 → ‖polarDir e q‖ = 1
  repr : (q : Amb n) =
    Real.cos (polarAngle e q) • (e : Amb n) + Real.sin (polarAngle e q) • polarDir e q

private theorem polarFacts {n : ℕ} (e q : Sph n) : PolarFacts e q := by
  let c := inner ℝ (e : Amb n) (q : Amb n)
  let w := (q : Amb n) - c • (e : Amb n)
  have he : ‖(e : Amb n)‖ = 1 := by simp
  have hq : ‖(q : Amb n)‖ = 1 := by simp
  have hc : |c| ≤ 1 := by
    simpa [c, he, hq] using abs_real_inner_le_norm (e : Amb n) (q : Amb n)
  have hcos : Real.cos (polarAngle e q) = c :=
    Real.cos_arccos (abs_le.mp hc).1 (abs_le.mp hc).2
  have hw : inner ℝ (e : Amb n) w = 0 := by
    simp [w, c, inner_sub_right, real_inner_smul_right, he]
  have hnorm : ‖w‖ = Real.sin (polarAngle e q) := by
    have hsq : ‖w‖ ^ 2 = 1 - c ^ 2 := by
      rw [show w = (q : Amb n) - c • (e : Amb n) by rfl, norm_sub_sq_real,
        norm_smul, he, hq, real_inner_smul_right, real_inner_comm (e : Amb n) (q : Amb n),
        mul_one, Real.norm_eq_abs, sq_abs]
      change 1 ^ 2 - 2 * (c * c) + c ^ 2 = _
      ring
    have hs := Real.sin_sq_add_cos_sq (polarAngle e q)
    rw [hcos] at hs
    have hsin : 0 ≤ Real.sin (polarAngle e q) := Real.sin_nonneg_of_nonneg_of_le_pi
      (Real.arccos_nonneg c) (Real.arccos_le_pi c)
    nlinarith [norm_nonneg w]
  have hd : polarDir e q = ‖w‖⁻¹ • w := rfl
  have hdir : w ≠ 0 → ‖polarDir e q‖ = 1 := by
    intro hz
    rw [hd, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  refine ⟨Real.arccos_nonneg c, Real.arccos_le_pi c, ?_, ?_, ?_, ?_⟩
  · rw [hd, real_inner_smul_right, hw, mul_zero]
  · by_cases hz : w = 0
    · simp [hd, hz]
    · rw [hdir hz]
  · intro hs
    apply hdir
    intro hz
    apply hs
    rw [← hnorm, hz, norm_zero]
  · rw [hcos, ← hnorm, hd]
    have hscale : ‖w‖ • (‖w‖⁻¹ • w) = w := by
      by_cases hz : w = 0
      · simp [hz]
      · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]
    rw [hscale]
    dsimp [w]
    abel

private theorem fold_repr {n : ℕ} (e q : Sph n) (t : ℝ) :
    compactFoldContract e q t =
    Real.cos (t * foldAngle (polarAngle e q)) • (e : Amb n) +
      Real.sin (t * foldAngle (polarAngle e q)) • polarDir e q := rfl

private def polarPoint {n : ℕ} (e q : Sph n) (a : ℝ) : Amb n :=
  Real.cos a • (e : Amb n) + Real.sin a • polarDir e q

private theorem polarPoint_inner {n : ℕ} (e q q' : Sph n) (a b : ℝ) :
    inner ℝ (polarPoint e q a) (polarPoint e q' b) =
      Real.cos (a - b) -
        Real.sin a * Real.sin b * (1 - inner ℝ (polarDir e q) (polarDir e q')) := by
  have he : ‖(e : Amb n)‖ = 1 := by simp
  have hq := (polarFacts e q).orthogonal
  have hq' := (polarFacts e q').orthogonal
  have hqrev : inner ℝ (polarDir e q) (e : Amb n) = 0 := by
    rw [real_inner_comm, hq]
  simp only [polarPoint, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hq', hqrev, real_inner_self_eq_norm_sq, he, one_pow,
    mul_zero, add_zero, zero_add, mul_one, Real.cos_sub]
  ring

private theorem fold_norm {n : ℕ} (e q : Sph n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖compactFoldContract e q t‖ = 1 := by
  let a := t * foldAngle (polarAngle e q)
  have h := polarFacts e q
  have hs := foldAngle_sin h.angle_nonneg h.angle_le ht
  have hp : compactFoldContract e q t = polarPoint e q a := rfl
  have hsq : ‖polarPoint e q a‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, polarPoint_inner, sub_self, Real.cos_zero,
      real_inner_self_eq_norm_sq]
    change 1 - Real.sin a * Real.sin a * (1 - ‖polarDir e q‖ ^ 2) = 1
    by_cases hz : Real.sin a = 0
    · simp [hz]
    · have hsin : Real.sin (polarAngle e q) ≠ 0 := by
        have hnonneg : 0 ≤ Real.sin a := hs.2.2.1
        have hle : Real.sin a ≤ Real.sin (polarAngle e q) := hs.2.2.2
        exact fun hzero => hz (by linarith)
      rw [h.dir_unit hsin]
      ring
  rw [hp]
  nlinarith [norm_nonneg (polarPoint e q a)]

private theorem fold_chord {n : ℕ} (e q q' : Sph n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖compactFoldContract e q t - compactFoldContract e q' t‖ ≤
      ‖(q : Amb n) - (q' : Amb n)‖ := by
  let v := polarAngle e q
  let w := polarAngle e q'
  let a := t * foldAngle v
  let b := t * foldAngle w
  let c := 1 - inner ℝ (polarDir e q) (polarDir e q')
  have hq := polarFacts e q
  have hq' := polarFacts e q'
  have hc : 0 ≤ c := by
    have hinner := real_inner_le_norm (polarDir e q) (polarDir e q')
    have hm : ‖polarDir e q‖ * ‖polarDir e q'‖ ≤ 1 * 1 :=
      mul_le_mul hq.dir_le hq'.dir_le (norm_nonneg _) zero_le_one
    dsimp [c]
    linarith
  have hsin := foldAngle_sin hq.angle_nonneg hq.angle_le ht
  have hsin' := foldAngle_sin hq'.angle_nonneg hq'.angle_le ht
  have hm : Real.sin a * Real.sin b ≤ Real.sin v * Real.sin w :=
    mul_le_mul hsin.2.2.2 hsin'.2.2.2 hsin'.2.2.1 (hsin.2.2.1.trans hsin.2.2.2)
  have hm' := mul_le_mul_of_nonneg_right hm hc
  have hcos : Real.cos (v - w) ≤ Real.cos (a - b) :=
    foldAngle_cos hq.angle_nonneg hq.angle_le hq'.angle_nonneg hq'.angle_le ht
  have hinner : inner ℝ (q : Amb n) (q' : Amb n) ≤
      inner ℝ (compactFoldContract e q t) (compactFoldContract e q' t) := by
    have hin : inner ℝ (q : Amb n) (q' : Amb n) =
        Real.cos (v - w) - Real.sin v * Real.sin w * c :=
      (congrArg₂ (inner ℝ) hq.repr hq'.repr).trans (polarPoint_inner e q q' v w)
    rw [hin, show compactFoldContract e q t = polarPoint e q a by rfl,
      show compactFoldContract e q' t = polarPoint e q' b by rfl, polarPoint_inner]
    change Real.cos (v - w) - Real.sin v * Real.sin w * c ≤
      Real.cos (a - b) - Real.sin a * Real.sin b * c
    linarith
  have hsq : ‖compactFoldContract e q t - compactFoldContract e q' t‖ ^ 2 ≤
      ‖(q : Amb n) - (q' : Amb n)‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, fold_norm e q ht, fold_norm e q' ht,
      show ‖(q : Amb n)‖ = 1 by simp, show ‖(q' : Amb n)‖ = 1 by simp]
    linarith
  nlinarith [norm_nonneg (compactFoldContract e q t - compactFoldContract e q' t),
    norm_nonneg ((q : Amb n) - (q' : Amb n))]

private theorem foldAngle_chord {n : ℕ} (e q : Sph n) :
    foldAngle (polarAngle e q) ≤ Real.pi / 2 * ‖(q : Amb n) - (e : Amb n)‖ := by
  let v := polarAngle e q
  let a := foldAngle v
  have h := polarFacts e q
  obtain ⟨ha, ha', _, _⟩ := foldAngle_bounds h.angle_nonneg h.angle_le
  have hs := foldAngle_sin h.angle_nonneg h.angle_le
    (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by simp)
  have hsin : Real.sin a ≤ Real.sin v := by simpa [a, v] using hs.2.2.2
  have hc : Real.cos v = inner ℝ (e : Amb n) (q : Amb n) := by
    have hc' : |inner ℝ (e : Amb n) (q : Amb n)| ≤ 1 := by
      simpa using abs_real_inner_le_norm (e : Amb n) (q : Amb n)
    exact Real.cos_arccos (abs_le.mp hc').1 (abs_le.mp hc').2
  have hsq : ‖(q : Amb n) - (e : Amb n)‖ ^ 2 = 2 - 2 * Real.cos v := by
    rw [norm_sub_sq_real, real_inner_comm (e : Amb n) (q : Amb n), ← hc,
      show ‖(q : Amb n)‖ = 1 by simp, show ‖(e : Amb n)‖ = 1 by simp]
    ring
  have hsin_chord : Real.sin v ≤ ‖(q : Amb n) - (e : Amb n)‖ := by
    have htrig := Real.sin_sq_add_cos_sq v
    have hnonneg : 0 ≤ Real.sin v :=
      Real.sin_nonneg_of_nonneg_of_le_pi h.angle_nonneg h.angle_le
    nlinarith [sq_nonneg (1 - Real.cos v), norm_nonneg ((q : Amb n) - (e : Amb n))]
  have hsa : 2 / Real.pi * a ≤ Real.sin a :=
    Real.mul_le_sin ha (by linarith [Real.pi_pos])
  have hpos : 0 < Real.pi / 2 := by positivity
  calc
    a = Real.pi / 2 * (2 / Real.pi * a) := by field_simp [Real.pi_ne_zero]
    _ ≤ Real.pi / 2 * Real.sin a := mul_le_mul_of_nonneg_left hsa hpos.le
    _ ≤ Real.pi / 2 * ‖(q : Amb n) - (e : Amb n)‖ :=
      mul_le_mul_of_nonneg_left (hsin.trans hsin_chord) hpos.le

private theorem fold_speed {n : ℕ} (e q : Sph n) (t : ℝ) :
    ‖deriv (compactFoldContract e q) t‖ ≤ Real.pi * ‖(q : Amb n) - (e : Amb n)‖ := by
  let a := foldAngle (polarAngle e q)
  have h := polarFacts e q
  have ha : 0 ≤ a := (foldAngle_bounds h.angle_nonneg h.angle_le).1
  have hd : HasDerivAt (fun s : ℝ => s * a) a t := by
    simpa using (hasDerivAt_id t).mul_const a
  have hderiv := (hd.cos.smul_const (e : Amb n)).add
    (hd.sin.smul_const (polarDir e q))
  have hd' : HasDerivAt (compactFoldContract e q)
      ((-Real.sin (t * a) * a) • (e : Amb n) +
        (Real.cos (t * a) * a) • polarDir e q) t := hderiv
  rw [hd'.deriv]
  have hsin : ‖(-Real.sin (t * a) * a) • (e : Amb n)‖ ≤ a := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg ha,
      show ‖(e : Amb n)‖ = 1 by simp, mul_one]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) ha
  have hcos : ‖(Real.cos (t * a) * a) • polarDir e q‖ ≤ a := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ha]
    have hm : |Real.cos (t * a)| * a ≤ a := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) ha
    calc
      |Real.cos (t * a)| * a * ‖polarDir e q‖ ≤ a * 1 :=
        mul_le_mul hm h.dir_le (norm_nonneg _) ha
      _ = a := mul_one _
  calc
    _ ≤ a + a := (norm_add_le _ _).trans (add_le_add hsin hcos)
    _ ≤ Real.pi * ‖(q : Amb n) - (e : Amb n)‖ := by
      have hb : a ≤ Real.pi / 2 * ‖(q : Amb n) - (e : Amb n)‖ := foldAngle_chord e q
      linarith

private theorem fold_at_one {n : ℕ} (e q : Sph n)
    (hv : polarAngle e q ≤ Real.pi / 4) : compactFoldContract e q 1 = (q : Amb n) := by
  have ha : foldAngle (polarAngle e q) = polarAngle e q := by
    unfold foldAngle
    rw [min_eq_left (by linarith [Real.pi_pos] : polarAngle e q ≤ Real.pi - polarAngle e q),
      min_eq_left hv]
  rw [fold_repr, one_mul, ha]
  exact (polarFacts e q).repr.symm

end

end CompactFold

theorem CompactFoldContract.proof : CompactFoldContract.Stmt := by
  intro n _
  refine ⟨Real.pi, Real.pi_pos, fun e q q' => ⟨?_, ?_, ?_⟩⟩
  · intro t ht
    exact ⟨CompactFold.fold_norm e q ht, CompactFold.fold_chord e q q' ht,
      CompactFold.fold_speed e q t⟩
  · simp [compactFoldContract]
  · exact CompactFold.fold_at_one e q

end SigmaModel
