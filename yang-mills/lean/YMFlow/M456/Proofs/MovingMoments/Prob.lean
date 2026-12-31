module

public import YMFlow.M456.Statements.Common
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import YMFlow.Lib.Misc.XR1
public import YMFlow.Lib.Misc.XR2

/-!
# l.movingmoments: `L^p` bounds

Rules for the bounds `LpLe μ p f b` (M456 `LpLe`) on a probability space: Hölder's inequality, sums,
comparison of exponents, and the bound of an integral by the `L¹` norm. Then the two abstract steps of the
proof of l.movingmoments: the replacement of one factor of a moment by an approximation and the product rule
(13:291-295), and the comparison of two products of two factors (13:297).
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M456.Proofs.MovingMoments

open YMFlow YMFlow.M456

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ## Rules -/

theorem lpLe_memLp {p : ℝ≥0∞} {f : Ω → ℝ} {b : ℝ} (h : LpLe μ p f b) : MemLp f p μ :=
  ⟨h.1, lt_of_le_of_lt h.2 ENNReal.ofReal_lt_top⟩

theorem lpLe_integrable [IsProbabilityMeasure μ] {p : ℝ≥0∞} {f : Ω → ℝ} {b : ℝ} (hp : 1 ≤ p)
    (h : LpLe μ p f b) : Integrable f μ :=
  memLp_one_iff_integrable.mp ((lpLe_memLp h).mono_exponent hp)

theorem lpLe_mono {p : ℝ≥0∞} {f : Ω → ℝ} {a b : ℝ} (h : LpLe μ p f a) (hab : a ≤ b) : LpLe μ p f b :=
  ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal hab)⟩

theorem lpLe_exp_mono [IsProbabilityMeasure μ] {p q : ℝ≥0∞} {f : Ω → ℝ} {a : ℝ} (hpq : p ≤ q)
    (h : LpLe μ q f a) : LpLe μ p f a :=
  ⟨h.1, (eLpNorm_le_eLpNorm_of_exponent_le hpq h.1).trans h.2⟩

theorem lpLe_neg {p : ℝ≥0∞} {f : Ω → ℝ} {a : ℝ} (h : LpLe μ p f a) : LpLe μ p (-f) a :=
  ⟨h.1.neg, by rw [eLpNorm_neg]; exact h.2⟩

theorem lpLe_mul {p q r : ℝ≥0∞} [hpqr : ENNReal.HolderTriple p q r] {f g : Ω → ℝ} {a b : ℝ}
    (hf : LpLe μ p f a) (hg : LpLe μ q g b) (ha : 0 ≤ a) : LpLe μ r (f * g) (a * b) := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  have h := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := r) hg.1 hf.1
  have e : (f • g) = f * g := rfl
  rw [e] at h
  rw [ENNReal.ofReal_mul ha]
  exact h.trans (mul_le_mul' hf.2 hg.2)

theorem lpLe_add {p : ℝ≥0∞} {f g : Ω → ℝ} {a b : ℝ} (hp : 1 ≤ p) (hf : LpLe μ p f a)
    (hg : LpLe μ p g b) (ha : 0 ≤ a) (hb : 0 ≤ b) : LpLe μ p (f + g) (a + b) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  rw [ENNReal.ofReal_add ha hb]
  exact (eLpNorm_add_le hf.1 hg.1 hp).trans (add_le_add hf.2 hg.2)

theorem lpLe_sub {p : ℝ≥0∞} {f g : Ω → ℝ} {a b : ℝ} (hp : 1 ≤ p) (hf : LpLe μ p f a)
    (hg : LpLe μ p g b) (ha : 0 ≤ a) (hb : 0 ≤ b) : LpLe μ p (f - g) (a + b) := by
  rw [sub_eq_add_neg]
  exact lpLe_add hp hf (lpLe_neg hg) ha hb

theorem lpLe_sum {β : Type} {p : ℝ≥0∞} (hp : 1 ≤ p) (s : Finset β) {F : β → Ω → ℝ} {b : β → ℝ}
    (h : ∀ i ∈ s, LpLe μ p (F i) (b i)) (hb : ∀ i ∈ s, 0 ≤ b i) :
    LpLe μ p (fun x => ∑ i ∈ s, F i x) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨aestronglyMeasurable_const, by simp⟩
  | insert a s ha ih =>
    have e : (fun x => ∑ i ∈ insert a s, F i x) = F a + fun x => ∑ i ∈ s, F i x := by
      funext x
      rw [Finset.sum_insert ha]
      rfl
    rw [e, Finset.sum_insert ha]
    exact lpLe_add hp (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) fun i hi => hb i (Finset.mem_insert_of_mem hi))
      (hb a (Finset.mem_insert_self a s)) (Finset.sum_nonneg fun i hi => hb i (Finset.mem_insert_of_mem hi))

theorem lpLe_const [IsProbabilityMeasure μ] {p : ℝ≥0∞} (c : ℝ) : LpLe μ p (fun _ => c) |c| :=
  YMFlow.Lib.Misc.lpLe_of_bound aestronglyMeasurable_const fun _ => le_rfl

/-- `|E[fg]| ≤ ‖f‖₂‖g‖₂`. -/
theorem abs_integral_mul_le_two {f g : Ω → ℝ} {a b : ℝ} (hf : LpLe μ 2 f a) (hg : LpLe μ 2 g b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : |∫ x, f x * g x ∂μ| ≤ a * b :=
  YMFlow.Lib.Misc.lpLe_abs_integral_le (lpLe_mul (r := 1) hf hg ha) (mul_nonneg ha hb)

/-- The product of two functions in `L⁶` is in `L³`. -/
theorem lpLe_mul66 {f g : Ω → ℝ} {a b : ℝ} (hf : LpLe μ 6 f a) (hg : LpLe μ 6 g b) (ha : 0 ≤ a) :
    LpLe μ 3 (f * g) (a * b) := by
  exact lpLe_mul (hpqr := YMFlow.Lib.Misc.holder663) hf hg ha

/-- `L⁶ · L³ ⊂ L²`. -/
theorem lpLe_mul63 {f g : Ω → ℝ} {a b : ℝ} (hf : LpLe μ 6 f a) (hg : LpLe μ 3 g b) (ha : 0 ≤ a) :
    LpLe μ 2 (f * g) (a * b) := by
  exact lpLe_mul (hpqr := YMFlow.Lib.Misc.holder632) hf hg ha

/-- `L³ · L³ ⊂ L^{3/2} ⊂ L¹`, written as `|E[fg]| ≤ ‖f‖₃‖g‖₃`. -/
theorem abs_integral_mul_le_three [IsProbabilityMeasure μ] {f g : Ω → ℝ} {a b : ℝ}
    (hf : LpLe μ 3 f a) (hg : LpLe μ 3 g b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |∫ x, f x * g x ∂μ| ≤ a * b :=
  abs_integral_mul_le_two (lpLe_exp_mono (by norm_num) hf) (lpLe_exp_mono (by norm_num) hg) ha hb

/-! ## Replacing one factor -/

section Abstract

variable [IsProbabilityMeasure μ]

/-- `|E[WG] - cE[G]| ≤ ‖W - c‖₃‖G‖₃`. -/
theorem abs_integral_mul_sub_const_le {W G : Ω → ℝ} {c δ b : ℝ} (hW : LpLe μ 3 (fun x => W x - c) δ)
    (hG : LpLe μ 3 G b) (hδ : 0 ≤ δ) (hb : 0 ≤ b) :
    Integrable (fun x => W x * G x) μ ∧ |∫ x, W x * G x ∂μ - c * ∫ x, G x ∂μ| ≤ δ * b := by
  have h1 : Integrable (fun x => (W x - c) * G x) μ :=
    lpLe_integrable (le_refl _) (lpLe_mul (r := 1) (lpLe_exp_mono (p := 2) (by norm_num) hW)
      (lpLe_exp_mono (p := 2) (by norm_num) hG) hδ)
  have h2 : Integrable G μ := lpLe_integrable (by norm_num) hG
  have e : (fun x => W x * G x) = fun x => (W x - c) * G x + c * G x := by
    funext x; ring
  have h3 : Integrable (fun x => c * G x) μ := h2.const_mul c
  have h13 : Integrable (fun x => (W x - c) * G x + c * G x) μ := h1.add h3
  have hi : Integrable (fun x => W x * G x) μ := by rw [e]; exact h13
  refine ⟨hi, ?_⟩
  rw [e, integral_add h1 h3, integral_const_mul, add_sub_cancel_right]
  exact abs_integral_mul_le_three hW hG hδ hb

/-- The second moment by one replacement (13:291-295, `l = 2`): if `‖g - Z₀‖₂ ≤ δ`, `E[gZ₁] = E[W]` and
`‖W - c‖₃ ≤ δ'`, then `|E[Z₀Z₁] - c| ≤ δB + δ'`. -/
theorem moment_two {Z0 Z1 g W : Ω → ℝ} {B δ δ' c : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ')
    (h0 : LpLe μ 6 Z0 B) (h1 : LpLe μ 6 Z1 B) (hg : LpLe μ 2 (fun x => g x - Z0 x) δ)
    (hW : LpLe μ 3 (fun x => W x - c) δ') (hibp : ∫ x, g x * Z1 x ∂μ = ∫ x, W x ∂μ) :
    |∫ x, Z0 x * Z1 x ∂μ - c| ≤ δ * B + δ' := by
  have h0' : LpLe μ 2 Z0 B := lpLe_exp_mono (by norm_num) h0
  have h1' : LpLe μ 2 Z1 B := lpLe_exp_mono (by norm_num) h1
  have i1 : Integrable (fun x => (g x - Z0 x) * Z1 x) μ :=
    lpLe_integrable (le_refl _) (lpLe_mul (r := 1) hg h1' hδ)
  have i2 : Integrable (fun x => Z0 x * Z1 x) μ :=
    lpLe_integrable (le_refl _) (lpLe_mul (r := 1) h0' h1' hB)
  have i3 : Integrable (fun x => g x * Z1 x) μ := by
    have : (fun x => g x * Z1 x) = fun x => (g x - Z0 x) * Z1 x + Z0 x * Z1 x := by
      funext x; ring
    rw [this]; exact i1.add i2
  have e : ∫ x, Z0 x * Z1 x ∂μ = ∫ x, g x * Z1 x ∂μ - ∫ x, (g x - Z0 x) * Z1 x ∂μ := by
    rw [← integral_sub i3 i1]
    congr 1; funext x; ring
  have hc := abs_integral_mul_sub_const_le (G := fun _ => (1 : ℝ)) hW (lpLe_const 1) hδ' (abs_nonneg 1)
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul, abs_one] at hc
  rw [e, hibp]
  have := abs_integral_mul_le_two hg h1' hδ hB
  calc |∫ x, W x ∂μ - ∫ x, (g x - Z0 x) * Z1 x ∂μ - c|
      ≤ |∫ x, W x ∂μ - c| + |∫ x, (g x - Z0 x) * Z1 x ∂μ| := by
        rw [show ∫ x, W x ∂μ - ∫ x, (g x - Z0 x) * Z1 x ∂μ - c =
          (∫ x, W x ∂μ - c) - ∫ x, (g x - Z0 x) * Z1 x ∂μ by ring]
        exact abs_sub _ _
    _ ≤ δ' + δ * B := add_le_add hc.2 this
    _ = δ * B + δ' := by ring

/-- The fourth moment by one replacement and the product rule (13:291-295, `l = 4`): if
`‖g - Z₀‖₂ ≤ δ`, `E[gZ₁Z₂Z₃] = E[W₁Z₂Z₃ + Z₁W₂Z₃ + Z₁Z₂W₃]` and `‖W_i - c_i‖₃ ≤ δ'`, then
`|E[Z₀Z₁Z₂Z₃] - Σ_i c_iE[Z_jZ_k]| ≤ δB³ + 3δ'B²`. -/
theorem moment_four {Z : Fin 4 → Ω → ℝ} {g : Ω → ℝ} {W : Fin 4 → Ω → ℝ} {c : Fin 4 → ℝ}
    {B δ δ' : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ')
    (hZ : ∀ i, LpLe μ 6 (Z i) B) (hg : LpLe μ 2 (fun x => g x - Z 0 x) δ)
    (hW : ∀ i, LpLe μ 3 (fun x => W i x - c i) δ')
    (hibp : ∫ x, g x * (Z 1 x * Z 2 x * Z 3 x) ∂μ =
      ∫ x, (W 1 x * (Z 2 x * Z 3 x) + W 2 x * (Z 1 x * Z 3 x) + W 3 x * (Z 1 x * Z 2 x)) ∂μ) :
    |∫ x, Z 0 x * (Z 1 x * Z 2 x * Z 3 x) ∂μ - (c 1 * ∫ x, Z 2 x * Z 3 x ∂μ +
      c 2 * ∫ x, Z 1 x * Z 3 x ∂μ + c 3 * ∫ x, Z 1 x * Z 2 x ∂μ)| ≤ δ * B ^ 3 + 3 * (δ' * B ^ 2) := by
  have hp : ∀ i j, LpLe μ 3 (fun x => Z i x * Z j x) (B * B) := fun i j => lpLe_mul66 (hZ i) (hZ j) hB
  have hY : LpLe μ 2 (fun x => Z 1 x * (Z 2 x * Z 3 x)) (B * (B * B)) :=
    lpLe_mul63 (hZ 1) (hp 2 3) hB
  have hY' : LpLe μ 2 (fun x => Z 1 x * Z 2 x * Z 3 x) (B * (B * B)) := by
    have e : (fun x => Z 1 x * Z 2 x * Z 3 x) = fun x => Z 1 x * (Z 2 x * Z 3 x) := by
      funext x; ring
    rw [e]; exact hY
  have h0' : LpLe μ 2 (Z 0) B := lpLe_exp_mono (by norm_num) (hZ 0)
  have i1 : Integrable (fun x => (g x - Z 0 x) * (Z 1 x * Z 2 x * Z 3 x)) μ :=
    lpLe_integrable (le_refl _) (lpLe_mul (r := 1) hg hY' hδ)
  have i2 : Integrable (fun x => Z 0 x * (Z 1 x * Z 2 x * Z 3 x)) μ :=
    lpLe_integrable (le_refl _) (lpLe_mul (r := 1) h0' hY' hB)
  have i3 : Integrable (fun x => g x * (Z 1 x * Z 2 x * Z 3 x)) μ := by
    have : (fun x => g x * (Z 1 x * Z 2 x * Z 3 x)) =
        fun x => (g x - Z 0 x) * (Z 1 x * Z 2 x * Z 3 x) + Z 0 x * (Z 1 x * Z 2 x * Z 3 x) := by
      funext x; ring
    rw [this]; exact i1.add i2
  have e : ∫ x, Z 0 x * (Z 1 x * Z 2 x * Z 3 x) ∂μ = ∫ x, g x * (Z 1 x * Z 2 x * Z 3 x) ∂μ -
      ∫ x, (g x - Z 0 x) * (Z 1 x * Z 2 x * Z 3 x) ∂μ := by
    rw [← integral_sub i3 i1]
    congr 1; funext x; ring
  obtain ⟨j1, k1⟩ := abs_integral_mul_sub_const_le (hW 1) (hp 2 3) hδ' (mul_nonneg hB hB)
  obtain ⟨j2, k2⟩ := abs_integral_mul_sub_const_le (hW 2) (hp 1 3) hδ' (mul_nonneg hB hB)
  obtain ⟨j3, k3⟩ := abs_integral_mul_sub_const_le (hW 3) (hp 1 2) hδ' (mul_nonneg hB hB)
  have hsum : ∫ x, (W 1 x * (Z 2 x * Z 3 x) + W 2 x * (Z 1 x * Z 3 x) + W 3 x * (Z 1 x * Z 2 x)) ∂μ =
      ∫ x, W 1 x * (Z 2 x * Z 3 x) ∂μ + ∫ x, W 2 x * (Z 1 x * Z 3 x) ∂μ +
        ∫ x, W 3 x * (Z 1 x * Z 2 x) ∂μ := by
    have j12 : Integrable (fun x => W 1 x * (Z 2 x * Z 3 x) + W 2 x * (Z 1 x * Z 3 x)) μ := j1.add j2
    rw [integral_add j12 j3, integral_add j1 j2]
  have hr := abs_integral_mul_le_two hg hY' hδ (mul_nonneg hB (mul_nonneg hB hB))
  rw [e, hibp, hsum]
  set a := ∫ x, (g x - Z 0 x) * (Z 1 x * Z 2 x * Z 3 x) ∂μ
  set u1 := ∫ x, W 1 x * (Z 2 x * Z 3 x) ∂μ
  set u2 := ∫ x, W 2 x * (Z 1 x * Z 3 x) ∂μ
  set u3 := ∫ x, W 3 x * (Z 1 x * Z 2 x) ∂μ
  have : u1 + u2 + u3 - a - (c 1 * ∫ x, Z 2 x * Z 3 x ∂μ + c 2 * ∫ x, Z 1 x * Z 3 x ∂μ +
      c 3 * ∫ x, Z 1 x * Z 2 x ∂μ) = (u1 - c 1 * ∫ x, Z 2 x * Z 3 x ∂μ) +
        (u2 - c 2 * ∫ x, Z 1 x * Z 3 x ∂μ) + (u3 - c 3 * ∫ x, Z 1 x * Z 2 x ∂μ) - a := by ring
  rw [this]
  calc _ ≤ |u1 - c 1 * ∫ x, Z 2 x * Z 3 x ∂μ| + |u2 - c 2 * ∫ x, Z 1 x * Z 3 x ∂μ| +
        |u3 - c 3 * ∫ x, Z 1 x * Z 2 x ∂μ| + |a| := by
        refine (abs_sub _ _).trans (add_le_add_left ?_ _)
        exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ δ' * (B * B) + δ' * (B * B) + δ' * (B * B) + δ * (B * (B * B)) := by gcongr
    _ = δ * B ^ 3 + 3 * (δ' * B ^ 2) := by ring

/-- Two products of two factors (13:297): `|E[XX'] - E[SS']| ≤ ‖X - S‖₃‖X'‖₃ + ‖S‖₃‖X' - S'‖₃`. -/
theorem abs_integral_mul_sub_mul_le {X X' S S' : Ω → ℝ} {ρ B : ℝ} (hρ : 0 ≤ ρ) (hB : 0 ≤ B)
    (h1 : LpLe μ 3 (fun x => X x - S x) ρ) (h2 : LpLe μ 3 (fun x => X' x - S' x) ρ)
    (hX' : LpLe μ 3 X' B) (hS : LpLe μ 3 S B) :
    |∫ x, X x * X' x ∂μ - ∫ x, S x * S' x ∂μ| ≤ 2 * (ρ * B) := by
  have i1 : Integrable (fun x => (X x - S x) * X' x) μ :=
    lpLe_integrable (le_refl _) (lpLe_mul (r := 1) (lpLe_exp_mono (p := 2) (by norm_num) h1)
      (lpLe_exp_mono (p := 2) (by norm_num) hX') hρ)
  have i2 : Integrable (fun x => S x * (X' x - S' x)) μ :=
    lpLe_integrable (le_refl _) (lpLe_mul (r := 1) (lpLe_exp_mono (p := 2) (by norm_num) hS)
      (lpLe_exp_mono (p := 2) (by norm_num) h2) hB)
  have i3 : Integrable (fun x => S x * S' x) μ := by
    have hS' : LpLe μ 3 S' (B + ρ) := by
      have e : S' = fun x => X' x - (X' x - S' x) := by funext x; ring
      rw [e]; exact lpLe_sub (by norm_num) hX' h2 hB hρ
    exact lpLe_integrable (le_refl _) (lpLe_mul (r := 1) (lpLe_exp_mono (p := 2) (by norm_num) hS)
      (lpLe_exp_mono (p := 2) (by norm_num) hS') hB)
  have e : (fun x => X x * X' x) = fun x => (X x - S x) * X' x + S x * (X' x - S' x) + S x * S' x := by
    funext x; ring
  have i12 : Integrable (fun x => (X x - S x) * X' x + S x * (X' x - S' x)) μ := i1.add i2
  rw [e, integral_add i12 i3, integral_add i1 i2, add_sub_cancel_right]
  calc _ ≤ |∫ x, (X x - S x) * X' x ∂μ| + |∫ x, S x * (X' x - S' x) ∂μ| := abs_add_le _ _
    _ ≤ ρ * B + B * ρ := add_le_add (abs_integral_mul_le_three h1 hX' hρ hB)
        (abs_integral_mul_le_three hS h2 hB hρ)
    _ = 2 * (ρ * B) := by ring

end Abstract

end YMFlow.M456.Proofs.MovingMoments
