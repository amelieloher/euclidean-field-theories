module

public import YMFlow.M456.Proofs.SeparatedTest.Moments

/-!
# l.separatedtest, helper: the transfer of the covariance (13:412-431)

Abstract form of the moment computation: under `μ` the family `f`, under `ν` the Gaussian family `g` with
covariance `G` (Wick's formula), moments of order two and four within `ε` on `S`. For components `a : A`,
`F̃ = (2n)⁻¹ Σ_a (Σ_{i∈s a} f_i)²` and `P = ½ Σ_a f_{i₀ a}²`. With `X = n²ε`:
`var_μ F̃ ≤ d(d+2)C_K²/4 + d²X/4` and `cov_μ(P, F̃) ≥ d B₀ᵧ²/(2n) - d²(1+2C_K)X - d²X²`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.SeparatedTest

variable {Ω₁ Ω₂ I A : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Fintype A]

/-- `F̃ = (2n)⁻¹ Σ_a (Σ_{i∈s a} f_i)²`. -/
def tF (f : I → Ω₁ → ℝ) (s : A → Finset I) (n : ℕ) (x : Ω₁) : ℝ :=
  (2 * n : ℝ)⁻¹ * ∑ a, lin f (s a) 1 x * lin f (s a) 1 x

/-- `P = ½ Σ_a f_{i₀ a}²`. -/
def tP (f : I → Ω₁ → ℝ) (i0 : A → I) (x : Ω₁) : ℝ :=
  (2 : ℝ)⁻¹ * ∑ a, lin f {i0 a} 1 x * lin f {i0 a} 1 x

omit [MeasurableSpace Ω₁] [Fintype A] in
theorem lin_single (f : I → Ω₁ → ℝ) (i : I) (x : Ω₁) : lin f {i} 1 x = f i x := by
  simp [lin]

private theorem sum_abs_one (s : Finset I) : ∑ i ∈ s, |(1 : I → ℝ) i| = s.card := by simp

omit [Fintype A] in
private theorem sum_close {μ : Measure Ω₁} {ι : Type} (s : Finset ι) (h : ι → Ω₁ → ℝ) (v e : ι → ℝ)
    (hi : ∀ a ∈ s, Integrable (h a) μ) (hb : ∀ a ∈ s, |∫ x, h a x ∂μ - v a| ≤ e a) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun x => c * ∑ a ∈ s, h a x) μ ∧
      |∫ x, c * ∑ a ∈ s, h a x ∂μ - c * ∑ a ∈ s, v a| ≤ c * ∑ a ∈ s, e a := by
  have hI : Integrable (fun x => ∑ a ∈ s, h a x) μ := integrable_finsetSum _ hi
  refine ⟨hI.const_mul c, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ hi, ← mul_sub, abs_mul, abs_of_nonneg hc,
    ← Finset.sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hb)) hc

omit [MeasurableSpace Ω₁] in
private theorem mul_sum_sq (c c' : ℝ) (X Y : A → ℝ) :
    (c * ∑ a, X a) * (c' * ∑ b, Y b) = (c * c') * ∑ p ∈ (Finset.univ : Finset (A × A)), X p.1 * Y p.2 := by
  rw [Fintype.sum_prod_type, mul_mul_mul_comm, Finset.sum_mul_sum]

/-- The hypotheses of the transfer. -/
structure Hyp (μ : Measure Ω₁) (ν : Measure Ω₂) (f : I → Ω₁ → ℝ) (g : I → Ω₂ → ℝ) (S : Set I) (ε : ℝ)
    (G : I → I → ℝ) (s : A → Finset I) (n : ℕ) (i0 : A → I) : Prop where
  c2 : Close2 μ ν f g S ε
  c4 : Close4 μ ν f g S ε
  g2 : ∀ i j, Integrable (fun x => g i x * g j x) ν ∧ ∫ x, g i x * g j x ∂ν = G i j
  g4 : ∀ i j k l, Integrable (fun x => g i x * g j x * g k x * g l x) ν ∧
      ∫ x, g i x * g j x * g k x * g l x ∂ν = G i j * G k l + G i k * G j l + G i l * G j k
  hs : ∀ a, ∀ i ∈ s a, i ∈ S
  hn : ∀ a, (s a).card = n
  h0 : ∀ a, i0 a ∈ S

variable {μ : Measure Ω₁} {ν : Measure Ω₂} {f : I → Ω₁ → ℝ} {g : I → Ω₂ → ℝ} {S : Set I} {ε : ℝ}
  {G : I → I → ℝ} {s : A → Finset I} {n : ℕ} {i0 : A → I}

omit [Fintype A] in
private theorem single_sub (h : Hyp μ ν f g S ε G s n i0) (a : A) : ∀ i ∈ ({i0 a} : Finset I), i ∈ S := by
  intro i hi
  rw [Finset.mem_singleton.1 hi]
  exact h.h0 a

/-- The first moment of `F̃`. -/
theorem tF_close (h : Hyp μ ν f g S ε G s n i0) :
    Integrable (tF f s n) μ ∧
      |∫ x, tF f s n x ∂μ - (2 * n : ℝ)⁻¹ * ∑ a, bil G (s a) 1 (s a) 1| ≤
        (2 * n : ℝ)⁻¹ * ∑ _a : A, (n : ℝ) * n * ε := by
  refine sum_close Finset.univ (fun a x => lin f (s a) 1 x * lin f (s a) 1 x) _ _
    (fun a _ => (lin2_close h.c2 (h.hs a) (h.hs a) 1 1).1) (fun a _ => ?_) (by positivity)
  have hb := (lin2_close h.c2 (h.hs a) (h.hs a) 1 1).2.2
  rw [lin2_gauss h.g2, sum_abs_one, h.hn] at hb
  exact hb

/-- The first moment of `P`. -/
theorem tP_close (h : Hyp μ ν f g S ε G s n i0) :
    Integrable (tP f i0) μ ∧
      |∫ x, tP f i0 x ∂μ - (2 : ℝ)⁻¹ * ∑ a, bil G {i0 a} 1 {i0 a} 1| ≤ (2 : ℝ)⁻¹ * ∑ _a : A, ε := by
  refine sum_close Finset.univ (fun a x => lin f {i0 a} 1 x * lin f {i0 a} 1 x) _ _
    (fun a _ => (lin2_close h.c2 (single_sub h a) (single_sub h a) 1 1).1) (fun a _ => ?_) (by positivity)
  have hb := (lin2_close h.c2 (single_sub h a) (single_sub h a) 1 1).2.2
  rw [lin2_gauss h.g2, sum_abs_one, Finset.card_singleton] at hb
  simpa using hb

/-- The second moment of `F̃`. -/
theorem tFF_close (h : Hyp μ ν f g S ε G s n i0) :
    Integrable (fun x => tF f s n x * tF f s n x) μ ∧
      |∫ x, tF f s n x * tF f s n x ∂μ - ((2 * n : ℝ)⁻¹ * (2 * n : ℝ)⁻¹) *
          ∑ p ∈ (Finset.univ : Finset (A × A)),
            (bil G (s p.1) 1 (s p.1) 1 * bil G (s p.2) 1 (s p.2) 1 +
              bil G (s p.1) 1 (s p.2) 1 * bil G (s p.1) 1 (s p.2) 1 +
              bil G (s p.1) 1 (s p.2) 1 * bil G (s p.1) 1 (s p.2) 1)| ≤
        ((2 * n : ℝ)⁻¹ * (2 * n : ℝ)⁻¹) * ∑ _p ∈ (Finset.univ : Finset (A × A)), (n : ℝ) * n * n * n * ε := by
  have e : (fun x => tF f s n x * tF f s n x) = fun x => ((2 * n : ℝ)⁻¹ * (2 * n : ℝ)⁻¹) *
      ∑ p ∈ (Finset.univ : Finset (A × A)), lin f (s p.1) 1 x * lin f (s p.1) 1 x *
        lin f (s p.2) 1 x * lin f (s p.2) 1 x := by
    funext x
    rw [tF, mul_sum_sq]
    simp only [mul_assoc]
  rw [e]
  have hi : ∀ p ∈ (Finset.univ : Finset (A × A)), Integrable (fun x => lin f (s p.1) 1 x *
      lin f (s p.1) 1 x * lin f (s p.2) 1 x * lin f (s p.2) 1 x) μ :=
    fun p _ => (lin4_close h.c4 (h.hs p.1) (h.hs p.1) (h.hs p.2) (h.hs p.2) 1 1 1 1).1
  have hb : ∀ p ∈ (Finset.univ : Finset (A × A)), |∫ x, lin f (s p.1) 1 x * lin f (s p.1) 1 x *
      lin f (s p.2) 1 x * lin f (s p.2) 1 x ∂μ -
      (bil G (s p.1) 1 (s p.1) 1 * bil G (s p.2) 1 (s p.2) 1 +
        bil G (s p.1) 1 (s p.2) 1 * bil G (s p.1) 1 (s p.2) 1 +
        bil G (s p.1) 1 (s p.2) 1 * bil G (s p.1) 1 (s p.2) 1)| ≤ (n : ℝ) * n * n * n * ε := by
    intro p _
    have hb := (lin4_close h.c4 (h.hs p.1) (h.hs p.1) (h.hs p.2) (h.hs p.2) 1 1 1 1).2.2
    rw [lin4_gauss h.g4, sum_abs_one, sum_abs_one, h.hn, h.hn] at hb
    exact hb
  exact sum_close _ _ _ _ hi hb (by positivity)

/-- The mixed moment `E[P F̃]`. -/
theorem tPF_close (h : Hyp μ ν f g S ε G s n i0) :
    Integrable (fun x => tP f i0 x * tF f s n x) μ ∧
      |∫ x, tP f i0 x * tF f s n x ∂μ - ((2 : ℝ)⁻¹ * (2 * n : ℝ)⁻¹) *
          ∑ p ∈ (Finset.univ : Finset (A × A)),
            (bil G {i0 p.1} 1 {i0 p.1} 1 * bil G (s p.2) 1 (s p.2) 1 +
              bil G {i0 p.1} 1 (s p.2) 1 * bil G {i0 p.1} 1 (s p.2) 1 +
              bil G {i0 p.1} 1 (s p.2) 1 * bil G {i0 p.1} 1 (s p.2) 1)| ≤
        ((2 : ℝ)⁻¹ * (2 * n : ℝ)⁻¹) * ∑ _p ∈ (Finset.univ : Finset (A × A)), (1 : ℝ) * 1 * n * n * ε := by
  have e : (fun x => tP f i0 x * tF f s n x) = fun x => ((2 : ℝ)⁻¹ * (2 * n : ℝ)⁻¹) *
      ∑ p ∈ (Finset.univ : Finset (A × A)), lin f {i0 p.1} 1 x * lin f {i0 p.1} 1 x *
        lin f (s p.2) 1 x * lin f (s p.2) 1 x := by
    funext x
    rw [tP, tF, mul_sum_sq]
    simp only [mul_assoc]
  rw [e]
  have hi : ∀ p ∈ (Finset.univ : Finset (A × A)), Integrable (fun x => lin f {i0 p.1} 1 x *
      lin f {i0 p.1} 1 x * lin f (s p.2) 1 x * lin f (s p.2) 1 x) μ :=
    fun p _ => (lin4_close h.c4 (single_sub h p.1) (single_sub h p.1) (h.hs p.2) (h.hs p.2) 1 1 1 1).1
  have hb : ∀ p ∈ (Finset.univ : Finset (A × A)), |∫ x, lin f {i0 p.1} 1 x * lin f {i0 p.1} 1 x *
      lin f (s p.2) 1 x * lin f (s p.2) 1 x ∂μ -
      (bil G {i0 p.1} 1 {i0 p.1} 1 * bil G (s p.2) 1 (s p.2) 1 +
        bil G {i0 p.1} 1 (s p.2) 1 * bil G {i0 p.1} 1 (s p.2) 1 +
        bil G {i0 p.1} 1 (s p.2) 1 * bil G {i0 p.1} 1 (s p.2) 1)| ≤ (1 : ℝ) * 1 * n * n * ε := by
    intro p _
    have hb := (lin4_close h.c4 (single_sub h p.1) (single_sub h p.1) (h.hs p.2) (h.hs p.2) 1 1 1 1).2.2
    rw [lin4_gauss h.g4] at hb
    simpa only [sum_abs_one, h.hn, Finset.card_singleton, Nat.cast_one] using hb
  exact sum_close _ _ _ _ hi hb (by positivity)

/-- `∫(X - EX)(Y - EY) = E[XY] - EX·EY`. -/
theorem cov_eq [IsProbabilityMeasure μ] {X Y : Ω₁ → ℝ} (hX : Integrable X μ) (hY : Integrable Y μ)
    (hXY : Integrable (fun x => X x * Y x) μ) :
    ∫ x, (X x - ∫ y, X y ∂μ) * (Y x - ∫ y, Y y ∂μ) ∂μ =
      ∫ x, X x * Y x ∂μ - (∫ x, X x ∂μ) * ∫ x, Y x ∂μ := by
  have e : (fun x => (X x - ∫ y, X y ∂μ) * (Y x - ∫ y, Y y ∂μ)) = fun x =>
      X x * Y x - (∫ y, Y y ∂μ) * X x - ((∫ y, X y ∂μ) * Y x - (∫ y, X y ∂μ) * ∫ y, Y y ∂μ) := by
    funext x
    ring
  rw [e, integral_sub, integral_sub, integral_sub, integral_const_mul, integral_const_mul, integral_const,
    probReal_univ, one_smul]
  · ring
  all_goals first
    | exact hXY | exact hX.const_mul _ | exact hY.const_mul _ | exact integrable_const _
    | exact (hY.const_mul _).sub (integrable_const _) | exact hXY.sub (hX.const_mul _)

omit [MeasurableSpace Ω₁] in
private theorem sum_wick [DecidableEq A] (U V : A → ℝ) (q : A → A → ℝ) (u v w : ℝ) (hU : ∀ a, U a = u)
    (hV : ∀ a, V a = v) (hq : ∀ a b, q a b = if a = b then w else 0) :
    ∑ p ∈ (Finset.univ : Finset (A × A)), (U p.1 * V p.2 + q p.1 p.2 * q p.1 p.2 + q p.1 p.2 * q p.1 p.2) =
      (Fintype.card A : ℝ) * Fintype.card A * u * v + 2 * Fintype.card A * w * w := by
  simp only [hU, hV, hq]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

omit [MeasurableSpace Ω₁] in
private theorem sum_const_prod (c : ℝ) :
    ∑ _p ∈ (Finset.univ : Finset (A × A)), c = (Fintype.card A : ℝ) * Fintype.card A * c := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
  push_cast
  ring

omit [MeasurableSpace Ω₁] in
private theorem tF_nonneg (x : Ω₁) : 0 ≤ tF f s n x :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

omit [MeasurableSpace Ω₁] in
private theorem tP_nonneg (x : Ω₁) : 0 ≤ tP f i0 x :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

private theorem arith {d m CK BYY B0Y B00 ε EF EP EFF EPF : ℝ} (hd : 0 ≤ d) (hm : 1 ≤ m) (hCK : 0 ≤ CK)
    (hε : 0 ≤ ε) (hBYY0 : 0 ≤ BYY) (hBYY : BYY ≤ CK * m) (hB00 : B00 ≤ CK)
    (hF : |EF - (2 * m)⁻¹ * (d * BYY)| ≤ (2 * m)⁻¹ * (d * (m * m * ε)))
    (hP : |EP - 2⁻¹ * (d * B00)| ≤ 2⁻¹ * (d * ε))
    (hFF : |EFF - (2 * m)⁻¹ * (2 * m)⁻¹ * (d * d * BYY * BYY + 2 * d * BYY * BYY)| ≤
      (2 * m)⁻¹ * (2 * m)⁻¹ * (d * d * (m * m * m * m * ε)))
    (hPF : |EPF - 2⁻¹ * (2 * m)⁻¹ * (d * d * B00 * BYY + 2 * d * B0Y * B0Y)| ≤
      2⁻¹ * (2 * m)⁻¹ * (d * d * (1 * 1 * m * m * ε)))
    (hF0 : 0 ≤ EF) (hP0 : 0 ≤ EP) :
    EFF - EF * EF ≤ d * (d + 2) * CK ^ 2 / 4 + d ^ 2 * (m ^ 2 * ε) / 4 ∧
    d * B0Y ^ 2 / (2 * m) - d ^ 2 * (1 + 2 * CK) * (m ^ 2 * ε) - d ^ 2 * (m ^ 2 * ε) ^ 2 ≤
      EPF - EP * EF := by
  have hm0 : 0 < m := by linarith
  obtain ⟨-, F1⟩ := abs_le.1 hF
  obtain ⟨-, P1⟩ := abs_le.1 hP
  obtain ⟨-, FF1⟩ := abs_le.1 hFF
  obtain ⟨PF1, -⟩ := abs_le.1 hPF
  have eF : (2 * m)⁻¹ * (d * BYY) + (2 * m)⁻¹ * (d * (m * m * ε)) = d * BYY / (2 * m) + d * m * ε / 2 := by
    field_simp
  have eFF1 : (2 * m)⁻¹ * (2 * m)⁻¹ * (d * d * BYY * BYY + 2 * d * BYY * BYY) =
      (d * d + 2 * d) * (BYY * BYY) / (4 * m ^ 2) := by field_simp; ring
  have eFF2 : (2 * m)⁻¹ * (2 * m)⁻¹ * (d * d * (m * m * m * m * ε)) = d ^ 2 * (m ^ 2 * ε) / 4 := by
    field_simp; ring
  have hB2 : BYY * BYY ≤ (CK * m) * (CK * m) := mul_self_le_mul_self hBYY0 hBYY
  have k2 : (d * d + 2 * d) * (BYY * BYY) / (4 * m ^ 2) ≤ (d * d + 2 * d) * ((CK * m) * (CK * m)) / (4 * m ^ 2) := by
    gcongr
  have k3 : (d * d + 2 * d) * ((CK * m) * (CK * m)) / (4 * m ^ 2) = d * (d + 2) * CK ^ 2 / 4 := by
    field_simp
  refine ⟨by linarith [mul_self_nonneg EF], ?_⟩
  have ePF1 : 2⁻¹ * (2 * m)⁻¹ * (d * d * B00 * BYY + 2 * d * B0Y * B0Y) =
      d * d * B00 * BYY / (4 * m) + d * B0Y ^ 2 / (2 * m) := by field_simp; ring
  have ePF2 : 2⁻¹ * (2 * m)⁻¹ * (d * d * (1 * 1 * m * m * ε)) = d * d * m * ε / 4 := by field_simp; ring
  have hUF : 0 ≤ d * BYY / (2 * m) + d * m * ε / 2 := by positivity
  have hprod : EP * EF ≤ (2⁻¹ * (d * B00) + 2⁻¹ * (d * ε)) * (d * BYY / (2 * m) + d * m * ε / 2) :=
    mul_le_mul (by linarith) (by linarith) hF0 (by linarith)
  have eprod : (2⁻¹ * (d * B00) + 2⁻¹ * (d * ε)) * (d * BYY / (2 * m) + d * m * ε / 2) =
      d * d * B00 * BYY / (4 * m) + d * d * (B00 * (m * ε)) / 4 + d * d * (ε * (BYY / m)) / 4 +
        d * d * (m * ε * ε) / 4 := by field_simp; ring
  have hm2 : 1 ≤ m ^ 2 := one_le_pow₀ hm
  have hmε : m * ε ≤ m ^ 2 * ε := mul_le_mul_of_nonneg_right (by nlinarith) hε
  have hεX : ε ≤ m ^ 2 * ε := le_mul_of_one_le_left hε hm2
  have hX : 0 ≤ m ^ 2 * ε := by positivity
  have b1 : B00 * (m * ε) ≤ CK * (m ^ 2 * ε) :=
    (mul_le_mul_of_nonneg_right hB00 (by positivity)).trans (mul_le_mul_of_nonneg_left hmε hCK)
  have b2 : ε * (BYY / m) ≤ CK * (m ^ 2 * ε) := by
    have : BYY / m ≤ CK := by rw [div_le_iff₀ hm0]; exact hBYY
    calc ε * (BYY / m) ≤ ε * CK := mul_le_mul_of_nonneg_left this hε
      _ ≤ CK * (m ^ 2 * ε) := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hεX hCK
  have b3 : m * ε * ε ≤ (m ^ 2 * ε) ^ 2 := by
    calc m * ε * ε ≤ m ^ 2 * ε * (m ^ 2 * ε) := mul_le_mul hmε hεX hε hX
      _ = (m ^ 2 * ε) ^ 2 := by ring
  have hdd : 0 ≤ d * d := mul_nonneg hd hd
  have c1 := mul_le_mul_of_nonneg_left b1 hdd
  have c2 := mul_le_mul_of_nonneg_left b2 hdd
  have c3 := mul_le_mul_of_nonneg_left b3 hdd
  have c4 := mul_le_mul_of_nonneg_left hmε hdd
  have c5 : 0 ≤ d * d * (m ^ 2 * ε) := mul_nonneg hdd hX
  have c6 : 0 ≤ d * d * (CK * (m ^ 2 * ε)) := mul_nonneg hdd (mul_nonneg hCK hX)
  have c7 : 0 ≤ d * d * (m ^ 2 * ε) ^ 2 := mul_nonneg hdd (sq_nonneg _)
  linarith

/-- **The transfer** (13:420-431): the variance of `F̃` and the covariance of `P` and `F̃` under `μ`. -/
theorem cov_main [DecidableEq A] [IsProbabilityMeasure μ] (h : Hyp μ ν f g S ε G s n i0) {BYY B0Y B00 CK : ℝ}
    (hYY : ∀ a b, bil G (s a) 1 (s b) 1 = if a = b then BYY else 0)
    (h0Y : ∀ a b, bil G {i0 a} 1 (s b) 1 = if a = b then B0Y else 0)
    (h00 : ∀ a, bil G {i0 a} 1 {i0 a} 1 = B00)
    (hBYY0 : 0 ≤ BYY) (hBYY : BYY ≤ CK * n) (hB00 : B00 ≤ CK) (hCK : 0 ≤ CK) (hε : 0 ≤ ε) (hn : 1 ≤ n) :
    Integrable (tF f s n) μ ∧ Integrable (tP f i0) μ ∧ Integrable (fun x => tP f i0 x * tF f s n x) μ ∧
    ∫ x, (tF f s n x - ∫ y, tF f s n y ∂μ) ^ 2 ∂μ ≤
      (Fintype.card A : ℝ) * (Fintype.card A + 2) * CK ^ 2 / 4 +
        (Fintype.card A : ℝ) ^ 2 * ((n : ℝ) ^ 2 * ε) / 4 ∧
    (Fintype.card A : ℝ) * B0Y ^ 2 / (2 * n) -
        (Fintype.card A : ℝ) ^ 2 * (1 + 2 * CK) * ((n : ℝ) ^ 2 * ε) -
        (Fintype.card A : ℝ) ^ 2 * ((n : ℝ) ^ 2 * ε) ^ 2 ≤
      ∫ x, (tP f i0 x - ∫ y, tP f i0 y ∂μ) * (tF f s n x - ∫ y, tF f s n y ∂μ) ∂μ := by
  obtain ⟨iF, hF⟩ := tF_close h
  obtain ⟨iP, hP⟩ := tP_close h
  obtain ⟨iFF, hFF⟩ := tFF_close h
  obtain ⟨iPF, hPF⟩ := tPF_close h
  have eF : ∑ a, bil G (s a) 1 (s a) 1 = (Fintype.card A : ℝ) * BYY := by simp [hYY]
  have eP : ∑ a, bil G {i0 a} 1 {i0 a} 1 = (Fintype.card A : ℝ) * B00 := by simp [h00]
  have eC : ∀ c : ℝ, ∑ _a : A, c = (Fintype.card A : ℝ) * c := fun c => by simp
  have wF : ∑ p ∈ (Finset.univ : Finset (A × A)),
      (bil G (s p.1) 1 (s p.1) 1 * bil G (s p.2) 1 (s p.2) 1 +
        bil G (s p.1) 1 (s p.2) 1 * bil G (s p.1) 1 (s p.2) 1 +
        bil G (s p.1) 1 (s p.2) 1 * bil G (s p.1) 1 (s p.2) 1) =
      (Fintype.card A : ℝ) * Fintype.card A * BYY * BYY + 2 * Fintype.card A * BYY * BYY :=
    sum_wick (fun a => bil G (s a) 1 (s a) 1) (fun a => bil G (s a) 1 (s a) 1)
      (fun a b => bil G (s a) 1 (s b) 1) BYY BYY BYY (fun a => by simp [hYY]) (fun a => by simp [hYY]) hYY
  have wPF : ∑ p ∈ (Finset.univ : Finset (A × A)),
      (bil G {i0 p.1} 1 {i0 p.1} 1 * bil G (s p.2) 1 (s p.2) 1 +
        bil G {i0 p.1} 1 (s p.2) 1 * bil G {i0 p.1} 1 (s p.2) 1 +
        bil G {i0 p.1} 1 (s p.2) 1 * bil G {i0 p.1} 1 (s p.2) 1) =
      (Fintype.card A : ℝ) * Fintype.card A * B00 * BYY + 2 * Fintype.card A * B0Y * B0Y :=
    sum_wick (fun a => bil G {i0 a} 1 {i0 a} 1) (fun a => bil G (s a) 1 (s a) 1)
      (fun a b => bil G {i0 a} 1 (s b) 1) B00 BYY B0Y h00 (fun a => by simp [hYY]) h0Y
  rw [eF, eC] at hF
  rw [eP, eC] at hP
  rw [wF, sum_const_prod] at hFF
  rw [wPF, sum_const_prod] at hPF
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hv := cov_eq iF iF iFF
  have hc := cov_eq iP iF iPF
  simp only [sq]
  rw [hv, hc]
  obtain ⟨r1, r2⟩ := arith (Nat.cast_nonneg _) hn1 hCK hε hBYY0 hBYY hB00 hF hP
    (by simpa only [mul_assoc] using hFF) (by simpa only [mul_assoc] using hPF)
    (integral_nonneg tF_nonneg) (integral_nonneg tP_nonneg)
  exact ⟨iF, iP, iPF, by simpa only [sq] using r1, by simpa only [sq] using r2⟩

end YMFlow.M456.Proofs.SeparatedTest
