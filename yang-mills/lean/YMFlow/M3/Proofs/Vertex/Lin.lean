module

public import YMFlow.M3.Proofs.Vertex.Hat
public import YMFlow.M3.Proofs.Vertex.Mom

/-!
# l.vertex, helper: the summed gauge identity at `t = 0`

`F(x) = Φ'''((0,i₀),(x₁,i₁),(x₂,i₂))[Y]` at `t = 0`. `ΣF = 0` and `Σ|F|(1+|m₁-m₀|+|m₂-m₀|)² < ∞` (`main_bound`). The gauge identity at
the point `0`, multiplied by `q² = (k₁·m₁+k₂·m₂)²` and summed over `x₁, x₂`, is
`Σ_i (k₁+k₂)_i Σ_x F_i q = 𝔠[(|k₂|²-|k₁|²)δ_{i₁i₂} + (k₁)_{i₁}(k₁)_{i₂} - (k₂)_{i₁}(k₂)_{i₂}]` (`lin_ward`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Vertex

open YMFlow

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `F(x)`. -/
def F0 (W : LocalTerms N c Cj) (X : Lie N) (i₀ i₁ i₂ : Dir) (Y : Fin 3 → Lie N) (x : Pt ℤ × Pt ℤ) : ℝ :=
  Phi3 W X 0 (tri (0, i₀) i₁ i₂ x) Y

/-- `1 + |m₁-m₀| + |m₂-m₀|`. -/
def wx (i₀ i₁ i₂ : Dir) (x : Pt ℤ × Pt ℤ) : ℝ :=
  1 + enorm4 (midpt (x.1, i₁) - midpt (0, i₀)) + enorm4 (midpt (x.2, i₂) - midpt (0, i₀))

theorem one_le_wx (i₀ i₁ i₂ : Dir) (x : Pt ℤ × Pt ℤ) : 1 ≤ wx i₀ i₁ i₂ x := by
  unfold wx
  linarith [Lib.Misc.enorm4_nonneg (midpt (x.1, i₁) - midpt (0, i₀)), Lib.Misc.enorm4_nonneg (midpt (x.2, i₂) - midpt (0, i₀))]

theorem F0_weight (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ = 1) (i₀ i₁ i₂ : Dir) (Y : Fin 3 → Lie N) :
    Summable fun x => |F0 W X i₀ i₁ i₂ Y x| * wx i₀ i₁ i₂ x ^ 2 := by
  obtain ⟨a, C, ha, -, h⟩ := main_bound W
  obtain ⟨B, hB, hs, -, hj⟩ := h (0, i₀)
  let J : Pt ℤ × Pt ℤ → Link ℤ × Link ℤ := fun x => ((x.1, i₁), (x.2, i₂))
  have hJ : Function.Injective J := fun x y h => by
    simp only [J, Prod.mk.injEq, and_true] at h
    exact Prod.ext h.1 h.2
  have hs' := (hs.comp_injective hJ).mul_left (2 * Real.exp a / a ^ 2 * (‖Y 0‖ * ‖Y 1‖ * ‖Y 2‖))
  refine Summable.of_nonneg_of_le (fun x => mul_nonneg (abs_nonneg _) (sq_nonneg _)) (fun x => ?_) hs'
  have h1 : |F0 W X i₀ i₁ i₂ Y x| ≤ B (J x) * (‖Y 0‖ * ‖Y 1‖ * ‖Y 2‖) := by
    refine le_trans ?_ (hj X hX Y 0 (J x))
    refine le_trans (le_of_eq ?_) (Lib.Taylor.abs_le_t3n _ 0)
    simp only [Lib.Taylor.tay, Fin.val_zero, Lib.Taylor.taylorCoeff_zero_eq, add_zero]
    rfl
  set u := enorm4 (midpt (x.1, i₁) - midpt (0, i₀)) + enorm4 (midpt (x.2, i₂) - midpt (0, i₀)) with hu
  have hu0 : 0 ≤ u := add_nonneg (Lib.Misc.enorm4_nonneg _) (Lib.Misc.enorm4_nonneg _)
  have hw : wx i₀ i₁ i₂ x = 1 + u := by rw [wx, hu, add_assoc]
  have h2 : wgt a (0, i₀) (J x) = Real.exp (a * u) := by rw [wgt, hu, mul_add]
  have h4 := Real.pow_div_factorial_le_exp (a * (1 + u)) (by positivity) 2
  have h5 : Real.exp (a * (1 + u)) = Real.exp a * Real.exp (a * u) := by rw [← Real.exp_add]; ring_nf
  have h6 : (1 + u) ^ 2 ≤ 2 * Real.exp a / a ^ 2 * Real.exp (a * u) := by
    rw [h5, Nat.factorial_two, Nat.cast_two, mul_pow, div_le_iff₀ two_pos] at h4
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  rw [hw, Function.comp_apply, h2]
  calc |F0 W X i₀ i₁ i₂ Y x| * (1 + u) ^ 2
      ≤ (B (J x) * (‖Y 0‖ * ‖Y 1‖ * ‖Y 2‖)) * (2 * Real.exp a / a ^ 2 * Real.exp (a * u)) :=
        mul_le_mul h1 h6 (sq_nonneg _) ((abs_nonneg _).trans h1)
    _ = _ := by ring

/-- Sums with factors of at most quadratic growth converge. -/
theorem F0_mul (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ = 1) (i₀ i₁ i₂ : Dir) (Y : Fin 3 → Lie N)
    (g : Pt ℤ × Pt ℤ → ℝ) (A : ℝ) (hg : ∀ x, |g x| ≤ A * wx i₀ i₁ i₂ x ^ 2) :
    Summable fun x => F0 W X i₀ i₁ i₂ Y x * g x := by
  refine Summable.of_norm_bounded ((F0_weight W hX i₀ i₁ i₂ Y).mul_left A) fun x => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (hg x) (abs_nonneg _)).trans (le_of_eq ?_)
  ring

theorem F0_summable (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ = 1) (i₀ i₁ i₂ : Dir) (Y : Fin 3 → Lie N) :
    Summable fun x => F0 W X i₀ i₁ i₂ Y x := by
  refine (F0_mul W hX i₀ i₁ i₂ Y (fun _ => 1) 1 fun x => ?_).congr fun x => mul_one _
  rw [abs_one, one_mul]
  exact one_le_pow₀ (one_le_wx i₀ i₁ i₂ x)

/-- **`ΣF = 0`.** -/
theorem F0_sum (W : LocalAction N c Cj) (X : Lie N) (i₀ i₁ i₂ : Dir) (Y : Fin 3 → Lie N) :
    ∑' x, F0 W.toLocalTerms X i₀ i₁ i₂ Y x = 0 := by
  have h := hat_zero W X 0 (0, i₀) i₁ i₂ Y
  rw [Phi3hat_eq] at h
  have e : ∀ x, hatT W.toLocalTerms X 0 0 Y (tri (0, i₀) i₁ i₂ x) = ((F0 W.toLocalTerms X i₀ i₁ i₂ Y x : ℝ) : ℂ) := by
    intro x
    have h0 : theta 0 (tri (0, i₀) i₁ i₂ x) = 0 := by simp [theta]
    rw [hatT, h0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, F0]
  rw [tsum_congr e, ← Complex.ofReal_tsum] at h
  exact_mod_cast h

/-! ## Growth of the phases -/

theorem abs_midpt0_le (i₀ a : Dir) : |midpt ((0 : Pt ℤ), i₀) a| ≤ 1 := by
  simp only [midpt, ptR, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, Pi.zero_apply, Int.cast_zero]
  split_ifs <;> norm_num [abs_le]

theorem abs_qf_le (i₀ i₁ i₂ : Dir) (k₁ k₂ : Dir → ℝ) (x : Pt ℤ × Pt ℤ) :
    |qf k₁ k₂ i₁ i₂ x| ≤ (∑ a, (|k₁ a| + |k₂ a|)) * wx i₀ i₁ i₂ x := by
  unfold qf
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  have n1 := Lib.Misc.enorm4_nonneg (midpt (x.1, i₁) - midpt (0, i₀))
  have n2 := Lib.Misc.enorm4_nonneg (midpt (x.2, i₂) - midpt (0, i₀))
  have h0 := abs_midpt0_le i₀ a
  have h1 : |midpt (x.1, i₁) a| ≤ wx i₀ i₁ i₂ x := by
    have := Lib.Misc.abs_le_enorm4 (midpt (x.1, i₁) - midpt (0, i₀)) a
    rw [Pi.sub_apply] at this
    have := abs_sub_abs_le_abs_sub (midpt (x.1, i₁) a) (midpt (0, i₀) a)
    unfold wx; linarith
  have h2 : |midpt (x.2, i₂) a| ≤ wx i₀ i₁ i₂ x := by
    have := Lib.Misc.abs_le_enorm4 (midpt (x.2, i₂) - midpt (0, i₀)) a
    rw [Pi.sub_apply] at this
    have := abs_sub_abs_le_abs_sub (midpt (x.2, i₂) a) (midpt (0, i₀) a)
    unfold wx; linarith
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))

theorem le_sq_of_le {A w u : ℝ} (hA : 0 ≤ A) (hw : 1 ≤ w) (h : u ≤ A * w) : u ≤ A * w ^ 2 :=
  h.trans (mul_le_mul_of_nonneg_left (by nlinarith) hA)

theorem F0_affine (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ = 1) (i₀ i₁ i₂ : Dir) (Y : Fin 3 → Lie N)
    (k₁ k₂ : Dir → ℝ) : Summable fun x => F0 W X i₀ i₁ i₂ Y x * qf k₁ k₂ i₁ i₂ x :=
  F0_mul W hX i₀ i₁ i₂ Y _ _ fun x => le_sq_of_le (Finset.sum_nonneg fun a _ => by positivity)
    (one_le_wx i₀ i₁ i₂ x) (abs_qf_le i₀ i₁ i₂ k₁ k₂ x)

theorem F0_square (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ = 1) (i₀ i₁ i₂ : Dir) (Y : Fin 3 → Lie N)
    (k₁ k₂ : Dir → ℝ) : Summable fun x => F0 W X i₀ i₁ i₂ Y x * qf k₁ k₂ i₁ i₂ x ^ 2 := by
  refine F0_mul W hX i₀ i₁ i₂ Y _ ((∑ a, (|k₁ a| + |k₂ a|)) ^ 2) fun x => ?_
  rw [abs_pow, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_qf_le i₀ i₁ i₂ k₁ k₂ x) 2

/-! ## The identity -/

theorem qf_add_unit (k₁ k₂ : Dir → ℝ) (i₁ i₂ i : Dir) (x : Pt ℤ × Pt ℤ) :
    qf k₁ k₂ i₁ i₂ (x.1 + unit i, x.2 + unit i) = qf k₁ k₂ i₁ i₂ x + (k₁ i + k₂ i) := by
  have h : ∀ a, k₁ a * midpt (x.1 + unit i, i₁) a + k₂ a * midpt (x.2 + unit i, i₂) a =
      (k₁ a * midpt (x.1, i₁) a + k₂ a * midpt (x.2, i₂) a) + if a = i then k₁ a + k₂ a else 0 := fun a => by
    rw [midpt_add, midpt_add]
    have hu : ((unit i : Pt ℤ) a : ℝ) = if a = i then 1 else 0 := by
      simp only [unit, Pi.single_apply]; split_ifs <;> simp
    rw [hu]; split_ifs <;> ring
  unfold qf
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Summation by parts: `q∘E = q + s` and `Σf = 0` give `Σ(f∘E - f)q² = -2sΣfq`. -/
theorem sum_shift {ι : Type} (E : ι ≃ ι) (f q : ι → ℝ) (s : ℝ) (hq : ∀ x, q (E x) = q x + s)
    (h0 : Summable f) (hz : ∑' x, f x = 0) (h1 : Summable fun x => f x * q x) (h2 : Summable fun x => f x * q x ^ 2) :
    HasSum (fun x => (f (E x) - f x) * q x ^ 2) (-2 * s * ∑' x, f x * q x) := by
  have h0' := h0.hasSum
  rw [hz] at h0'
  have h3 := (h2.hasSum.add (h1.hasSum.mul_left (-2 * s))).add (h0'.mul_left (s ^ 2))
  have h4 : HasSum (fun x => f x * (q x - s) ^ 2)
      (∑' x, f x * q x ^ 2 + -2 * s * ∑' x, f x * q x + s ^ 2 * 0) := h3.congr_fun fun x => by ring
  have h5 := (E.hasSum_iff.2 h4).sub h2.hasSum
  have e : ∑' x, f x * q x ^ 2 + -2 * s * ∑' x, f x * q x + s ^ 2 * 0 - ∑' x, f x * q x ^ 2 =
      -2 * s * ∑' x, f x * q x := by ring
  rw [e] at h5
  refine h5.congr_fun fun x => ?_
  rw [Function.comp_apply, hq]
  ring

theorem F0_shift (W : LocalTerms N c Cj) (X : Lie N) (i i₁ i₂ : Dir) (Y : Fin 3 → Lie N) (x : Pt ℤ × Pt ℤ) :
    F0 W X i i₁ i₂ Y (x.1 + unit i, x.2 + unit i) =
      Phi3 W X 0 ![((0 : Pt ℤ) - unit i, i), (x.1, i₁), (x.2, i₂)] Y := by
  have h := tri_shL (unit i) ((0 : Pt ℤ) - unit i, i) i₁ i₂ x
  have hz : Lib.Misc.tl (unit i) ((0 : Pt ℤ) - unit i, i) = (0, i) := Prod.ext (sub_add_cancel _ _) rfl
  rw [hz] at h
  unfold F0
  rw [h, Lib.Ward.Phi3_shL]
  rfl

/-- The sum over `x` of one direction of the left side. -/
theorem left_dir (W : LocalAction N c Cj) {X : Lie N} (hX : ‖X‖ = 1) (i i₁ i₂ : Dir) (Y : Fin 3 → Lie N)
    (k₁ k₂ : Dir → ℝ) :
    HasSum (fun x : Pt ℤ × Pt ℤ => (Phi3 W.toLocalTerms X 0 ![((0 : Pt ℤ) - unit i, i), (x.1, i₁), (x.2, i₂)] Y -
        Phi3 W.toLocalTerms X 0 ![((0 : Pt ℤ), i), (x.1, i₁), (x.2, i₂)] Y) * qf k₁ k₂ i₁ i₂ x ^ 2)
      (-2 * (k₁ i + k₂ i) * ∑' x, F0 W.toLocalTerms X i i₁ i₂ Y x * qf k₁ k₂ i₁ i₂ x) := by
  have h := sum_shift (Equiv.prodCongr (Equiv.addRight (unit i)) (Equiv.addRight (unit i)))
    (F0 W.toLocalTerms X i i₁ i₂ Y) (qf k₁ k₂ i₁ i₂) (k₁ i + k₂ i) (fun x => qf_add_unit k₁ k₂ i₁ i₂ i x)
    (F0_summable W.toLocalTerms hX i i₁ i₂ Y) (F0_sum W X i i₁ i₂ Y)
    (F0_affine W.toLocalTerms hX i i₁ i₂ Y k₁ k₂) (F0_square W.toLocalTerms hX i i₁ i₂ Y k₁ k₂)
  refine h.congr_fun fun x => ?_
  rw [← F0_shift]
  rfl

/-- **The gauge identity for the linear part.** -/
theorem lin_ward (hD : _root_.YMFlow.DerivNorm.Stmt N) (W : LocalAction N c Cj) {X : Lie N} (hX : ‖X‖ = 1)
    {Kq : Kern} (hK : ∀ e e' Y Y', W.hessian e e' Y Y' = Kq e e' * inner ℝ Y Y') (hS : Kq.IsSymm) (hT : Kq.TransInv)
    {ν C₀ : ℝ} (hν : 0 < ν) (hw : Kq.wnorm ν ≤ ENNReal.ofReal C₀) (hM : Kq.HasMaxwell 1) (i₁ i₂ : Dir)
    (Y : Fin 3 → Lie N) (k₁ k₂ : Dir → ℝ) :
    ∑ i, (k₁ i + k₂ i) * ∑' x, F0 W.toLocalTerms X i i₁ i₂ Y x * qf k₁ k₂ i₁ i₂ x =
      cfrak (Y 0) (Y 1) (Y 2) * (((∑ a, k₂ a ^ 2) - ∑ a, k₁ a ^ 2) * (if i₁ = i₂ then 1 else 0) +
        k₁ i₁ * k₁ i₂ - k₂ i₁ * k₂ i₂) := by
  have hl := hasSum_sum fun i (_ : i ∈ Finset.univ) => left_dir W hX i i₁ i₂ Y k₁ k₂
  have hr := ((chi_sum hT hν hw hM i₁ i₂ k₁ k₂).sub (chi_sum' hT hS hν hw hM i₁ i₂ k₁ k₂)).mul_left
    ((1 / 2 : ℝ) * cfrak (Y 0) (Y 1) (Y 2))
  have h := hl.unique (hr.congr_fun fun x => ?_)
  · have e : ∀ i, -2 * (k₁ i + k₂ i) * ∑' x, F0 W.toLocalTerms X i i₁ i₂ Y x * qf k₁ k₂ i₁ i₂ x =
        -2 * ((k₁ i + k₂ i) * ∑' x, F0 W.toLocalTerms X i i₁ i₂ Y x * qf k₁ k₂ i₁ i₂ x) := fun i => by ring
    simp only [e, ← Finset.mul_sum] at h
    have hsw : (if i₂ = i₁ then (1 : ℝ) else 0) = if i₁ = i₂ then 1 else 0 := if_congr eq_comm rfl rfl
    simp only [Mq, hsw] at h
    linear_combination (-1 / 2 : ℝ) * h
  · rw [← Finset.sum_mul, flat_ward hD W.toLocalTerms X Kq hK hS 0 (x.1, i₁) (x.2, i₂) Y]
    ring

end YMFlow.M3.Proofs.Vertex
