module

public import YMFlow.M3.Proofs.Generator.Cut

/-!
# l.generator, helper: sums over boxes of `ℤ⁴`

`Bx l` is the box `|z_k| ≤ 2^{l+2}`; it contains the points `z` with `‖z + w‖ ≤ 2·2^l` for the offsets `‖w‖ ≤ 1`.
The sum of `(1+‖z+w‖)^e` over the box is at most `C 2^{l(e+4)} (l+1)` for `e ≥ -4`.
`Cv`: a family acts on functions of the size `A` with the Lipschitz constant `A 2^{-l}` as a sum of the order `s`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff Topology

namespace YMFlow.M3.Proofs.Generator

open YMFlow

/-- The box of the scale `l`. -/
def Bx (l : ℕ) : Finset (Pt ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(2 ^ (l + 2) : ℤ)) (2 ^ (l + 2))

theorem mem_Bx {l : ℕ} {z : Pt ℤ} : z ∈ Bx l ↔ ‖ptR z‖ ≤ 2 ^ (l + 2) := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  simp only [Bx, Fintype.mem_piFinset, Finset.mem_Icc, ← abs_le, ptR, Real.norm_eq_abs]
  refine forall_congr' fun i => ?_
  exact_mod_cast Iff.rfl

theorem mem_Bx_of {l : ℕ} {z : Pt ℤ} {w : Dir → ℝ} (hw : ‖w‖ ≤ 1) (h : ‖ptR z + w‖ ≤ 2 * 2 ^ l) : z ∈ Bx l := by
  rw [mem_Bx]
  have h1 : ‖ptR z‖ ≤ ‖ptR z + w‖ + ‖w‖ := by simpa using norm_sub_le (ptR z + w) w
  have := one_le_two_pow' l
  rw [pow_add]; linarith

theorem Bx_mono (l : ℕ) : Bx l ⊆ Bx (l + 1) := fun z hz => by
  rw [mem_Bx] at hz ⊢
  exact hz.trans (pow_le_pow_right₀ (by norm_num) (by omega))

theorem card_Bx (l : ℕ) : ((Bx l).card : ℝ) ≤ (9 * 2 ^ l) ^ 4 := by
  have h1 : (Bx l).card = (2 * 2 ^ (l + 2) + 1) ^ 4 := by
    simp only [Bx, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    have : ((2 : ℤ) ^ (l + 2) + 1 - -2 ^ (l + 2)) = ((2 * 2 ^ (l + 2) + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  rw [h1]
  push_cast
  refine pow_le_pow_left₀ (by positivity) ?_ 4
  rw [pow_add]; linarith [one_le_two_pow' l]

/-- The logarithmic sum. -/
theorem harm_le (w : Dir → ℝ) (hw : ‖w‖ ≤ 1) (l : ℕ) :
    ∑ z ∈ Bx l, (1 + ‖ptR z + w‖) ^ (-4 : ℝ) ≤ 6561 * ((l : ℝ) + 1) := by
  have hb : ∀ v : Dir → ℝ, (1 + ‖v‖) ^ (-4 : ℝ) = ((1 + ‖v‖) ^ 4)⁻¹ := fun v => by
    rw [Real.rpow_neg (by positivity)]; norm_cast
  simp only [hb]
  induction l with
  | zero =>
    refine (Finset.sum_le_card_nsmul _ _ 1 fun z _ => ?_).trans ?_
    · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg (ptR z + w)]))
    · have := card_Bx 0
      rw [nsmul_eq_mul]; norm_num at this ⊢; exact this
  | succ l ih =>
    rw [← Finset.sum_sdiff (Bx_mono l)]
    have h1 : ∑ z ∈ Bx (l + 1) \ Bx l, ((1 + ‖ptR z + w‖) ^ 4)⁻¹ ≤ 6561 := by
      refine (Finset.sum_le_card_nsmul _ _ ((2 ^ (l + 2)) ^ 4)⁻¹ fun z hz => ?_).trans ?_
      · have h2 : 2 ^ (l + 2) < ‖ptR z‖ := by
          have := (Finset.mem_sdiff.1 hz).2
          rwa [mem_Bx, not_le] at this
        have h3 : ‖ptR z‖ ≤ ‖ptR z + w‖ + ‖w‖ := by simpa using norm_sub_le (ptR z + w) w
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 4)
      · have h2 : ((Bx (l + 1) \ Bx l).card : ℝ) ≤ (9 * 2 ^ (l + 1)) ^ 4 :=
          (Nat.cast_le.2 (Finset.card_le_card Finset.sdiff_subset)).trans (card_Bx (l + 1))
        rw [nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        refine h2.trans ?_
        have e1 : (2 : ℝ) ^ (l + 2) = 2 * 2 ^ (l + 1) := by rw [pow_succ 2 (l + 1)]; ring
        have e2 : (0 : ℝ) ≤ (2 ^ (l + 1)) ^ 4 := by positivity
        rw [e1, mul_pow, mul_pow]; nlinarith
    push_cast
    linarith

theorem level_le {ℓ : ℝ} (hℓ : 1 / 2 ≤ ℓ) (l : ℕ) : (l : ℝ) + 1 ≤ 2 * Lg ℓ (2 ^ l) := by
  have h1 : (l : ℝ) * Real.log 2 ≤ Real.log (2 + 2 ^ l) := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) (by linarith)
  have h2 := Real.log_two_gt_d9
  have h3 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  unfold Lg; nlinarith

/-- The sum of a power over the box. -/
theorem box_sum_le {e : ℝ} (he : -4 ≤ e) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (ℓ : ℝ) (w : Dir → ℝ) (l : ℕ), 1 / 2 ≤ ℓ → ‖w‖ ≤ 1 →
    ∑ z ∈ Bx l, (1 + ‖ptR z + w‖) ^ e ≤ K * ((2 : ℝ) ^ l) ^ (e + 4) * Lg ℓ (2 ^ l) := by
  refine ⟨6 ^ (e + 4) * 13122, by positivity, fun ℓ w l hℓ hw => ?_⟩
  have hl := one_le_two_pow' l
  calc ∑ z ∈ Bx l, (1 + ‖ptR z + w‖) ^ e
      ≤ ∑ z ∈ Bx l, (6 * 2 ^ l) ^ (e + 4) * (1 + ‖ptR z + w‖) ^ (-4 : ℝ) := by
        refine Finset.sum_le_sum fun z hz => ?_
        have h1 : 1 + ‖ptR z + w‖ ≤ 6 * 2 ^ l := by
          have h2 := norm_add_le (ptR z) w
          have h3 := mem_Bx.1 hz
          rw [pow_add] at h3; linarith
        have h0 : (0 : ℝ) < 1 + ‖ptR z + w‖ := by positivity
        have e1 : (1 + ‖ptR z + w‖) ^ e = (1 + ‖ptR z + w‖) ^ (e + 4) * (1 + ‖ptR z + w‖) ^ (-4 : ℝ) := by
          rw [← Real.rpow_add h0]; congr 1; ring
        rw [e1]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h0.le h1 (by linarith)) (by positivity)
    _ = (6 * 2 ^ l) ^ (e + 4) * ∑ z ∈ Bx l, (1 + ‖ptR z + w‖) ^ (-4 : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ (6 * 2 ^ l) ^ (e + 4) * (6561 * (2 * Lg ℓ (2 ^ l))) := by
        refine mul_le_mul_of_nonneg_left ((harm_le w hw l).trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (level_le hℓ l) (by norm_num)
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity)]; ring

variable {ι : Type} {ℓ : ι → ℝ} {e : ℝ} {c : ℕ} {f : ι → (Dir → ℝ) → ℝ}

/-- The sum of the absolute values over the box, with the weight `1 + ‖v‖` to a power `m`. -/
theorem Sym.box_abs (hℓ : ∀ i, 1 / 2 ≤ ℓ i) (h : Sym ℓ e c f) (m : ℕ) (he : -4 ≤ e + m) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ i (w : Dir → ℝ) (l : ℕ), ‖w‖ ≤ 1 → ∑ z ∈ Bx l, (1 + ‖ptR z + w‖) ^ m * |f i (ptR z + w)| ≤
      K * ((2 : ℝ) ^ l) ^ (e + m + 4) * Lg (ℓ i) (2 ^ l) ^ (c + 1) := by
  obtain ⟨K, hK, hb⟩ := h.abs_le
  obtain ⟨K', hK', hs⟩ := box_sum_le he
  have hlog : (0 : ℝ) ≤ 1 + Real.log 5 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5)]
  refine ⟨K * (1 + Real.log 5) ^ c * K', by positivity, fun i w l hw => ?_⟩
  have hl := one_le_two_pow' l
  have h0 := one_le_Lg (hℓ i) (two_pow_pos' l).le
  calc ∑ z ∈ Bx l, (1 + ‖ptR z + w‖) ^ m * |f i (ptR z + w)|
      ≤ ∑ z ∈ Bx l, K * ((1 + Real.log 5) * Lg (ℓ i) (2 ^ l)) ^ c * (1 + ‖ptR z + w‖) ^ (e + m) := by
        refine Finset.sum_le_sum fun z hz => ?_
        have hx : (0 : ℝ) < 1 + ‖ptR z + w‖ := by positivity
        have h1 : ‖ptR z + w‖ ≤ 5 * 2 ^ l := by
          have h2 := norm_add_le (ptR z) w
          have h3 := mem_Bx.1 hz
          rw [pow_add] at h3; linarith
        have h2 : Lg (ℓ i) ‖ptR z + w‖ ≤ (1 + Real.log 5) * Lg (ℓ i) (2 ^ l) :=
          (Lg_mono (norm_nonneg _) h1).trans (Lg_mul_le (hℓ i) (by positivity) (by norm_num))
        have h3 := one_le_Lg (hℓ i) (norm_nonneg (ptR z + w))
        calc (1 + ‖ptR z + w‖) ^ m * |f i (ptR z + w)|
            ≤ (1 + ‖ptR z + w‖) ^ m * (K * (1 + ‖ptR z + w‖) ^ e * Lg (ℓ i) ‖ptR z + w‖ ^ c) :=
              mul_le_mul_of_nonneg_left (hb i _) (by positivity)
          _ = K * Lg (ℓ i) ‖ptR z + w‖ ^ c * (1 + ‖ptR z + w‖) ^ (e + m) := by
              rw [Real.rpow_add hx, Real.rpow_natCast]; ring
          _ ≤ _ := by gcongr
    _ = K * ((1 + Real.log 5) * Lg (ℓ i) (2 ^ l)) ^ c * ∑ z ∈ Bx l, (1 + ‖ptR z + w‖) ^ (e + m) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ K * ((1 + Real.log 5) * Lg (ℓ i) (2 ^ l)) ^ c * (K' * ((2 : ℝ) ^ l) ^ (e + m + 4) * Lg (ℓ i) (2 ^ l)) :=
        mul_le_mul_of_nonneg_left (hs (ℓ i) w l (hℓ i) hw) (by positivity)
    _ = _ := by rw [mul_pow, pow_succ]; ring

/-- The sums of the family `F` against functions of the size `A` and the Lipschitz constant `A 2^{-l}`. -/
def Cv (ℓ : ι → ℝ) (s : ℝ) (c : ℕ) (w : ι → Dir → ℝ) (F : ι × ℕ → (Dir → ℝ) → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ i l (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : (Dir → ℝ) → E) (A : ℝ), 0 ≤ A →
    (∀ x, ‖φ x‖ ≤ A) → (∀ x y, ‖φ x - φ y‖ ≤ A * ((2 : ℝ) ^ l)⁻¹ * ‖x - y‖) → ∀ x,
    ‖∑ z ∈ Bx l, F (i, l) (ptR z + w i) • φ (x - (ptR z + w i))‖ ≤
      K * A * ((2 : ℝ) ^ l) ^ (s + 4) * Lg (ℓ i) (2 ^ l) ^ c

/-- Absolute sums suffice for the orders `≥ -4`. -/
theorem Sym.cv (hℓ : ∀ i, 1 / 2 ≤ ℓ i) (h : Sym ℓ e c f) (he : -4 ≤ e) {w : ι → Dir → ℝ} (hw : ∀ i, ‖w i‖ ≤ 1)
    {χ : ι × ℕ → (Dir → ℝ) → ℝ} (hχ : ∀ p x, |χ p x| ≤ 1) : Cv ℓ e (c + 1) w (fun p x => χ p x * f p.1 x) := by
  obtain ⟨K, hK, hb⟩ := h.box_abs hℓ 0 (by simpa using he)
  refine ⟨K, hK, fun i l E _ _ φ A hA h1 _ x => ?_⟩
  have hb' := hb i (w i) l (hw i)
  simp only [pow_zero, one_mul, Nat.cast_zero, add_zero] at hb'
  calc _ ≤ ∑ z ∈ Bx l, |f i (ptR z + w i)| * A := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        refine mul_le_mul ?_ (h1 _) (norm_nonneg _) (abs_nonneg _)
        exact mul_le_of_le_one_left (abs_nonneg _) (hχ _ _)
    _ = (∑ z ∈ Bx l, |f i (ptR z + w i)|) * A := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_right hb' hA).trans (le_of_eq (by ring))

/-- The order `-5`, with small sums. -/
theorem Sym.cv_zero (hℓ : ∀ i, 1 / 2 ≤ ℓ i) (h : Sym ℓ (-5) c f) {w : ι → Dir → ℝ} (hw : ∀ i, ‖w i‖ ≤ 1)
    {χ : ι × ℕ → (Dir → ℝ) → ℝ} (hχ : ∀ p x, |χ p x| ≤ 1) {K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (h0 : ∀ i l, |∑ z ∈ Bx l, χ (i, l) (ptR z + w i) * f i (ptR z + w i)| ≤
      K₀ * ((2 : ℝ) ^ l)⁻¹ * Lg (ℓ i) (2 ^ l) ^ (c + 1)) :
    Cv ℓ (-5) (c + 1) w (fun p x => χ p x * f p.1 x) := by
  obtain ⟨K, hK, hb⟩ := h.box_abs hℓ 1 (by norm_num)
  refine ⟨K + K₀, by positivity, fun i l E _ _ φ A hA h1 h2 x => ?_⟩
  have hl := two_pow_pos' l
  have hb' := hb i (w i) l (hw i)
  have e0 : (-5 : ℝ) + (1 : ℕ) + 4 = 0 := by norm_num
  have e1 : ((2 : ℝ) ^ l) ^ ((-5 : ℝ) + 4) = ((2 : ℝ) ^ l)⁻¹ := by
    rw [show (-5 : ℝ) + 4 = -1 by norm_num, Real.rpow_neg_one]
  rw [e0, Real.rpow_zero, mul_one] at hb'
  rw [e1]
  have split : ∑ z ∈ Bx l, (χ (i, l) (ptR z + w i) * f i (ptR z + w i)) • φ (x - (ptR z + w i)) =
      ∑ z ∈ Bx l, (χ (i, l) (ptR z + w i) * f i (ptR z + w i)) • (φ (x - (ptR z + w i)) - φ x) +
        (∑ z ∈ Bx l, χ (i, l) (ptR z + w i) * f i (ptR z + w i)) • φ x := by
    rw [Finset.sum_smul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by rw [← smul_add, sub_add_cancel]
  dsimp only
  rw [split]
  refine (norm_add_le _ _).trans ?_
  have t1 : ‖∑ z ∈ Bx l, (χ (i, l) (ptR z + w i) * f i (ptR z + w i)) • (φ (x - (ptR z + w i)) - φ x)‖ ≤
      K * Lg (ℓ i) (2 ^ l) ^ (c + 1) * (A * ((2 : ℝ) ^ l)⁻¹) := by
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hb' (by positivity)))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun z _ => ?_
    have h3 := h2 (x - (ptR z + w i)) x
    rw [sub_sub_cancel_left, norm_neg] at h3
    rw [norm_smul, Real.norm_eq_abs, abs_mul, pow_one]
    calc _ ≤ 1 * |f i (ptR z + w i)| * (A * ((2 : ℝ) ^ l)⁻¹ * ‖ptR z + w i‖) := by
          gcongr
          exact hχ _ _
      _ ≤ (1 + ‖ptR z + w i‖) * |f i (ptR z + w i)| * (A * ((2 : ℝ) ^ l)⁻¹) := by
          have : (0 : ℝ) ≤ |f i (ptR z + w i)| * (A * ((2 : ℝ) ^ l)⁻¹) := by positivity
          nlinarith
  have t2 : ‖(∑ z ∈ Bx l, χ (i, l) (ptR z + w i) * f i (ptR z + w i)) • φ x‖ ≤
      K₀ * ((2 : ℝ) ^ l)⁻¹ * Lg (ℓ i) (2 ^ l) ^ (c + 1) * A := by
    rw [norm_smul, Real.norm_eq_abs]
    have := one_le_Lg (hℓ i) hl.le
    exact mul_le_mul (h0 i l) (h1 x) (norm_nonneg _) (by positivity)
  refine (add_le_add t1 t2).trans (le_of_eq (by ring))

end YMFlow.M3.Proofs.Generator
