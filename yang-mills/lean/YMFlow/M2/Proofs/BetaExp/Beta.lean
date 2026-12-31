module

public import YMFlow.M2.Proofs.BetaExp.Disc

/-!
# l.betaexp (ii): `β_{m+i}^{-1}` against `z_i(β_m^{-1})`

In the reciprocal variables `y_j = 1/z_j(β^{-1})` the recursion (e.zflow) reads `y_{j+1} = y_j + G_j(1/y_j)`,
`G_j(t) = Σ_h a_{m+j,h} t^{h-1}`, and (e.betaflow) reads `|β_{m+j+1} - β_{m+j} - G_j(1/β_{m+j})| ≤ Cβ_{m+j}^{-n}`.
`G_j` is Lipschitz on `[-1,1]`, so `δ_j = |β_{m+j} - y_j|` grows by `(1 + Cβ^{-2})` and `Cβ^{-n}` per step.
The sequence `u j = β_{m+j}` and the two bounds per step are hypotheses here (`beta_bound`).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.BetaExp

open Finset

/-- `G(t) = Σ_{h=1}^n b_h t^{h-1}`. -/
def gsum (b : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ := ∑ h ∈ Icc 1 n, b h * t ^ (h - 1)

/-- The constant of l.betaexp (ii). -/
def bigC (n : ℕ) (A M C1 : ℝ) : ℝ :=
  4 + 2 / cst n A + 4 / cst n A ^ 2 + 4 * M ^ 2 + 5 * (n * n * A) + 5 * (|C1| * 2 ^ n)

theorem four_le_bigC {n : ℕ} {A : ℝ} (hA0 : 0 ≤ A) (M C1 : ℝ) : 4 ≤ bigC n A M C1 := by
  have := cst_pos (n := n) hA0
  have : 0 ≤ (n : ℝ) * n * A := by positivity
  have : 0 ≤ |C1| * 2 ^ n := by positivity
  have : 0 ≤ 2 / cst n A := by positivity
  have : 0 ≤ 4 / cst n A ^ 2 := by positivity
  have : 0 ≤ 4 * M ^ 2 := by positivity
  unfold bigC
  linarith

private theorem half_le {M t β : ℝ} (hb : 0 ≤ β) (h1 : t ^ 2 ≤ β)
    (h2 : 4 * M ^ 2 ≤ β) : M * t ≤ β / 2 := by
  by_contra h
  replace h := lt_of_not_ge h
  have h3 : (β / 2) ^ 2 < (M * t) ^ 2 := by gcongr
  nlinarith [mul_le_mul h2 h1 (sq_nonneg t) hb]

private theorem rough_ind {u : ℕ → ℝ} {M : ℝ} {i : ℕ} (h : ∀ j < i, u j - M ≤ u (j + 1)) :
    ∀ j ≤ i, u 0 - M * j ≤ u j
  | 0, _ => by simp
  | j + 1, hj => by
    have h1 := rough_ind h j (by omega)
    have h2 := h j (by omega)
    push_cast; linarith

private theorem inv_succ {b : ℕ → ℝ} {n : ℕ} {x : ℝ} (hx : x ≠ 0) :
    (x / (1 + ∑ h ∈ Icc 1 n, b h * x ^ h))⁻¹ = x⁻¹ + gsum b n x := by
  rw [inv_div, add_div, Finset.sum_div, one_div, gsum]
  congr 1
  refine sum_congr rfl fun h hh => ?_
  have h1 : 1 ≤ h := (mem_Icc.1 hh).1
  rw [show x ^ h = x ^ (h - 1) * x by rw [← pow_succ, Nat.sub_add_cancel h1]]
  field_simp

theorem sum_rpow {b : ℕ → ℝ} {n : ℕ} {u : ℝ} (hu : 0 < u) :
    ∑ h ∈ Icc 1 n, b h * u ^ ((1 : ℝ) - h) = gsum b n u⁻¹ := by
  refine sum_congr rfl fun h hh => ?_
  have h1 : 1 ≤ h := (mem_Icc.1 hh).1
  rw [show (1 : ℝ) - h = -((h - 1 : ℕ) : ℝ) by rw [Nat.cast_sub h1]; push_cast; ring,
    Real.rpow_neg hu.le, Real.rpow_natCast, inv_pow]

theorem rpow_neg_nat {u : ℝ} (hu : 0 < u) (k : ℕ) : u ^ (-(k : ℝ)) = (u ^ k)⁻¹ := by
  rw [Real.rpow_neg hu.le, Real.rpow_natCast]

private theorem lip {b : ℕ → ℝ} {n : ℕ} {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ h ∈ Icc 1 n, |b h| ≤ A)
    {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    |gsum b n s - gsum b n t| ≤ n * n * A * |s - t| := by
  rw [gsum, gsum, ← sum_sub_distrib]
  calc _ ≤ ∑ h ∈ Icc 1 n, |b h * s ^ (h - 1) - b h * t ^ (h - 1)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ h ∈ Icc 1 n, n * A * |s - t| := by
        refine sum_le_sum fun h hh => ?_
        rw [← mul_sub, abs_mul]
        have hp := abs_pow_sub_pow_le s t (h - 1)
        have hm : max |s| |t| ^ (h - 1 - 1) ≤ 1 :=
          pow_le_one₀ (le_max_of_le_left (abs_nonneg _)) (max_le hs ht)
        have hh' : ((h - 1 : ℕ) : ℝ) ≤ n := by
          have := (mem_Icc.1 hh).2; exact_mod_cast (show h - 1 ≤ n by omega)
        have hst := abs_nonneg (s - t)
        have hq : |s ^ (h - 1) - t ^ (h - 1)| ≤ |s - t| * n :=
          hp.trans (by
            calc |s - t| * ((h - 1 : ℕ) : ℝ) * max |s| |t| ^ (h - 1 - 1)
                ≤ |s - t| * ((h - 1 : ℕ) : ℝ) * 1 :=
                  mul_le_mul_of_nonneg_left hm (mul_nonneg hst (Nat.cast_nonneg _))
              _ ≤ |s - t| * n := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hh' hst)
        calc |b h| * |s ^ (h - 1) - t ^ (h - 1)| ≤ A * (|s - t| * n) :=
              mul_le_mul (hA h hh) hq (abs_nonneg _) hA0
          _ = n * A * |s - t| := by ring
    _ = n * n * A * |s - t| := by simp [mul_assoc]

private theorem inv_diff {u y β : ℝ} (hβ : 0 < β) (hu : β / 2 ≤ u) (hy : 4 * β / 5 ≤ y) :
    |u⁻¹ - y⁻¹| ≤ 5 / 2 * |u - y| * (β ^ 2)⁻¹ := by
  have hu0 : 0 < u := by linarith
  have hy0 : 0 < y := by linarith
  rw [inv_sub_inv hu0.ne' hy0.ne', abs_div, abs_of_pos (mul_pos hu0 hy0), abs_sub_comm,
    div_le_iff₀ (mul_pos hu0 hy0)]
  have huy : 2 / 5 * β ^ 2 ≤ u * y := by nlinarith
  have hw : 0 < (β ^ 2)⁻¹ := by positivity
  have h1 : (β ^ 2)⁻¹ * β ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
  have h2 : 1 ≤ 5 / 2 * (β ^ 2)⁻¹ * (u * y) := by nlinarith
  nlinarith [abs_nonneg (u - y)]

private theorem delta_ind {u x : ℕ → ℝ} {G : ℕ → ℝ → ℝ} {β L C2 e : ℝ} {i : ℕ} (hβ : 2 ≤ β)
    (hL : 0 ≤ L) (hC2 : 0 ≤ C2) (he : 0 ≤ e) (hLβ : 5 * L ≤ β) (hiβ : (i : ℝ) ≤ β)
    (hu : ∀ j ≤ i, β / 2 ≤ u j) (hx : ∀ j ≤ i, 4 * β / 5 ≤ (x j)⁻¹) (hx1 : ∀ j ≤ i, |x j| ≤ 1)
    (hrec : ∀ j < i, (x (j + 1))⁻¹ = (x j)⁻¹ + G j (x j))
    (hf : ∀ j < i, |u (j + 1) - u j - G j (u j)⁻¹| ≤ C2 * e)
    (hlip : ∀ j < i, ∀ s t, |s| ≤ 1 → |t| ≤ 1 → |G j s - G j t| ≤ L * |s - t|)
    (h0 : u 0 = (x 0)⁻¹) : ∀ j ≤ i, |u j - (x j)⁻¹| ≤ 2 * C2 * j * e
  | 0, _ => by simp [h0]
  | j + 1, hj => by
    have hji : j < i := by omega
    have ih := delta_ind hβ hL hC2 he hLβ hiβ hu hx hx1 hrec hf hlip h0 j hji.le
    have hβ0 : 0 < β := by linarith
    have huj := hu j hji.le
    have hu1 : |(u j)⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.2 (by linarith))]; exact inv_le_one_of_one_le₀ (by linarith)
    have hd := inv_diff hβ0 huj (hx j hji.le)
    rw [inv_inv] at hd
    have hg := hlip j hji _ _ hu1 (hx1 j hji.le)
    have hw : 0 ≤ (β ^ 2)⁻¹ := by positivity
    have hjβ : (j : ℝ) ≤ β := le_trans (by exact_mod_cast hji.le) hiβ
    have h5 : 5 * L * j * (β ^ 2)⁻¹ ≤ 1 := by
      have : 5 * L * j ≤ β ^ 2 := by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      calc 5 * L * j * (β ^ 2)⁻¹ ≤ β ^ 2 * (β ^ 2)⁻¹ := mul_le_mul_of_nonneg_right this hw
        _ = 1 := mul_inv_cancel₀ (by positivity)
    have hsplit : u (j + 1) - (x (j + 1))⁻¹ = (u (j + 1) - u j - G j (u j)⁻¹) +
        (u j - (x j)⁻¹) + (G j (u j)⁻¹ - G j (x j)) := by
      rw [hrec j hji]; ring
    rw [hsplit]
    have h3 := abs_add_three (u (j + 1) - u j - G j (u j)⁻¹) (u j - (x j)⁻¹)
      (G j (u j)⁻¹ - G j (x j))
    have hLd : L * |(u j)⁻¹ - x j| ≤ L * (5 / 2 * |u j - (x j)⁻¹| * (β ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left hd hL
    have hk : L * (5 / 2 * |u j - (x j)⁻¹| * (β ^ 2)⁻¹) ≤ C2 * e := by
      calc _ ≤ L * (5 / 2 * (2 * C2 * j * e) * (β ^ 2)⁻¹) := by gcongr
        _ = (5 * L * j * (β ^ 2)⁻¹) * (C2 * e) := by ring
        _ ≤ 1 * (C2 * e) := mul_le_mul_of_nonneg_right h5 (mul_nonneg hC2 he)
        _ = C2 * e := one_mul _
    push_cast
    linarith [hf j hji]

/-- The facts about `x_j = z_j(β^{-1})` which the comparison needs, from l.betaexp (i). -/
private theorem x_facts {a : ℕ → ℕ → ℝ} {n : ℕ} {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ m h, h ∈ Icc 1 n → |a m h| ≤ A) {m i : ℕ} {β : ℝ} (hβ : 4 ≤ β)
    (h1i : 1 + (i : ℝ) ≤ cst n A * β) :
    (∀ j ≤ i, 0 < zflow a m n j β⁻¹ ∧ 4 * β / 5 ≤ (zflow a m n j β⁻¹)⁻¹ ∧
      |zflow a m n j β⁻¹| ≤ 1) ∧
    ∀ j < i, (1 + ∑ h ∈ Icc 1 n, a (m + j) h * zflow a m n j β⁻¹ ^ h) ≠ 0 := by
  have hc := cst_pos (n := n) hA0
  have hβ0 : 0 < β := by linarith
  have hz : ‖((β⁻¹ : ℝ) : ℂ)‖ ≤ cst n A / (1 + i) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hβ0),
      le_div_iff₀ (by positivity), inv_mul_le_iff₀ hβ0]
    linarith [mul_comm (cst n A) β]
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have hz' : ‖((β⁻¹ : ℝ) : ℂ)‖ ≤ cst n A / (1 + j) :=
      hz.trans (div_le_div_of_nonneg_left hc.le (by positivity)
        (by have : (j : ℝ) ≤ i := by exact_mod_cast hj
            linarith))
    have h4 := (disc hA0 hA m j).2.2 _ hz'
    rw [zflowC_ofReal, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hβ0)] at h4
    have hb := abs_le.1 h4
    have hβi : β⁻¹ ≤ 1 / 4 := by rw [inv_le_comm₀ hβ0 (by norm_num)]; linarith
    have hpos : 0 < zflow a m n j β⁻¹ := by linarith [inv_pos.2 hβ0]
    refine ⟨hpos, ?_, ?_⟩
    · have h5 := inv_anti₀ hpos (show zflow a m n j β⁻¹ ≤ 5 / 4 * β⁻¹ by linarith)
      have h6 : (5 / 4 * β⁻¹)⁻¹ = 4 * β / 5 := by field_simp
      linarith
    · rw [abs_of_pos hpos]; linarith
  · have h4 := (disc hA0 hA m i).1 _ hz j hj
    rw [zflowC_ofReal] at h4
    exact_mod_cast h4

private theorem one_add_le {c β i : ℝ} (hc : 0 < c) (hβ : 4 / c ^ 2 ≤ β) (hβ4 : 4 ≤ β)
    (hi : i ≤ Real.sqrt β) : 1 + i ≤ c * β := by
  have hβ0 : 0 < β := by linarith
  have hs := Real.sqrt_nonneg β
  have hss : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ0.le
  have hs1 : 1 ≤ Real.sqrt β := by nlinarith
  have h4 : 4 ≤ c ^ 2 * β := by rwa [div_le_iff₀ (by positivity), mul_comm] at hβ
  have hsq : (c * Real.sqrt β) ^ 2 = c ^ 2 * β := by rw [mul_pow, sq (Real.sqrt β), hss]
  have hcs : 2 ≤ c * Real.sqrt β := by nlinarith [mul_nonneg hc.le hs]
  have : c * β = (c * Real.sqrt β) * Real.sqrt β := by rw [mul_assoc, hss]
  rw [this]; nlinarith

private theorem inv_pow_le {u β : ℝ} (hβ : 0 < β) (hu : β / 2 ≤ u) (n : ℕ) :
    (u ^ n)⁻¹ ≤ 2 ^ n * (β ^ n)⁻¹ := by
  have h := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hu n)
  rwa [div_pow, inv_div, div_eq_mul_inv] at h

/-- **l.betaexp (ii)** for a sequence `u j = β_{m+j}`, `u 0 = β`, with the drift bound `u (j+1) ≥ u j - M`
and (e.betaflow) at each step `j < i`. -/
theorem beta_bound {a : ℕ → ℕ → ℝ} {n : ℕ} {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ m h, h ∈ Icc 1 n → |a m h| ≤ A) {M C1 β : ℝ} (hM : 0 ≤ M) {u : ℕ → ℝ} {m i : ℕ}
    (h0 : u 0 = β) (hC : bigC n A M C1 ≤ β) (hi : (i : ℝ) ≤ Real.sqrt β)
    (hrough : ∀ j < i, u j - M ≤ u (j + 1))
    (hflow : ∀ j < i, 0 < u j →
      |u (j + 1) - u j - gsum (a (m + j)) n (u j)⁻¹| ≤ C1 * (u j ^ n)⁻¹) :
    |(u i)⁻¹ - zflow a m n i β⁻¹| ≤ bigC n A M C1 * (1 + i) * (β ^ (n + 2))⁻¹ := by
  have hc := cst_pos (n := n) hA0
  have hL : 0 ≤ (n : ℝ) * n * A := by positivity
  have hC2 : 0 ≤ |C1| * 2 ^ n := by positivity
  have hb : 4 + 2 / cst n A + 4 / cst n A ^ 2 + 4 * M ^ 2 + 5 * (n * n * A) +
      5 * (|C1| * 2 ^ n) ≤ β := hC
  have h2c : 0 ≤ 2 / cst n A := by positivity
  have h4c : 0 ≤ 4 / cst n A ^ 2 := by positivity
  have hM2 : 0 ≤ 4 * M ^ 2 := by positivity
  have hβ4 : 4 ≤ β := by linarith
  have hβ0 : 0 < β := by linarith
  have hs := Real.sqrt_nonneg β
  have hss : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ0.le
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hi2 : (i : ℝ) ^ 2 ≤ β := by nlinarith
  have hiβ : (i : ℝ) ≤ β := by nlinarith
  have h1i := one_add_le hc (by linarith) hβ4 hi
  have hMi : M * i ≤ β / 2 := half_le hβ0.le hi2 (by linarith)
  have hu : ∀ j ≤ i, β / 2 ≤ u j := fun j hj => by
    have h1 := rough_ind hrough j hj
    have hj' : (j : ℝ) ≤ i := by exact_mod_cast hj
    have h2 : M * j ≤ M * i := mul_le_mul_of_nonneg_left hj' hM
    linarith
  obtain ⟨hx, -⟩ := x_facts hA0 hA (m := m) hβ4 h1i
  have hδ := delta_ind (u := u) (x := fun j => zflow a m n j β⁻¹)
    (G := fun j => gsum (a (m + j)) n) (L := n * n * A) (C2 := |C1| * 2 ^ n) (e := (β ^ n)⁻¹)
    (by linarith) hL hC2 (by positivity) (by linarith) hiβ hu (fun j hj => (hx j hj).2.1)
    (fun j hj => (hx j hj).2.2)
    (fun j hj => by
      show (zflow a m n (j + 1) β⁻¹)⁻¹ =
        (zflow a m n j β⁻¹)⁻¹ + gsum (a (m + j)) n (zflow a m n j β⁻¹)
      rw [zflow_succ, inv_succ (hx j hj.le).1.ne'])
    (fun j hj => by
      have hpos : 0 < u j := by linarith [hu j hj.le]
      calc _ ≤ C1 * (u j ^ n)⁻¹ := hflow j hj hpos
        _ ≤ |C1| * (u j ^ n)⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |C1| * (2 ^ n * (β ^ n)⁻¹) :=
            mul_le_mul_of_nonneg_left (inv_pow_le hβ0 (hu j hj.le) n) (abs_nonneg _)
        _ = |C1| * 2 ^ n * (β ^ n)⁻¹ := by ring)
    (fun j _ s t hs ht => lip hA0 (hA (m + j)) hs ht)
    (by rw [h0, zflow_zero, inv_inv]) i le_rfl
  have hd := inv_diff hβ0 (hu i le_rfl) (hx i le_rfl).2.1
  rw [inv_inv] at hd
  have hδ' : |u i - (zflow a m n i β⁻¹)⁻¹| ≤ 2 * (|C1| * 2 ^ n) * i * (β ^ n)⁻¹ := hδ
  have hw : 0 ≤ (β ^ 2)⁻¹ := by positivity
  have hpow : (β ^ n)⁻¹ * (β ^ 2)⁻¹ = (β ^ (n + 2))⁻¹ := by rw [pow_add, mul_inv]
  have hw2 : 0 ≤ (β ^ (n + 2))⁻¹ := by positivity
  have hfin : 5 * (|C1| * 2 ^ n) * i ≤ bigC n A M C1 * (1 + i) :=
    mul_le_mul (by unfold bigC; linarith) (by linarith) hi0 (by unfold bigC; linarith)
  calc _ ≤ 5 / 2 * |u i - (zflow a m n i β⁻¹)⁻¹| * (β ^ 2)⁻¹ := hd
    _ ≤ 5 / 2 * (2 * (|C1| * 2 ^ n) * i * (β ^ n)⁻¹) * (β ^ 2)⁻¹ := by gcongr
    _ = 5 * (|C1| * 2 ^ n) * i * (β ^ (n + 2))⁻¹ := by rw [← hpow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hfin hw2

end YMFlow.M2.Proofs.BetaExp
