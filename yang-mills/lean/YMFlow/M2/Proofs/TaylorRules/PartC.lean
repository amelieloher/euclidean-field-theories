module

public import YMFlow.M2.Proofs.TaylorRules.CProd

/-!
# x.taylorrules (c): products of kernels

From the uniform hypothesis (`unif_hyp`): (1) `|F_j G_j| ≤ C² e^{-c|x₀-pos j|}` near `0`, summable over `j`
because the fibres of `pos` are bounded; (2) the series is smooth along slices with the sums of the
derivatives (`slice_tsum`), and Leibniz with the triangle inequality through `pos j` (`dirDeriv_mul_bound`)
bounds its coefficients with rate `c/2`; (3) for each `j` the product rule (`taylorInsert_mul_of_decay`),
and the double series over `(f, j)` converges absolutely, so the sums can be exchanged.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.TaylorRules

open YMFlow YMFlow.M2

variable {N : ℕ}

theorem small_zero (δ : ℝ) (hδ : 0 ≤ δ) : ∀ e, ‖(0 : Field ℤ (Lie N)) e‖ ≤ δ :=
  fun e => by simpa using hδ

section

variable {κ : Type} {pos : κ → Pt ℤ} {M : ℕ}
  (hM : ∀ x, {j | pos j = x}.Finite ∧ {j | pos j = x}.ncard ≤ M)
  {F G : κ → Field ℤ (Lie N) → ℝ} {x₀ x₁ : Pt ℤ}
  (hU : ∀ n, ∃ c C δ : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 < δ ∧ UnifH F G pos x₀ x₁ n c C δ)
include hM hU

theorem partC_summable : ∃ δ : ℝ, 0 < δ ∧ ∀ B : Field ℤ (Lie N), (∀ e, ‖B e‖ ≤ δ) →
    Summable fun j => |F j B * G j B| := by
  obtain ⟨c, C, δ, hc, hC, hδ, h⟩ := hU 0
  refine ⟨δ, hδ, fun B hB => ?_⟩
  have hs := (summable_comp_fiber pos hM _ (fun x => (Real.exp_pos _).le)
    (summable_exp_pdist hc x₀)).mul_left (C * C)
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_) hs
  obtain ⟨h1, h2⟩ := h 0 le_rfl B hB j
  have a1 := abs_le_of_coeffBound0 hc.le hC h1
  have a2 := (abs_le_of_coeffBound0 hc.le hC h2).trans
    (mul_le_of_le_one_right hC (exp_neg_le_one hc.le (pdist (pos j) x₁)))
  rw [abs_mul]
  calc |F j B| * |G j B| ≤ (C * Real.exp (-(c * (pdist x₀ (pos j) : ℝ)))) * C :=
        mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
    _ = C * C * Real.exp (-(c * (pdist x₀ (pos j) : ℝ))) := by ring

theorem partC_coeff (n : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ CoeffBound (fun B => ∑' j, F j B * G j B) 0 ![x₀, x₁] n c C := by
  obtain ⟨c, C, δ, hc, hC, hδ, h⟩ := hU n
  have hs := summable_comp_fiber pos hM _ (fun x => (Real.exp_pos _).le)
    (summable_exp_pdist (half_pos hc) x₀)
  set S := ∑' j, Real.exp (-(c / 2 * (pdist x₀ (pos j) : ℝ)))
  refine ⟨c / 2, 2 ^ n * C ^ 2 * S, half_pos hc,
    fun K fs Ys => (slice_tsum hM hc hC hδ h fs Ys).1, fun fs Ys => ?_⟩
  obtain ⟨-, he⟩ := dirDeriv_tsum hM hc hC hδ h fs Ys
  set E := Real.exp (-(c / 2 * (ptDiam (Fin.append ![x₀, x₁] fun i => (fs i).1) : ℝ)))
  set P := ∏ i, ‖Ys i‖
  have hb : ∀ j, |dirDeriv (fun B => F j B * G j B) 0 fs Ys| ≤
      (2 ^ n * C ^ 2 * E * P) * Real.exp (-(c / 2 * (pdist x₀ (pos j) : ℝ))) := fun j =>
    (dirDeriv_mul_bound hc.le (fun k hk => (h k hk 0 (small_zero δ hδ.le) j).1)
      (fun k hk => (h k hk 0 (small_zero δ hδ.le) j).2) fs Ys).trans (le_of_eq (by ring))
  have hsa : Summable fun j => |dirDeriv (fun B => F j B * G j B) 0 fs Ys| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hb (hs.mul_left _)
  rw [he]
  calc |∑' j, dirDeriv (fun B => F j B * G j B) 0 fs Ys|
      ≤ ∑' j, |dirDeriv (fun B => F j B * G j B) 0 fs Ys| := by
        simpa [Real.norm_eq_abs] using
          norm_tsum_le_tsum_norm (f := fun j => dirDeriv (fun B => F j B * G j B) 0 fs Ys)
            (by simpa [Real.norm_eq_abs] using hsa)
    _ ≤ ∑' j, (2 ^ n * C ^ 2 * E * P) * Real.exp (-(c / 2 * (pdist x₀ (pos j) : ℝ))) :=
        hsa.tsum_le_tsum hb (hs.mul_left _)
    _ = 2 ^ n * C ^ 2 * S * E * P := by rw [tsum_mul_left]; ring

omit hM in
theorem hasDecay_of_unif (j : κ) : HasDecayCoeffs (F j) x₀ ∧ HasDecayCoeffs (G j) x₁ := by
  refine ⟨fun m => ?_, fun m => ?_⟩ <;> obtain ⟨c, C, δ, hc, hC, hδ, h⟩ := hU m
  · exact ⟨c, C, hc, coeffBound_anchor (h m le_rfl 0 (small_zero δ hδ.le) j).1
      (anchor_drop x₀ (pos j)) hc.le hC⟩
  · exact ⟨c, C, hc, coeffBound_anchor (h m le_rfl 0 (small_zero δ hδ.le) j).2
      (anchor_drop' (pos j) x₁) hc.le hC⟩

theorem partC_insert_summable {A : Field ℤ (Lie N)} (hA : GrowsPoly A) (n : ℕ) :
    Summable (fun j => ∑ k ∈ Finset.range (n + 1),
      |taylorInsert (F j) A k * taylorInsert (G j) A (n - k)|) := by
  obtain ⟨c, C, δ, hc, hC, hδ, h⟩ := hU n
  choose KF hKF0 hKF using fun k => insert_sum_bound (N := N) hc hC x₀ hA k
  choose KG hKG0 hKG using fun k => insert_sum_bound (N := N) hc hC x₁ hA k
  have h0 := small_zero (N := N) δ hδ.le
  set e := fun j => Real.exp (-(c / 2 * (pdist x₀ (pos j) : ℝ)))
  have hFb : ∀ j, ∀ k ≤ n, |taylorInsert (F j) A k| ≤ (k.factorial : ℝ)⁻¹ * KF k * e j := by
    intro j k hk
    obtain ⟨hs, hle⟩ := hKF k (F j) (pos j) (h k hk 0 h0 j).1
    refine (abs_taylorInsert_le _ _ _ hs).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hGb : ∀ j, ∀ k ≤ n, |taylorInsert (G j) A k| ≤ (k.factorial : ℝ)⁻¹ * KG k := by
    intro j k hk
    obtain ⟨hs, hle⟩ := hKG k (G j) (pos j)
      (coeffBound_anchor (h k hk 0 h0 j).2 (anchor_swap (pos j) x₁) hc.le hC)
    refine (abs_taylorInsert_le _ _ _ hs).trans (mul_le_mul_of_nonneg_left (hle.trans ?_)
      (by positivity))
    exact mul_le_of_le_one_right (hKG0 k) (exp_neg_le_one (half_pos hc).le _)
  have hs := summable_comp_fiber pos hM _ (fun x => (Real.exp_pos _).le)
    (summable_exp_pdist (half_pos hc) x₀)
  set L := ∑ k ∈ Finset.range (n + 1),
    (k.factorial : ℝ)⁻¹ * KF k * ((n - k).factorial : ℝ)⁻¹ * KG (n - k)
  refine Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (fun j => ?_) (hs.mul_left L)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [abs_mul]
  have he0 : 0 ≤ e j := (Real.exp_pos _).le
  calc |taylorInsert (F j) A k| * |taylorInsert (G j) A (n - k)|
      ≤ ((k.factorial : ℝ)⁻¹ * KF k * e j) * (((n - k).factorial : ℝ)⁻¹ * KG (n - k)) :=
        mul_le_mul (hFb j k hk') (hGb j (n - k) (Nat.sub_le n k)) (abs_nonneg _)
          (by have := hKF0 k; positivity)
    _ = _ := by simp only [e]; ring

/-- The double series over `(f, j)` converges absolutely. -/
theorem partC_double_summable {A : Field ℤ (Lie N)} (hA : GrowsPoly A) (n : ℕ) :
    Summable (Function.uncurry fun (fs : Fin n → Link ℤ) (j : κ) =>
      dirDeriv (fun B => F j B * G j B) 0 fs fun i => A (fs i)) := by
  obtain ⟨c, C, δ, hc, hC, hδ, h⟩ := hU n
  have h0 := small_zero (N := N) δ hδ.le
  obtain ⟨K, a, ha, hK, hKb⟩ := exp_ptDiam_prod_le (half_pos hc) x₀ hA n
  have hs := summable_comp_fiber pos hM _ (fun x => (Real.exp_pos _).le)
    (summable_exp_pdist (half_pos hc) x₀)
  have hp := Summable.mul_of_nonneg (summable_prod_wexp ha n) hs
    (fun gs => Finset.prod_nonneg fun j _ => (wexp_pos a _).le) (fun x => (Real.exp_pos _).le)
  refine Summable.of_norm_bounded (hp.mul_left (2 ^ n * C ^ 2 * K)) fun x => ?_
  obtain ⟨fs, j⟩ := x
  rw [Real.norm_eq_abs]
  refine (dirDeriv_mul_bound hc.le (fun k hk => (h k hk 0 h0 j).1)
    (fun k hk => (h k hk 0 h0 j).2) fs _).trans ?_
  have hE : Real.exp (-(c / 2 * (ptDiam (Fin.append ![x₀, x₁] fun i => (fs i).1) : ℝ))) ≤
      Real.exp (-(c / 2 * (ptDiam (Fin.append ![x₀] fun i => (fs i).1) : ℝ))) := by
    have : (ptDiam (Fin.append ![x₀] fun i => (fs i).1) : ℝ) ≤
        ptDiam (Fin.append ![x₀, x₁] fun i => (fs i).1) := by
      exact_mod_cast ptDiam_anchor_mono _ _ (anchor_drop x₀ x₁) fun i => (fs i).1
    gcongr
  have hk := hKb fs
  have hP : 0 ≤ ∏ i, ‖A (fs i)‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have he : 0 ≤ Real.exp (-(c / 2 * (pdist x₀ (pos j) : ℝ))) := (Real.exp_pos _).le
  calc 2 ^ n * (C ^ 2 * Real.exp (-(c / 2 * (pdist x₀ (pos j) : ℝ))) *
        Real.exp (-(c / 2 * (ptDiam (Fin.append ![x₀, x₁] fun i => (fs i).1) : ℝ))) *
        ∏ i, ‖A (fs i)‖)
      ≤ 2 ^ n * C ^ 2 * Real.exp (-(c / 2 * (pdist x₀ (pos j) : ℝ))) *
        (Real.exp (-(c / 2 * (ptDiam (Fin.append ![x₀] fun i => (fs i).1) : ℝ))) *
        ∏ i, ‖A (fs i)‖) := by
        rw [show ∀ u v w z y : ℝ, u * (v * w * z * y) = u * v * w * (z * y) by intros; ring]
        gcongr
    _ ≤ 2 ^ n * C ^ 2 * Real.exp (-(c / 2 * (pdist x₀ (pos j) : ℝ))) *
        (K * ∏ i, wexp a (fs i)) := by gcongr
    _ = _ := by ring

theorem partC_insert_eq {A : Field ℤ (Lie N)} (hA : GrowsPoly A) (n : ℕ) :
    taylorInsert (fun B => ∑' j, F j B * G j B) A n =
      ∑' j, ∑ k ∈ Finset.range (n + 1), taylorInsert (F j) A k * taylorInsert (G j) A (n - k) := by
  obtain ⟨c, C, δ, hc, hC, hδ, h⟩ := hU n
  have e1 : ∀ j, ∑ k ∈ Finset.range (n + 1), taylorInsert (F j) A k * taylorInsert (G j) A (n - k) =
      (n.factorial : ℝ)⁻¹ * ∑' fs : Fin n → Link ℤ,
        dirDeriv (fun B => F j B * G j B) 0 fs fun i => A (fs i) := fun j =>
    (taylorInsert_mul_of_decay (hasDecay_of_unif hU j).1 (hasDecay_of_unif hU j).2 hA n).symm
  rw [tsum_congr e1, tsum_mul_left, (partC_double_summable hM hU hA n).tsum_comm]
  show (n.factorial : ℝ)⁻¹ * ∑' fs : Fin n → Link ℤ,
    dirDeriv (fun B => ∑' j, F j B * G j B) 0 fs (fun i => A (fs i)) = _
  congr 1
  exact tsum_congr fun fs => (dirDeriv_tsum hM hc hC hδ h fs _).2

end

theorem partC : TaylorRules.PartC N := by
  intro κ _ pos ⟨M, hM⟩ F G x₀ x₁ hyp
  have hU := unif_hyp hyp
  exact ⟨partC_summable hM hU, partC_coeff hM hU, fun A hA n =>
    ⟨partC_insert_summable hM hU hA n, partC_insert_eq hM hU hA n⟩⟩

end YMFlow.M2.Proofs.TaylorRules
