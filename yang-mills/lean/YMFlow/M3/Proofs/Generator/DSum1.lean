module

public import YMFlow.M3.Proofs.Generator.DSum

/-!
# l.generator, helper: the sum of a dyadic family of the order one

For a dyadic family `P` of the order `1` the sum over the scales of `P_l(x) - P_l(0) - P_l'(0)x` converges, and it is
a family of symbols of the order `1` with one more logarithm.
-/

@[expose] public section

noncomputable section

open scoped ContDiff Topology

namespace YMFlow.M3.Proofs.Generator

open YMFlow

/-- A series of smooth functions whose derivatives are bounded by a summable sequence times a quadratic weight. -/
theorem tsum_quad {T : ℕ → (Dir → ℝ) → ℝ} (hT : ∀ l, ContDiff ℝ ∞ (T l)) {u : ℕ → ℝ} (hu : Summable u)
    {K : ℕ → ℝ} (hb : ∀ q l x, ‖iteratedFDeriv ℝ q (T l) x‖ ≤ K q * (1 + ‖x‖) ^ 2 * u l) (hu0 : ∀ l, 0 ≤ u l)
    (hK : ∀ q, 0 ≤ K q) :
    ContDiff ℝ ∞ (fun x => ∑' l, T l x) ∧ ∀ (q : ℕ) x, iteratedFDeriv ℝ q (fun x => ∑' l, T l x) x =
      ∑' l, iteratedFDeriv ℝ q (T l) x := by
  have key : ∀ n : ℕ, ContDiff ℝ ∞ (fun x => ∑' l, ct n x * T l x) ∧ ∀ (q : ℕ) x,
      iteratedFDeriv ℝ q (fun x => ∑' l, ct n x * T l x) x =
        ∑' l, iteratedFDeriv ℝ q (fun x => ct n x * T l x) x := by
    intro n
    have hn := one_le_two_pow' n
    let v : ℕ → ℕ → ℝ := fun q l => (∑ j ∈ Finset.range (q + 1), (q.choose j : ℝ) * Lib.Taylor.Mb j *
      (K (q - j) * (3 * 2 ^ n) ^ 2)) * u l
    have hv : ∀ q, Summable (v q) := fun q => hu.mul_left _
    have hsm : ∀ l, ContDiff ℝ ∞ (fun x => ct n x * T l x) := fun l => (contDiff_ct n).mul (hT l)
    have hle : ∀ q l x, ‖iteratedFDeriv ℝ q (fun x => ct n x * T l x) x‖ ≤ v q l := by
      intro q l x
      by_cases h : 2 * 2 ^ n < ‖x‖
      · have : (fun x => ct n x * T l x) =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with y hy
          rw [ct_zero (le_of_lt hy), zero_mul]
        have e0 : iteratedFDeriv ℝ q (fun _ : Dir → ℝ => (0 : ℝ)) x = 0 :=
          congrFun (iteratedFDeriv_fun_zero (𝕜 := ℝ) (E := Dir → ℝ) (F := ℝ) (n := q)) x
        rw [(this.iteratedFDeriv ℝ q).eq_of_nhds, e0, norm_zero]
        refine mul_nonneg (Finset.sum_nonneg fun j _ => ?_) (hu0 l)
        have := Lib.Taylor.Mb_nonneg j; have := hK (q - j); positivity
      · refine (norm_iteratedFDeriv_mul_le (contDiff_ct n) (hT l) x (by exact_mod_cast le_top)).trans ?_
        simp only [v]
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 : ‖iteratedFDeriv ℝ j (ct n) x‖ ≤ Lib.Taylor.Mb j := by
          refine (Lib.Taylor.norm_iteratedFDeriv_phi_le_Extension (by positivity) j x).trans ?_
          exact mul_le_of_le_one_right (Lib.Taylor.Mb_nonneg j) (pow_le_one₀ (by positivity)
            (inv_le_one_of_one_le₀ hn))
        have h2 : (1 + ‖x‖) ^ 2 ≤ (3 * 2 ^ n) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith [not_lt.mp h]) 2
        have h3 := Lib.Taylor.Mb_nonneg j
        have h4 := hK (q - j)
        have h5 := hu0 l
        calc _ ≤ (q.choose j : ℝ) * Lib.Taylor.Mb j * (K (q - j) * (1 + ‖x‖) ^ 2 * u l) := by
              gcongr; exact hb _ _ _
          _ ≤ (q.choose j : ℝ) * Lib.Taylor.Mb j * (K (q - j) * (3 * 2 ^ n) ^ 2 * u l) := by gcongr
          _ = _ := by ring
    exact ⟨contDiff_tsum (N := ⊤) hsm (fun q _ => hv q) fun q l x _ => hle q l x, fun q x =>
      iteratedFDeriv_tsum_apply (N := ⊤) hsm (fun q _ => hv q) (fun q l x _ => hle q l x)
        (by exact_mod_cast le_top) x⟩
  have hex : ∀ x : Dir → ℝ, ∃ n : ℕ, ‖x‖ < 2 ^ n := fun x => pow_unbounded_of_one_lt _ one_lt_two
  have hev : ∀ (n : ℕ) (x : Dir → ℝ), ‖x‖ < 2 ^ n → ∀ᶠ y in 𝓝 x, ct n y = 1 := fun n x hx => by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
    exact ct_one (le_of_lt hy)
  have hsum : ∀ (n : ℕ) (x : Dir → ℝ), ‖x‖ < 2 ^ n →
      (fun x => ∑' l, T l x) =ᶠ[𝓝 x] fun x => ∑' l, ct n x * T l x := fun n x hx => by
    filter_upwards [hev n x hx] with y hy
    simp only [hy, one_mul]
  refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, fun q x => ?_⟩
  · obtain ⟨n, hn⟩ := hex x
    exact ((key n).1.contDiffAt).congr_of_eventuallyEq (hsum n x hn)
  · obtain ⟨n, hn⟩ := hex x
    rw [((hsum n x hn).iteratedFDeriv ℝ q).eq_of_nhds, (key n).2]
    refine tsum_congr fun l => ?_
    have : (fun x => ct n x * T l x) =ᶠ[𝓝 x] T l := by
      filter_upwards [hev n x hn] with y hy
      rw [hy, one_mul]
    exact (this.iteratedFDeriv ℝ q).eq_of_nhds

/-- The affine Taylor polynomial at the origin. -/
def ta (g : (Dir → ℝ) → ℝ) (x : Dir → ℝ) : ℝ := g 0 + fderiv ℝ g 0 x

section taylor

variable {g : (Dir → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) {B₂ : ℝ} (hB : ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ B₂)

include hg

theorem fderiv_sub_ta (x : Dir → ℝ) : fderiv ℝ (fun x => g x - ta g x) x = fderiv ℝ g x - fderiv ℝ g 0 := by
  have h1 : DifferentiableAt ℝ g x := (hg.differentiable (by simp)).differentiableAt
  have h2 : HasFDerivAt (ta g) (fderiv ℝ g 0) x := (fderiv ℝ g 0).hasFDerivAt.const_add (g 0)
  exact (h1.hasFDerivAt.sub h2).fderiv

theorem contDiff_sub_ta : ContDiff ℝ ∞ (fun x => g x - ta g x) :=
  hg.sub (contDiff_const.add (fderiv ℝ g 0).contDiff)

include hB

theorem fderiv_lip (x : Dir → ℝ) : ‖fderiv ℝ g x - fderiv ℝ g 0‖ ≤ B₂ * ‖x‖ := by
  have hd : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ g) (s := Set.univ) (C := B₂)
    (fun z _ => hd z) (fun z _ => ?_) convex_univ (Set.mem_univ 0) (Set.mem_univ x)
  · rwa [sub_zero] at this
  · rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact hB z

theorem abs_sub_ta_le (hB0 : 0 ≤ B₂) (x : Dir → ℝ) : |g x - ta g x| ≤ B₂ * ‖x‖ ^ 2 := by
  have := Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := g) (φ := fderiv ℝ g 0)
    (s := Metric.closedBall 0 ‖x‖) (C := B₂ * ‖x‖) (fun z _ => (hg.differentiable (by simp)) z)
    (fun z hz => ?_) (convex_closedBall _ _) (Metric.mem_closedBall_self (norm_nonneg x))
    (show x ∈ _ by simp)
  · rw [sub_zero, Real.norm_eq_abs] at this
    unfold ta
    rw [← sub_sub]
    exact this.trans (le_of_eq (by ring))
  · refine (fderiv_lip hg hB z).trans (mul_le_mul_of_nonneg_left ?_ hB0)
    simpa using hz

omit hB in
theorem iter_sub_ta (q : ℕ) (x : Dir → ℝ) : ‖iteratedFDeriv ℝ (q + 2) (fun x => g x - ta g x) x‖ =
    ‖iteratedFDeriv ℝ (q + 2) g x‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n := q + 1), ← norm_iteratedFDeriv_fderiv (n := q + 1) (f := g)]
  have e1 : fderiv ℝ (fun x => g x - ta g x) = fun x => fderiv ℝ g x - fderiv ℝ g 0 :=
    funext fun x => fderiv_sub_ta hg x
  have hd : ContDiff ℝ ((q + 1 : ℕ) : WithTop ℕ∞) (fderiv ℝ g) := hg.fderiv_right (by exact_mod_cast le_top)
  rw [e1, fun_iteratedFDeriv_sub_apply hd.contDiffAt contDiffAt_const,
    iteratedFDeriv_const_of_ne (Nat.succ_ne_zero q), Pi.zero_apply, sub_zero]

end taylor

/-- The number of the scales below the radius `t`. -/
theorem count_scales {ℓ t : ℝ} (hℓ : 1 / 2 ≤ ℓ) (ht : 1 ≤ t) :
    (Summable fun l : ℕ => if t ≤ 5 * 2 ^ l then (0 : ℝ) else 1) ∧
      ∑' l : ℕ, (if t ≤ 5 * 2 ^ l then (0 : ℝ) else 1) ≤ 2 * Lg ℓ t := by
  have hL := one_le_Lg hℓ (by linarith : 0 ≤ t)
  have h0 : ∀ l ∉ Finset.range ⌊2 * Lg ℓ t⌋₊, (if t ≤ 5 * 2 ^ l then (0 : ℝ) else 1) = 0 := by
    intro l hl
    refine if_pos (not_lt.mp fun h => hl ?_)
    rw [Finset.mem_range, ← Nat.succ_le_iff, Nat.le_floor_iff (by linarith)]
    have h1 := level_le hℓ l
    have h2 : Lg ℓ (2 ^ l) ≤ Lg ℓ t := Lg_mono (two_pow_pos' l).le (by linarith [two_pow_pos' l])
    push_cast; linarith
  refine ⟨summable_of_ne_finset_zero h0, ?_⟩
  rw [tsum_eq_sum h0]
  refine (Finset.sum_le_card_nsmul _ _ 1 fun l _ => by split_ifs <;> norm_num).trans ?_
  rw [Finset.card_range, nsmul_eq_mul, mul_one]
  exact Nat.floor_le (by linarith)

variable {ι : Type} {ℓ : ι → ℝ} {c : ℕ} {P : ι × ℕ → (Dir → ℝ) → ℝ}

/-- The corrected pieces. -/
def tp1 (P : ι × ℕ → (Dir → ℝ) → ℝ) (i : ι) (l : ℕ) (x : Dir → ℝ) : ℝ := P (i, l) x - ta (P (i, l)) x

theorem rpow_sub_two (l : ℕ) (q : ℕ) (hq : 2 ≤ q) : ((2 : ℝ) ^ l) ^ ((1 : ℝ) - q) ≤ ((2 : ℝ) ^ l)⁻¹ := by
  rw [← Real.rpow_neg_one]
  refine Real.rpow_le_rpow_of_exponent_le (one_le_two_pow' l) ?_
  have : (2 : ℝ) ≤ q := by exact_mod_cast hq
  linarith

/-- The crude bound of the corrected pieces: summable in the scale, quadratic in `x`. -/
theorem Dy.tp1_quad (hℓ : ∀ i, 1 / 2 ≤ ℓ i) (h : Dy ℓ 1 c P) : ∃ K : ℕ → ℝ, (∀ q, 0 ≤ K q) ∧ ∀ i q l x,
    ‖iteratedFDeriv ℝ q (tp1 P i l) x‖ ≤
      K q * (1 + ‖x‖) ^ 2 * (((2 : ℝ) ^ l)⁻¹ * Lg (ℓ i) (2 ^ l) ^ c) := by
  choose K hK hb using h.size
  have e2 : ∀ l : ℕ, ((2 : ℝ) ^ l) ^ ((1 : ℝ) - (2 : ℕ)) = ((2 : ℝ) ^ l)⁻¹ := fun l => by
    rw [← Real.rpow_neg_one]; congr 1; norm_num
  refine ⟨fun q => K q + K 2, fun q => add_nonneg (hK q) (hK 2), fun i q l x => ?_⟩
  have hl := two_pow_pos' l
  have hL := one_le_Lg (hℓ i) hl.le
  have hx := norm_nonneg x
  have hB : ∀ y, ‖iteratedFDeriv ℝ 2 (P (i, l)) y‖ ≤ K 2 * (((2 : ℝ) ^ l)⁻¹ * Lg (ℓ i) (2 ^ l) ^ c) := fun y =>
    (hb 2 i l y).trans (le_of_eq (by rw [e2]; ring))
  have hB0 : 0 ≤ ((2 : ℝ) ^ l)⁻¹ * Lg (ℓ i) (2 ^ l) ^ c := by positivity
  have hKq := hK q; have hK2 := hK 2
  set u := ((2 : ℝ) ^ l)⁻¹ * Lg (ℓ i) (2 ^ l) ^ c with hu
  have f0 : K 2 * u * (1 + ‖x‖) ^ 2 ≤ (K q + K 2) * (1 + ‖x‖) ^ 2 * u := by
    have := mul_nonneg hKq (mul_nonneg hB0 (sq_nonneg (1 + ‖x‖)))
    linarith [this, (by ring : (K q + K 2) * (1 + ‖x‖) ^ 2 * u =
      K q * (u * (1 + ‖x‖) ^ 2) + K 2 * u * (1 + ‖x‖) ^ 2)]
  rcases q with _ | _ | q
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    refine (abs_sub_ta_le (h.smooth _) hB (by positivity) x).trans (le_trans ?_ f0)
    gcongr; linarith
  · rw [norm_iteratedFDeriv_one, show tp1 P i l = fun x => P (i, l) x - ta (P (i, l)) x from rfl,
      fderiv_sub_ta (h.smooth _)]
    refine (fderiv_lip (h.smooth _) hB x).trans (le_trans ?_ f0)
    have : ‖x‖ ≤ (1 + ‖x‖) ^ 2 := by nlinarith
    gcongr
  · rw [show tp1 P i l = fun x => P (i, l) x - ta (P (i, l)) x from rfl, iter_sub_ta (h.smooth _)]
    refine (hb (q + 2) i l x).trans ?_
    have h1 := rpow_sub_two l (q + 2) (by omega)
    have h2 : (1 : ℝ) ≤ (1 + ‖x‖) ^ 2 := one_le_pow₀ (by linarith)
    calc _ ≤ K (q + 2) * ((2 : ℝ) ^ l)⁻¹ * Lg (ℓ i) (2 ^ l) ^ c := by gcongr
      _ = K (q + 2) * 1 * u := by rw [hu]; ring
      _ ≤ (K (q + 2) + K 2) * (1 + ‖x‖) ^ 2 * u := by gcongr; linarith

/-- The fine bound of the corrected pieces: the scales above and below `‖x‖`. -/
theorem Dy.tp1_fine (hℓ : ∀ i, 1 / 2 ≤ ℓ i) (h : Dy ℓ 1 c P) : ∃ K : ℕ → ℝ, (∀ q, 0 ≤ K q) ∧ ∀ i q l x,
    ‖iteratedFDeriv ℝ q (tp1 P i l) x‖ ≤ K q * (
      (if q < 2 then (1 + ‖x‖) ^ (2 - q) * gt (-1) c (ℓ i) (1 + ‖x‖) l else gt (1 - q) c (ℓ i) (1 + ‖x‖) l) +
      (1 + ‖x‖) ^ ((1 : ℝ) - q) * Lg (ℓ i) (1 + ‖x‖) ^ c * (if 1 + ‖x‖ ≤ 5 * 2 ^ l then (0 : ℝ) else 1)) := by
  choose K hK hb using h.size
  choose K' hK' hb' using fun q => h.le_gt hℓ q
  have e2 : ∀ l : ℕ, ((2 : ℝ) ^ l) ^ ((1 : ℝ) - (2 : ℕ)) = ((2 : ℝ) ^ l)⁻¹ := fun l => by
    rw [← Real.rpow_neg_one]; congr 1; norm_num
  refine ⟨fun q => K 0 + K 1 + K 2 + K' q, fun q => by have := hK 0; have := hK 1; have := hK 2; have := hK' q
                                                       positivity, fun i q l x => ?_⟩
  have hl := two_pow_pos' l
  have hL := one_le_Lg (hℓ i) hl.le
  have hx := norm_nonneg x
  have hLx := one_le_Lg (hℓ i) (by positivity : 0 ≤ 1 + ‖x‖)
  have k0 := hK 0; have k1 := hK 1; have k2 := hK 2; have kq := hK' q
  have hg0 : ∀ s, 0 ≤ gt s c (ℓ i) (1 + ‖x‖) l := fun s => gt_nonneg (hℓ i) l
  have hB : ∀ y, ‖iteratedFDeriv ℝ 2 (P (i, l)) y‖ ≤ K 2 * (((2 : ℝ) ^ l)⁻¹ * Lg (ℓ i) (2 ^ l) ^ c) := fun y =>
    (hb 2 i l y).trans (le_of_eq (by rw [e2]; ring))
  by_cases hq : q < 2
  swap
  · obtain ⟨q, rfl⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
    rw [if_neg hq, show tp1 P i l = fun x => P (i, l) x - ta (P (i, l)) x from rfl, iter_sub_ta (h.smooth _)]
    refine (hb' (q + 2) i l x).trans ?_
    refine mul_le_mul (by linarith) (le_add_of_nonneg_right ?_) (hg0 _) (by positivity)
    split_ifs <;> positivity
  rw [if_pos hq]
  by_cases hxl : 1 + ‖x‖ ≤ 5 * 2 ^ l
  · rw [if_pos hxl, mul_zero, add_zero, gt, if_pos hxl, Real.rpow_neg_one]
    interval_cases q
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      refine (abs_sub_ta_le (h.smooth _) hB (by positivity) x).trans ?_
      have a1 : ‖x‖ ^ 2 ≤ (1 + ‖x‖) ^ 2 := pow_le_pow_left₀ hx (by linarith) 2
      have a2 : K 2 ≤ K 0 + K 1 + K 2 + K' 0 := by linarith
      calc _ ≤ (K 0 + K 1 + K 2 + K' 0) * (((2 : ℝ) ^ l)⁻¹ * Lg (ℓ i) (2 ^ l) ^ c) * (1 + ‖x‖) ^ 2 := by gcongr
        _ = _ := by rw [show 2 - 0 = 2 from rfl]; ring
    · rw [norm_iteratedFDeriv_one, show tp1 P i l = fun x => P (i, l) x - ta (P (i, l)) x from rfl,
        fderiv_sub_ta (h.smooth _)]
      refine (fderiv_lip (h.smooth _) hB x).trans ?_
      have a1 : ‖x‖ ≤ 1 + ‖x‖ := by linarith
      have a2 : K 2 ≤ K 0 + K 1 + K 2 + K' 1 := by linarith
      calc _ ≤ (K 0 + K 1 + K 2 + K' 1) * (((2 : ℝ) ^ l)⁻¹ * Lg (ℓ i) (2 ^ l) ^ c) * (1 + ‖x‖) := by gcongr
        _ = _ := by rw [show 2 - 1 = 1 from rfl, pow_one]; ring
  · rw [if_neg hxl, gt, if_neg hxl, mul_zero, zero_add, mul_one]
    have hxl' := not_le.mp hxl
    have hx' : 4 * 2 ^ l < ‖x‖ := by linarith [one_le_two_pow' l]
    have hev : P (i, l) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx'] with y hy
      exact h.supp i l y (le_of_lt hy)
    have hLl : Lg (ℓ i) (2 ^ l) ^ c ≤ Lg (ℓ i) (1 + ‖x‖) ^ c :=
      pow_le_pow_left₀ (by linarith) (Lg_mono hl.le (by linarith)) c
    have n0 : |P (i, l) 0| ≤ K 0 * (1 + ‖x‖) * Lg (ℓ i) (1 + ‖x‖) ^ c := by
      have := hb 0 i l 0
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero, Real.rpow_one] at this
      refine this.trans ?_
      gcongr; linarith
    have n1 : ‖fderiv ℝ (P (i, l)) 0‖ ≤ K 1 * Lg (ℓ i) (1 + ‖x‖) ^ c := by
      have := hb 1 i l 0
      rw [norm_iteratedFDeriv_one, Nat.cast_one, sub_self, Real.rpow_zero, mul_one] at this
      exact this.trans (mul_le_mul_of_nonneg_left hLl k1)
    set Λ := Lg (ℓ i) (1 + ‖x‖) ^ c with hΛ
    have hΛ0 : 0 ≤ Λ := by positivity
    interval_cases q
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, tp1, h.supp i l x hx'.le, zero_sub, abs_neg, ta,
        Nat.cast_zero, sub_zero, Real.rpow_one]
      have n2 := (fderiv ℝ (P (i, l)) 0).le_opNorm x
      rw [Real.norm_eq_abs] at n2
      have n3 : ‖fderiv ℝ (P (i, l)) 0‖ * ‖x‖ ≤ K 1 * Λ * (1 + ‖x‖) :=
        mul_le_mul n1 (by linarith) hx (by positivity)
      calc _ ≤ K 0 * (1 + ‖x‖) * Λ + K 1 * Λ * (1 + ‖x‖) := (abs_add_le _ _).trans (add_le_add n0 (n2.trans n3))
        _ = (K 0 + K 1) * ((1 + ‖x‖) * Λ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · rw [norm_iteratedFDeriv_one, show tp1 P i l = fun x => P (i, l) x - ta (P (i, l)) x from rfl,
        fderiv_sub_ta (h.smooth _), hev.fderiv_eq, fderiv_const_apply, zero_sub, norm_neg, Nat.cast_one, sub_self,
        Real.rpow_zero, one_mul]
      exact n1.trans (mul_le_mul_of_nonneg_right (by linarith) hΛ0)

/-- **The sum of a dyadic family of the order one**, after the subtraction of the affine polynomials. -/
theorem Dy.sum_one (hℓ : ∀ i, 1 / 2 ≤ ℓ i) (h : Dy ℓ 1 c P) :
    Sym ℓ 1 (c + 1) (fun i x => ∑' l, tp1 P i l x) ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ i x, (Summable fun l => |tp1 P i l x|) ∧
      ∑' l, |tp1 P i l x| ≤ K * (1 + ‖x‖) ^ (1 : ℝ) * Lg (ℓ i) (1 + ‖x‖) ^ (c + 1) := by
  obtain ⟨K₁, hK₁, hq1⟩ := h.tp1_quad hℓ
  obtain ⟨K, hK, hb⟩ := h.tp1_fine hℓ
  obtain ⟨G, hG, hg⟩ := geo_le (show (-1 : ℝ) < 0 by norm_num) c
  have hG' : ∀ q : ℕ, ∃ G' : ℝ, 0 ≤ G' ∧ ∀ ℓ t : ℝ, 1 / 2 ≤ ℓ → 1 ≤ t → 2 ≤ q →
      Summable (gt (1 - q) c ℓ t) ∧ ∑' l, gt (1 - q) c ℓ t l ≤ G' * t ^ ((1 : ℝ) - q) * Lg ℓ t ^ c := fun q => by
    by_cases hq : 2 ≤ q
    · obtain ⟨G', h1, h2⟩ := geo_le (show (1 : ℝ) - q < 0 by
        have : (2 : ℝ) ≤ q := by exact_mod_cast hq
        linarith) c
      exact ⟨G', h1, fun ℓ t a b _ => h2 ℓ t a b⟩
    · exact ⟨0, le_rfl, fun ℓ t _ _ h => absurd h hq⟩
  choose G' hG'0 hg' using hG'
  have hsmooth : ∀ i l, ContDiff ℝ ∞ (tp1 P i l) := fun i l => contDiff_sub_ta (h.smooth (i, l))
  have hu : ∀ i, Summable fun l : ℕ => ((2 : ℝ) ^ l)⁻¹ * Lg (ℓ i) (2 ^ l) ^ c := fun i => by
    refine ((hg (ℓ i) 1 (hℓ i) le_rfl).1).congr fun l => ?_
    rw [gt, if_pos (by linarith [one_le_two_pow' l]), Real.rpow_neg_one]
  have hquad := fun i => tsum_quad (hsmooth i) (hu i) (hq1 i)
    (fun l => by have := one_le_Lg (hℓ i) (two_pow_pos' l).le; positivity) hK₁
  -- the sum of the fine bounds
  have hst : ∀ i q x, (Summable fun l => ‖iteratedFDeriv ℝ q (tp1 P i l) x‖) ∧
      ∑' l, ‖iteratedFDeriv ℝ q (tp1 P i l) x‖ ≤
        K q * (G + G' q + 2) * (1 + ‖x‖) ^ ((1 : ℝ) - q) * Lg (ℓ i) (1 + ‖x‖) ^ (c + 1) := fun i q x => by
    have ht : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    have ht0 : 0 < 1 + ‖x‖ := by linarith
    have hL := one_le_Lg (hℓ i) ht0.le
    obtain ⟨b1, b2⟩ := count_scales (hℓ i) ht
    have hA : ∃ A : ℝ, A ≤ (G + G' q) * (1 + ‖x‖) ^ ((1 : ℝ) - q) * Lg (ℓ i) (1 + ‖x‖) ^ c ∧
        ∃ f : ℕ → ℝ, f = (fun l => if q < 2 then (1 + ‖x‖) ^ (2 - q) * gt (-1) c (ℓ i) (1 + ‖x‖) l
          else gt (1 - q) c (ℓ i) (1 + ‖x‖) l) ∧ Summable f ∧ ∑' l, f l = A := by
      by_cases hq : q < 2
      · obtain ⟨a1, a2⟩ := hg (ℓ i) (1 + ‖x‖) (hℓ i) ht
        refine ⟨_, ?_, _, rfl, ?_, rfl⟩
        · simp only [if_pos hq]
          rw [tsum_mul_left]
          have e1 : (1 + ‖x‖) ^ (2 - q) * (1 + ‖x‖) ^ (-1 : ℝ) = (1 + ‖x‖) ^ ((1 : ℝ) - q) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add ht0, Nat.cast_sub hq.le]; congr 1; push_cast; ring
          calc _ ≤ (1 + ‖x‖) ^ (2 - q) * (G * (1 + ‖x‖) ^ (-1 : ℝ) * Lg (ℓ i) (1 + ‖x‖) ^ c) :=
                mul_le_mul_of_nonneg_left a2 (by positivity)
            _ = G * ((1 + ‖x‖) ^ (2 - q) * (1 + ‖x‖) ^ (-1 : ℝ)) * Lg (ℓ i) (1 + ‖x‖) ^ c := by ring
            _ ≤ _ := by rw [e1]; have := hG'0 q; gcongr; linarith
        · simp only [if_pos hq]; exact a1.mul_left _
      · obtain ⟨a1, a2⟩ := hg' q (ℓ i) (1 + ‖x‖) (hℓ i) ht (by omega)
        refine ⟨_, ?_, _, rfl, ?_, rfl⟩
        · simp only [if_neg hq]
          refine a2.trans ?_
          have := hG'0 q; gcongr; linarith
        · simp only [if_neg hq]; exact a1
    obtain ⟨A, hA1, f, hf, hfs, hft⟩ := hA
    have hle : ∀ l, ‖iteratedFDeriv ℝ q (tp1 P i l) x‖ ≤ K q * (f l + (1 + ‖x‖) ^ ((1 : ℝ) - q) *
        Lg (ℓ i) (1 + ‖x‖) ^ c * (if 1 + ‖x‖ ≤ 5 * 2 ^ l then (0 : ℝ) else 1)) := fun l => by
      rw [hf]; exact hb i q l x
    have hsS := (hfs.add (b1.mul_left ((1 + ‖x‖) ^ ((1 : ℝ) - q) * Lg (ℓ i) (1 + ‖x‖) ^ c))).mul_left (K q)
    have hs := Summable.of_nonneg_of_le (fun l => norm_nonneg _) hle hsS
    refine ⟨hs, (hs.tsum_le_tsum hle hsS).trans ?_⟩
    rw [tsum_mul_left, hfs.tsum_add (b1.mul_left _), tsum_mul_left, hft, mul_assoc (K q), mul_assoc (K q)]
    refine mul_le_mul_of_nonneg_left ?_ (hK q)
    have hc1 : Lg (ℓ i) (1 + ‖x‖) ^ c ≤ Lg (ℓ i) (1 + ‖x‖) ^ (c + 1) := pow_le_pow_right₀ hL (by omega)
    have := hG'0 q
    calc _ ≤ (G + G' q) * (1 + ‖x‖) ^ ((1 : ℝ) - q) * Lg (ℓ i) (1 + ‖x‖) ^ (c + 1) +
          (1 + ‖x‖) ^ ((1 : ℝ) - q) * Lg (ℓ i) (1 + ‖x‖) ^ c * (2 * Lg (ℓ i) (1 + ‖x‖)) := by
          refine add_le_add (hA1.trans ?_) (mul_le_mul_of_nonneg_left b2 (by positivity))
          gcongr
      _ = _ := by rw [pow_succ]; ring
  refine ⟨⟨fun i => (hquad i).1, fun q => K q * (G + G' q + 2) * 2 ^ (c + 1),
    fun q => by have := hK q; have := hG'0 q; positivity, fun i q x => ?_⟩,
    K 0 * (G + G' 0 + 2), by have := hK 0; have := hG'0 0; positivity, fun i x => ?_⟩
  · rw [(hquad i).2]
    obtain ⟨a1, a2⟩ := hst i q x
    refine (norm_tsum_le_tsum_norm a1).trans (a2.trans ?_)
    have b1 := Lg_one_add_le (hℓ i) (norm_nonneg x)
    have b5 : 0 ≤ Lg (ℓ i) (1 + ‖x‖) := le_trans zero_le_one (one_le_Lg (hℓ i) (by positivity))
    have := hK q; have := hG'0 q
    calc _ ≤ K q * (G + G' q + 2) * (1 + ‖x‖) ^ ((1 : ℝ) - q) * (2 * Lg (ℓ i) ‖x‖) ^ (c + 1) := by gcongr
      _ = _ := by rw [mul_pow]; ring
  · have a := hst i 0 x
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero] using a

end YMFlow.M3.Proofs.Generator
