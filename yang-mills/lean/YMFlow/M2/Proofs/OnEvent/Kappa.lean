module

public import YMFlow.M2.Proofs.OnEvent.Formal

/-!
# OnEvent: the derivatives of `-log` in terms of moments (09:336-343)

`kapL [b_l, …, b_1] M` is `∂_{b_l}⋯∂_{b_1}(-log)` of a moment function, in terms of the moments `M` of the sublists,
for `l = 1, 2, 3`; `linK` is its linearisation. Bounds of the differences, and the truncated evaluation
`evn s n f = Σ_{k ≤ n} s^k f_k` of power series.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open Finset

section Kap

variable {ι R : Type*} [CommRing R]

/-- The derivative of `-log` in terms of the moments. -/
def kapL : List ι → (List ι → R) → R
  | [a], M => -M [a]
  | [b, a], M => -M [b, a] + M [a] * M [b]
  | [c, b, a], M => -M [c, b, a] + M [b, a] * M [c] + M [c, a] * M [b] + M [c, b] * M [a] -
      2 * (M [a] * M [b] * M [c])
  | _, _ => 0

/-- The linearisation of `kapL` at `G`, in the direction `D`. -/
def linK : List ι → (List ι → R) → (List ι → R) → R
  | [a], _, D => -D [a]
  | [b, a], G, D => -D [b, a] + D [a] * G [b] + G [a] * D [b]
  | [c, b, a], G, D => -D [c, b, a] + (D [b, a] * G [c] + G [b, a] * D [c]) +
      (D [c, a] * G [b] + G [c, a] * D [b]) + (D [c, b] * G [a] + G [c, b] * D [a]) -
      2 * (D [a] * G [b] * G [c] + G [a] * D [b] * G [c] + G [a] * G [b] * D [c])
  | _, _, _ => 0

theorem map_kapL {S : Type*} [CommRing S] (φ : R →+* S) (L : List ι) (M : List ι → R) :
    φ (kapL L M) = kapL L fun L' => φ (M L') := by
  match L with
  | [] => simp [kapL]
  | [a] => simp [kapL]
  | [b, a] => simp [kapL]
  | [c, b, a] => simp [kapL, map_ofNat]
  | _ :: _ :: _ :: _ :: _ => simp [kapL]

end Kap

section Real

variable {ι : Type*}

private theorem ab {a b A D : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ D) : |a * b| ≤ A * D := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private theorem two_diff {a a' b b' P δ : ℝ} (ha' : |a'| ≤ P) (hb : |b| ≤ P) (h1 : |a - a'| ≤ δ)
    (h2 : |b - b'| ≤ δ) : |a * b - a' * b'| ≤ 2 * P * δ := by
  have h3 := ab h1 hb
  have h4 := ab ha' h2
  calc |a * b - a' * b'| = |(a - a') * b + a' * (b - b')| := by ring_nf
    _ ≤ δ * P + P * δ := (abs_add_le _ _).trans (add_le_add h3 h4)
    _ = _ := by ring

private theorem three_diff {a a' b b' c c' P δ : ℝ} (ha' : |a'| ≤ P) (hb : |b| ≤ P)
    (hb' : |b'| ≤ P) (hc : |c| ≤ P) (h1 : |a - a'| ≤ δ) (h2 : |b - b'| ≤ δ) (h3 : |c - c'| ≤ δ) :
    |a * b * c - a' * b' * c'| ≤ 3 * P ^ 2 * δ := by
  have h4 := ab (two_diff ha' hb h1 h2) hc
  have h5 := ab (ab ha' hb') h3
  calc |a * b * c - a' * b' * c'| = |(a * b - a' * b') * c + a' * b' * (c - c')| := by ring_nf
    _ ≤ 2 * P * δ * P + P * P * δ := (abs_add_le _ _).trans (add_le_add h4 h5)
    _ = _ := by ring

/-- `kapL` is Lipschitz on bounded moments. -/
theorem abs_kapL_sub_le (L : List ι) {M M' : List ι → ℝ} {P δ : ℝ} (hP : 1 ≤ P)
    (h : ∀ L', L'.Sublist L → |M L'| ≤ P) (h' : ∀ L', L'.Sublist L → |M' L'| ≤ P)
    (hd : ∀ L', L'.Sublist L → |M L' - M' L'| ≤ δ) :
    |kapL L M - kapL L M'| ≤ 13 * P ^ 2 * δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hd L (List.Sublist.refl L))
  have hP2 : δ ≤ P ^ 2 * δ := le_mul_of_one_le_left hδ (one_le_pow₀ hP)
  have hP1 : P * δ ≤ P ^ 2 * δ := mul_le_mul_of_nonneg_right (by nlinarith) hδ
  have h0 : 0 ≤ P ^ 2 * δ := by positivity
  match L with
  | [] => simp only [kapL, sub_self, abs_zero]; linarith
  | [a] =>
    have := hd [a] (by simp)
    simp only [kapL]
    rw [neg_sub_neg, abs_sub_comm]; linarith
  | [b, a] =>
    have h1 := hd [b, a] (by simp)
    have h2 := two_diff (h' [a] (by simp)) (h [b] (by simp)) (hd [a] (by simp)) (hd [b] (by simp))
    simp only [kapL]
    rw [show -M [b, a] + M [a] * M [b] - (-M' [b, a] + M' [a] * M' [b]) =
      -(M [b, a] - M' [b, a]) + (M [a] * M [b] - M' [a] * M' [b]) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]; linarith
  | [c, b, a] =>
    have s3 : ([c, b, a] : List ι).Sublist [c, b, a] := List.Sublist.refl _
    have s2 : ([b, a] : List ι).Sublist [c, b, a] := by simp
    have s1 : ([c, a] : List ι).Sublist [c, b, a] := by simp
    have s0 : ([c, b] : List ι).Sublist [c, b, a] := by simp
    have ta : ([a] : List ι).Sublist [c, b, a] := by simp
    have tb : ([b] : List ι).Sublist [c, b, a] := by simp
    have tc : ([c] : List ι).Sublist [c, b, a] := by simp
    have h1 := abs_le.1 (hd _ s3)
    have h2 := abs_le.1 (two_diff (h' _ s2) (h _ tc) (hd _ s2) (hd _ tc))
    have h3 := abs_le.1 (two_diff (h' _ s1) (h _ tb) (hd _ s1) (hd _ tb))
    have h4 := abs_le.1 (two_diff (h' _ s0) (h _ ta) (hd _ s0) (hd _ ta))
    have h5 := abs_le.1 (three_diff (h' _ ta) (h _ tb) (h' _ tb) (h _ tc) (hd _ ta) (hd _ tb)
      (hd _ tc))
    simp only [kapL]
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
  | _ :: _ :: _ :: _ :: _ => simp only [kapL, sub_self, abs_zero]; linarith

/-- The second order remainder of `kapL`. -/
theorem abs_kapL_lin_le (L : List ι) {G D : List ι → ℝ} {P δ : ℝ} (hP : 1 ≤ P) (hδ1 : δ ≤ 1)
    (h : ∀ L', L'.Sublist L → |G L'| ≤ P) (hd : ∀ L', L'.Sublist L → |D L'| ≤ δ) :
    |kapL L (fun L' => G L' - D L') - (kapL L G - linK L G D)| ≤ 13 * P * δ ^ 2 := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hd L (List.Sublist.refl L))
  have h0 : 0 ≤ P * δ ^ 2 := by positivity
  have hq : δ ^ 2 ≤ P * δ ^ 2 := le_mul_of_one_le_left (by positivity) hP
  have hq3 : δ ^ 3 ≤ P * δ ^ 2 := by nlinarith [mul_nonneg hδ hδ]
  match L with
  | [] => simp only [kapL, linK, sub_self, abs_zero]; linarith
  | [a] =>
    simp only [kapL, linK]
    rw [show -(G [a] - D [a]) - (-G [a] - -D [a]) = 0 by ring, abs_zero]; linarith
  | [b, a] =>
    have h1 := ab (hd [a] (by simp)) (hd [b] (by simp))
    simp only [kapL, linK]
    rw [show -(G [b, a] - D [b, a]) + (G [a] - D [a]) * (G [b] - D [b]) -
      (-G [b, a] + G [a] * G [b] - (-D [b, a] + D [a] * G [b] + G [a] * D [b])) = D [a] * D [b] by ring]
    nlinarith
  | [c, b, a] =>
    have s2 : ([b, a] : List ι).Sublist [c, b, a] := by simp
    have s1 : ([c, a] : List ι).Sublist [c, b, a] := by simp
    have s0 : ([c, b] : List ι).Sublist [c, b, a] := by simp
    have ta : ([a] : List ι).Sublist [c, b, a] := by simp
    have tb : ([b] : List ι).Sublist [c, b, a] := by simp
    have tc : ([c] : List ι).Sublist [c, b, a] := by simp
    have e1 := abs_le.1 (ab (hd _ s2) (hd _ tc))
    have e2 := abs_le.1 (ab (hd _ s1) (hd _ tb))
    have e3 := abs_le.1 (ab (hd _ s0) (hd _ ta))
    have e4 := abs_le.1 (ab (ab (hd _ ta) (hd _ tb)) (h _ tc))
    have e5 := abs_le.1 (ab (ab (hd _ ta) (h _ tb)) (hd _ tc))
    have e6 := abs_le.1 (ab (ab (h _ ta) (hd _ tb)) (hd _ tc))
    have e7 := abs_le.1 (ab (ab (hd _ ta) (hd _ tb)) (hd _ tc))
    simp only [kapL, linK]
    rw [abs_le]
    constructor <;> nlinarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, e5.1, e5.2, e6.1, e6.2, e7.1, e7.2]
  | _ :: _ :: _ :: _ :: _ => simp only [kapL, linK, sub_self, abs_zero]; linarith

/-- The linearisation is Lipschitz in the point. -/
theorem abs_linK_sub_le (L : List ι) {G G' D D' : List ι → ℝ} {P δ ρ σ : ℝ} (hP : 1 ≤ P)
    (h : ∀ L', L'.Sublist L → |G L'| ≤ P) (h' : ∀ L', L'.Sublist L → |G' L'| ≤ P)
    (hd : ∀ L', L'.Sublist L → |D L'| ≤ δ) (hG : ∀ L', L'.Sublist L → |G L' - G' L'| ≤ ρ)
    (hD : ∀ L', L'.Sublist L → |D L' - D' L'| ≤ σ) :
    |linK L G D - linK L G' D'| ≤ 25 * P ^ 2 * (ρ * δ + σ) := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hd L (List.Sublist.refl L))
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans (hG L (List.Sublist.refl L))
  have hσ : 0 ≤ σ := (abs_nonneg _).trans (hD L (List.Sublist.refl L))
  have hρδ : 0 ≤ ρ * δ := mul_nonneg hρ hδ
  have hPP : P ≤ P ^ 2 := by nlinarith
  have q1 : σ ≤ P ^ 2 * σ := le_mul_of_one_le_left hσ (by linarith)
  have q2 : P * σ ≤ P ^ 2 * σ := mul_le_mul_of_nonneg_right hPP hσ
  have q3 : ρ * δ ≤ P ^ 2 * (ρ * δ) := le_mul_of_one_le_left hρδ (by linarith)
  have q4 : P * (ρ * δ) ≤ P ^ 2 * (ρ * δ) := mul_le_mul_of_nonneg_right hPP hρδ
  have q5 : 0 ≤ P ^ 2 * σ := by positivity
  have q6 : 0 ≤ P ^ 2 * (ρ * δ) := by positivity
  have two : ∀ {d d' g g' : ℝ}, |d| ≤ δ → |g'| ≤ P → |g - g'| ≤ ρ → |d - d'| ≤ σ →
      |d * g - d' * g'| ≤ P ^ 2 * (ρ * δ) + P ^ 2 * σ := by
    intro d d' g g' h1 h2 h3 h4
    calc |d * g - d' * g'| = |d * (g - g') + (d - d') * g'| := by ring_nf
      _ ≤ δ * ρ + σ * P := (abs_add_le _ _).trans (add_le_add (ab h1 h3) (ab h4 h2))
      _ ≤ _ := by linarith
  have three : ∀ {d d' g g' k k' : ℝ}, |d| ≤ δ → |g| ≤ P → |g'| ≤ P → |k'| ≤ P → |k| ≤ P → |g - g'| ≤ ρ →
      |k - k'| ≤ ρ → |d - d'| ≤ σ → |d * g * k - d' * g' * k'| ≤ 2 * (P ^ 2 * (ρ * δ)) + P ^ 2 * σ := by
    intro d d' g g' k k' h1 h2 h3 h4 h5 h6 h7 h8
    calc |d * g * k - d' * g' * k'| = |d * (g * k - g' * k') + (d - d') * (g' * k')| := by ring_nf
      _ ≤ δ * (2 * P * ρ) + σ * (P * P) :=
        (abs_add_le _ _).trans (add_le_add (ab h1 (two_diff h3 h5 h6 h7)) (ab h8 (ab h3 h4)))
      _ ≤ _ := by linarith
  match L with
  | [] => simp only [linK, sub_self, abs_zero]; linarith
  | [a] =>
    have := hD [a] (by simp)
    simp only [linK]
    rw [neg_sub_neg, abs_sub_comm]; linarith
  | [b, a] =>
    have ta : ([a] : List ι).Sublist [b, a] := by simp
    have tb : ([b] : List ι).Sublist [b, a] := by simp
    have h1 := abs_le.1 (hD [b, a] (by simp))
    have h2 := abs_le.1 (two (hd _ ta) (h' _ tb) (hG _ tb) (hD _ ta))
    have h3 := abs_le.1 (two (hd _ tb) (h' _ ta) (hG _ ta) (hD _ tb))
    simp only [linK]
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  | [c, b, a] =>
    have s3 : ([c, b, a] : List ι).Sublist [c, b, a] := List.Sublist.refl _
    have s2 : ([b, a] : List ι).Sublist [c, b, a] := by simp
    have s1 : ([c, a] : List ι).Sublist [c, b, a] := by simp
    have s0 : ([c, b] : List ι).Sublist [c, b, a] := by simp
    have ta : ([a] : List ι).Sublist [c, b, a] := by simp
    have tb : ([b] : List ι).Sublist [c, b, a] := by simp
    have tc : ([c] : List ι).Sublist [c, b, a] := by simp
    have e0 := abs_le.1 (hD _ s3)
    have e1 := abs_le.1 (two (hd _ s2) (h' _ tc) (hG _ tc) (hD _ s2))
    have e2 := abs_le.1 (two (hd _ tc) (h' _ s2) (hG _ s2) (hD _ tc))
    have e3 := abs_le.1 (two (hd _ s1) (h' _ tb) (hG _ tb) (hD _ s1))
    have e4 := abs_le.1 (two (hd _ tb) (h' _ s1) (hG _ s1) (hD _ tb))
    have e5 := abs_le.1 (two (hd _ s0) (h' _ ta) (hG _ ta) (hD _ s0))
    have e6 := abs_le.1 (two (hd _ ta) (h' _ s0) (hG _ s0) (hD _ ta))
    have e7 := abs_le.1 (three (hd _ ta) (h _ tb) (h' _ tb) (h' _ tc) (h _ tc) (hG _ tb) (hG _ tc) (hD _ ta))
    have e8 := abs_le.1 (three (hd _ tb) (h _ ta) (h' _ ta) (h' _ tc) (h _ tc) (hG _ ta) (hG _ tc) (hD _ tb))
    have e9 := abs_le.1 (three (hd _ tc) (h _ ta) (h' _ ta) (h' _ tb) (h _ tb) (hG _ ta) (hG _ tb) (hD _ tc))
    simp only [linK]
    rw [abs_le]
    constructor <;> linarith [e0.1, e0.2, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, e5.1, e5.2, e6.1, e6.2,
      e7.1, e7.2, e8.1, e8.2, e9.1, e9.2]
  | _ :: _ :: _ :: _ :: _ => simp only [linK, sub_self, abs_zero]; linarith

/-! ## Truncated evaluation -/

/-- `Σ_{k ≤ n} s^k f_k`. -/
def evn (s : ℝ) (n : ℕ) (f : PowerSeries ℝ) : ℝ := ∑ k ∈ range (n + 1), s ^ k * PowerSeries.coeff k f

theorem evn_add (s : ℝ) (n : ℕ) (f g : PowerSeries ℝ) : evn s n (f + g) = evn s n f + evn s n g := by
  simp only [evn, map_add, mul_add, Finset.sum_add_distrib]

theorem evn_neg (s : ℝ) (n : ℕ) (f : PowerSeries ℝ) : evn s n (-f) = -evn s n f := by
  simp only [evn, map_neg, mul_neg, Finset.sum_neg_distrib]

/-- A double sum over `i, j ≤ n` against the sum over `i + j ≤ n`. -/
theorem abs_tri_sub_le {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) (c : ℕ → ℕ → ℝ) {M : ℝ}
    (hc : ∀ i ≤ n, ∀ j ≤ n, |c i j| ≤ M) :
    |∑ k ∈ range (n + 1), s ^ k * ∑ x ∈ antidiagonal k, c x.1 x.2 -
      ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), s ^ (i + j) * c i j| ≤ s ^ (n + 1) * (((n : ℝ) + 1) ^ 2 * M) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hc 0 (Nat.zero_le _) 0 (Nat.zero_le _))
  have h1 : ∑ k ∈ range (n + 1), s ^ k * ∑ x ∈ antidiagonal k, c x.1 x.2 =
      ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), if i + j ≤ n then s ^ (i + j) * c i j else 0 := by
    rw [← Finset.sum_product', ← Finset.sum_filter]
    simp only [Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij' (fun x => x.2) (fun x => ⟨x.1 + x.2, x⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨k, i, j⟩ hx
      simp only [mem_sigma, mem_range, mem_antidiagonal, mem_filter, mem_product] at hx ⊢
      omega
    · rintro ⟨i, j⟩ hx
      simp only [mem_sigma, mem_range, mem_antidiagonal, mem_filter, mem_product] at hx ⊢
      exact ⟨by omega, trivial⟩
    · rintro ⟨k, i, j⟩ hx
      simp only [mem_sigma, mem_range, mem_antidiagonal] at hx
      obtain ⟨-, rfl⟩ := hx
      rfl
    · rintro ⟨i, j⟩ _; rfl
    · rintro ⟨k, i, j⟩ hx
      simp only [mem_sigma, mem_range, mem_antidiagonal] at hx
      obtain ⟨-, rfl⟩ := hx
      rfl
  rw [h1, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (((n : ℝ) + 1) * (s ^ (n + 1) * M)) fun i hi => ?_).trans (le_of_eq ?_)
  · rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (s ^ (n + 1) * M) fun j hj => ?_).trans (le_of_eq ?_)
    · simp only [mem_range] at hi hj
      split_ifs with h
      · rw [sub_self, abs_zero]; positivity
      · rw [zero_sub, abs_neg, abs_mul, abs_of_nonneg (pow_nonneg hs _)]
        exact mul_le_mul (pow_le_pow_of_le_one hs hs1 (by omega)) (hc i (by omega) j (by omega)) (abs_nonneg _)
          (by positivity)
    · rw [card_range, nsmul_eq_mul]; push_cast; ring
  · rw [card_range, nsmul_eq_mul]; push_cast; ring

/-- The truncated evaluation is multiplicative up to `s^{n+1}`. -/
theorem abs_evn_mul_le {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) {f g : PowerSeries ℝ} {A D : ℝ}
    (hf : ∀ k ≤ n, |PowerSeries.coeff k f| ≤ A) (hg : ∀ k ≤ n, |PowerSeries.coeff k g| ≤ D) :
    |evn s n (f * g) - evn s n f * evn s n g| ≤ s ^ (n + 1) * (((n : ℝ) + 1) ^ 2 * (A * D)) := by
  have h := abs_tri_sub_le hs hs1 n (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g)
    fun i hi j hj => ab (hf i hi) (hg j hj)
  have e1 : evn s n (f * g) = ∑ k ∈ range (n + 1), s ^ k *
      ∑ x ∈ antidiagonal k, PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 g := by
    simp only [evn, PowerSeries.coeff_mul]
  have e2 : evn s n f * evn s n g = ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
      s ^ (i + j) * (PowerSeries.coeff i f * PowerSeries.coeff j g) := by
    simp only [evn, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
  rwa [← e1, ← e2] at h

/-- The coefficients of a product. -/
theorem abs_coeff_mul_le (n : ℕ) {f g : PowerSeries ℝ} {A D : ℝ}
    (hf : ∀ k ≤ n, |PowerSeries.coeff k f| ≤ A) (hg : ∀ k ≤ n, |PowerSeries.coeff k g| ≤ D) :
    ∀ k ≤ n, |PowerSeries.coeff k (f * g)| ≤ ((n : ℝ) + 1) * (A * D) := by
  intro k hk
  have hAD : 0 ≤ A * D := mul_nonneg ((abs_nonneg _).trans (hf 0 (by omega))) ((abs_nonneg _).trans (hg 0 (by omega)))
  rw [PowerSeries.coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (A * D) fun x hx => ?_).trans ?_)
  · have := mem_antidiagonal.1 hx
    exact ab (hf _ (by omega)) (hg _ (by omega))
  · rw [Finset.Nat.card_antidiagonal, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hAD
    exact_mod_cast Nat.succ_le_succ hk

theorem abs_evn_le {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) {f : PowerSeries ℝ} {A : ℝ}
    (hf : ∀ k ≤ n, |PowerSeries.coeff k f| ≤ A) : |evn s n f| ≤ ((n : ℝ) + 1) * A := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ A fun k hk => ?_).trans (le_of_eq ?_))
  · rw [abs_mul, abs_of_nonneg (pow_nonneg hs _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hs hs1)).trans
      (hf k (by simp only [mem_range] at hk; omega))
  · rw [card_range, nsmul_eq_mul]; push_cast; ring

/-- `kapL` commutes with the truncated evaluation up to `s^{n+1}`. -/
theorem abs_evn_kapL_le {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) (L : List ι) {A : List ι → PowerSeries ℝ}
    {P : ℝ} (hP : 1 ≤ P) (h : ∀ L', L'.Sublist L → ∀ k ≤ n, |PowerSeries.coeff k (A L')| ≤ P) :
    |evn s n (kapL L A) - kapL L fun L' => evn s n (A L')| ≤ s ^ (n + 1) * (7 * (((n : ℝ) + 1) ^ 3 * P ^ 3)) := by
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hsn : 0 ≤ s ^ (n + 1) := pow_nonneg hs _
  set T := s ^ (n + 1) * (((n : ℝ) + 1) ^ 3 * P ^ 3) with hT
  have hT0 : 0 ≤ T := by positivity
  have hle : s ^ (n + 1) * (((n : ℝ) + 1) ^ 2 * (P * P)) ≤ T := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ hn (by norm_num)) ?_ (by positivity)
      (by positivity)) hsn
    rw [← pow_two]; exact pow_le_pow_right₀ hP (by norm_num)
  have two : ∀ {f g : PowerSeries ℝ}, (∀ k ≤ n, |PowerSeries.coeff k f| ≤ P) →
      (∀ k ≤ n, |PowerSeries.coeff k g| ≤ P) → |evn s n (f * g) - evn s n f * evn s n g| ≤ T :=
    fun hf hg => (abs_evn_mul_le hs hs1 n hf hg).trans hle
  have hgoal : s ^ (n + 1) * (7 * (((n : ℝ) + 1) ^ 3 * P ^ 3)) = 7 * T := by rw [hT]; ring
  rw [hgoal]
  match L with
  | [] => simp only [kapL, evn, map_zero, mul_zero, Finset.sum_const_zero, sub_self, abs_zero]; linarith
  | [a] => simp only [kapL, evn_neg, sub_self, abs_zero]; linarith
  | [b, a] =>
    have h1 := two (h [a] (by simp)) (h [b] (by simp))
    simp only [kapL, evn_add, evn_neg]
    rw [add_sub_add_left_eq_sub]
    linarith
  | [c, b, a] =>
    have ta := h [a] (by simp)
    have tb := h [b] (by simp)
    have tc := h [c] (by simp)
    have h1 := abs_le.1 (two (h [b, a] (by simp)) tc)
    have h2 := abs_le.1 (two (h [c, a] (by simp)) tb)
    have h3 := abs_le.1 (two (h [c, b] (by simp)) ta)
    have h4 := abs_evn_mul_le hs hs1 n (abs_coeff_mul_le n ta tb) tc
    have h5 := ab (abs_evn_mul_le hs hs1 n ta tb) (abs_evn_le hs hs1 n tc)
    have h6 : |evn s n (A [a] * A [b] * A [c]) - evn s n (A [a]) * evn s n (A [b]) * evn s n (A [c])| ≤ 2 * T := by
      calc _ = |(evn s n (A [a] * A [b] * A [c]) - evn s n (A [a] * A [b]) * evn s n (A [c])) +
            (evn s n (A [a] * A [b]) - evn s n (A [a]) * evn s n (A [b])) * evn s n (A [c])| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add h4 h5)
        _ = _ := by rw [hT]; ring
    have h6 := abs_le.1 h6
    have e2 : ∀ f : PowerSeries ℝ, evn s n (2 * f) = 2 * evn s n f := fun f => by
      rw [two_mul, evn_add, two_mul]
    simp only [kapL, sub_eq_add_neg, evn_add, evn_neg, e2]
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h6.1, h6.2]
  | _ :: _ :: _ :: _ :: _ =>
    simp only [kapL, evn, map_zero, mul_zero, Finset.sum_const_zero, sub_self, abs_zero]; linarith

end Real

end YMFlow.M2.Proofs.OnEvent
