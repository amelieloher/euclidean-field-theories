module

public import YMFlow.M3.Proofs.Reduction.Core

/-!
# l.reduction, helper: absolute convergence of the graphs with one vertex or two vertices

`one_sm`: the labels of one vertex around a fixed label. `theta_sm`: two vertices joined by three lines, one of
which decays faster than every power; the fixed label is a label of the first vertex. The weight of every label is
bounded by the weight of the fixed label times the distances along the chain `fixed label → first vertex → decaying
line → second vertex` (`core3`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

theorem n3_one : Lib.Ward.n3 1 = 1 := by
  simp [Lib.Ward.n3]


theorem le_prod5 {a b c d e B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (h1 : a ≤ B)
    (h2 : b ≤ B) (h3 : c ≤ B) (h4 : d ≤ B) (h5 : e ≤ B) : a * b * c * d * e ≤ B ^ 5 := by
  have hB : 0 ≤ B := ha.trans h1
  calc a * b * c * d * e ≤ B * B * B * B * B := by gcongr
    _ = B ^ 5 := by ring

/-- **Two vertices joined by three lines, one decaying.** -/
theorem theta_sm {T : Type} {W : T → ℝ} (hW : Lib.Ward.IsWt W) {f V1 L V2 : T → Lib.Ward.T3} (x0 : Dir → ℝ)
    {a a' pA pB b b' : T → Dir → ℝ} {A : ℝ} {k q : ℕ} (hA : 0 ≤ A)
    (hf : ∀ t, Lib.Ward.n3 (f t) ≤ Lib.Ward.n3 (V1 t) * Lib.Ward.n3 (L t) * Lib.Ward.n3 (V2 t) * (A * W t ^ k))
    (h1 : ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, Lib.Ward.n3 (V1 t) * (Lib.Ward.dd x0 (a t) * Lib.Ward.dd x0 (a' t)) ^ K ≤ C)
    (h2 : ∃ m : ℕ, ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, Lib.Ward.n3 (L t) * Lib.Ward.dd (pA t) (pB t) ^ K ≤ C * (1 + enorm4 (pA t)) ^ m)
    (h3 : ∃ m : ℕ, ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t,
      Lib.Ward.n3 (V2 t) * (Lib.Ward.dd (pB t) (b t) * Lib.Ward.dd (pB t) (b' t)) ^ K ≤ C * (1 + enorm4 (pB t)) ^ m)
    (hpA : ∀ t, 1 + enorm4 (pA t) ≤ (1 + enorm4 x0) * (Lib.Ward.dd x0 (a t) * Lib.Ward.dd x0 (a' t)))
    (hWb : ∀ t, W t ≤ ((1 + enorm4 (a t)) * (1 + enorm4 (a' t)) * (1 + enorm4 (pB t)) * (1 + enorm4 (b t)) *
      (1 + enorm4 (b' t))) ^ q) : Lib.Ward.Sm f := by
  set c := 1 + enorm4 x0 with hc
  have c1 : 1 ≤ c := Lib.Ward.wt_one x0
  have c0 : 0 ≤ c := by linarith
  have D1 : ∀ t, 1 ≤ Lib.Ward.dd x0 (a t) * Lib.Ward.dd x0 (a' t) := fun t => one_le_mul_of_one_le_of_one_le (Lib.Ward.one_le_dd _ _) (Lib.Ward.one_le_dd _ _)
  have D3 : ∀ t, 1 ≤ Lib.Ward.dd (pB t) (b t) * Lib.Ward.dd (pB t) (b' t) := fun t =>
    one_le_mul_of_one_le_of_one_le (Lib.Ward.one_le_dd _ _) (Lib.Ward.one_le_dd _ _)
  have D2 : ∀ t, 1 ≤ Lib.Ward.dd (pA t) (pB t) := fun t => Lib.Ward.one_le_dd _ _
  -- the weight of `pB`
  have wB : ∀ t, 1 + enorm4 (pB t) ≤ c * (Lib.Ward.dd x0 (a t) * Lib.Ward.dd x0 (a' t) * Lib.Ward.dd (pA t) (pB t)) := fun t =>
    (Lib.Ward.w_le_dd (pA t) (pB t)).trans ((mul_le_mul_of_nonneg_right (hpA t) (zero_le_one.trans (Lib.Ward.one_le_dd _ _))).trans
      (le_of_eq (by ring)))
  refine core3 hW (V1 := V1) (V2 := L) (V3 := V2) (P := fun _ => True) (c := c) (q := 5 * q) (k := k) hA c1 D1 D2 D3
    (fun t ht => absurd trivial ht) (fun t _ => hf t) (fun K => ?_) ?_ ?_ fun t _ => ?_
  · obtain ⟨C, hC, h⟩ := h1 K; exact ⟨C, hC, fun t _ => h t⟩
  · obtain ⟨m, hm⟩ := h2
    refine ⟨m, fun K => ?_⟩
    obtain ⟨C, hC, h⟩ := hm K
    refine ⟨C, hC, fun t _ => (h t).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Lib.Ward.wt_nn _) ?_ m) hC)⟩
    exact (hpA t).trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith [D1 t]) (D2 t)) c0)
  · obtain ⟨m, hm⟩ := h3
    refine ⟨m, fun K => ?_⟩
    obtain ⟨C, hC, h⟩ := hm K
    refine ⟨C, hC, fun t _ => (h t).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Lib.Ward.wt_nn _)
      ((wB t).trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right ?_ (D3 t)) c0)) m) hC)⟩
    exact le_trans zero_le_one (one_le_mul_of_one_le_of_one_le (D1 t) (D2 t))
  · set D := Lib.Ward.dd x0 (a t) * Lib.Ward.dd x0 (a' t) * Lib.Ward.dd (pA t) (pB t) * (Lib.Ward.dd (pB t) (b t) * Lib.Ward.dd (pB t) (b' t))
    have hD1 : Lib.Ward.dd x0 (a t) * Lib.Ward.dd x0 (a' t) ≤ D := by
      have := one_le_mul_of_one_le_of_one_le (D2 t) (D3 t)
      calc _ ≤ Lib.Ward.dd x0 (a t) * Lib.Ward.dd x0 (a' t) * (Lib.Ward.dd (pA t) (pB t) * (Lib.Ward.dd (pB t) (b t) * Lib.Ward.dd (pB t) (b' t))) :=
            le_mul_of_one_le_right (by linarith [D1 t]) this
        _ = D := by ring
    have hD12 : Lib.Ward.dd x0 (a t) * Lib.Ward.dd x0 (a' t) * Lib.Ward.dd (pA t) (pB t) ≤ D :=
      le_mul_of_one_le_right (by linarith [one_le_mul_of_one_le_of_one_le (D1 t) (D2 t)]) (D3 t)
    have f2 := Lib.Ward.fac2 (Lib.Ward.one_le_dd x0 (a t)) (Lib.Ward.one_le_dd x0 (a' t))
    have g2 := Lib.Ward.fac2 (Lib.Ward.one_le_dd (pB t) (b t)) (Lib.Ward.one_le_dd (pB t) (b' t))
    have e1 : 1 + enorm4 (a t) ≤ c * D := (Lib.Ward.w_le_dd x0 (a t)).trans
      (mul_le_mul_of_nonneg_left (f2.1.trans hD1) c0)
    have e2 : 1 + enorm4 (a' t) ≤ c * D := (Lib.Ward.w_le_dd x0 (a' t)).trans
      (mul_le_mul_of_nonneg_left (f2.2.trans hD1) c0)
    have e3 : 1 + enorm4 (pB t) ≤ c * D := (wB t).trans (mul_le_mul_of_nonneg_left hD12 c0)
    have hBD : (1 + enorm4 (pB t)) * (Lib.Ward.dd (pB t) (b t) * Lib.Ward.dd (pB t) (b' t)) ≤ c * D := by
      calc _ ≤ c * (Lib.Ward.dd x0 (a t) * Lib.Ward.dd x0 (a' t) * Lib.Ward.dd (pA t) (pB t)) * (Lib.Ward.dd (pB t) (b t) * Lib.Ward.dd (pB t) (b' t)) :=
            mul_le_mul_of_nonneg_right (wB t) (by linarith [D3 t])
        _ = c * D := by ring
    have e4 : 1 + enorm4 (b t) ≤ c * D := (Lib.Ward.w_le_dd (pB t) (b t)).trans
      ((mul_le_mul_of_nonneg_left g2.1 (Lib.Ward.wt_nn _)).trans hBD)
    have e5 : 1 + enorm4 (b' t) ≤ c * D := (Lib.Ward.w_le_dd (pB t) (b' t)).trans
      ((mul_le_mul_of_nonneg_left g2.2 (Lib.Ward.wt_nn _)).trans hBD)
    refine (hWb t).trans ?_
    rw [pow_mul]
    have := Lib.Ward.wt_nn (a t); have := Lib.Ward.wt_nn (a' t); have := Lib.Ward.wt_nn (pB t); have := Lib.Ward.wt_nn (b t); have := Lib.Ward.wt_nn (b' t)
    refine pow_le_pow_left₀ (by positivity) ?_ q
    refine (le_prod5 (Lib.Ward.wt_nn _) (Lib.Ward.wt_nn _) (Lib.Ward.wt_nn _) (Lib.Ward.wt_nn _) (Lib.Ward.wt_nn _) e1 e2 e3 e4 e5)

/-- **The labels of one vertex around a fixed label.** -/
theorem one_sm {T : Type} {W : T → ℝ} (hW : Lib.Ward.IsWt W) {f V : T → Lib.Ward.T3} (x0 : Dir → ℝ) {a a' a'' : T → Dir → ℝ} {A : ℝ}
    {k q : ℕ} (hA : 0 ≤ A) (hf : ∀ t, Lib.Ward.n3 (f t) ≤ Lib.Ward.n3 (V t) * (A * W t ^ k))
    (h1 : ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, Lib.Ward.n3 (V t) * (Lib.Ward.dd x0 (a t) * Lib.Ward.dd x0 (a' t) * Lib.Ward.dd x0 (a'' t)) ^ K ≤ C)
    (hWb : ∀ t, W t ≤ ((1 + enorm4 (a t)) * (1 + enorm4 (a' t)) * (1 + enorm4 (a'' t))) ^ q) : Lib.Ward.Sm f := by
  set c := 1 + enorm4 x0
  have c1 : 1 ≤ c := Lib.Ward.wt_one x0
  have c0 : 0 ≤ c := by linarith
  have D1 : ∀ t, 1 ≤ Lib.Ward.dd x0 (a t) * Lib.Ward.dd x0 (a' t) * Lib.Ward.dd x0 (a'' t) := fun t =>
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (Lib.Ward.one_le_dd _ _) (Lib.Ward.one_le_dd _ _)) (Lib.Ward.one_le_dd _ _)
  refine core3 hW (V1 := V) (V2 := fun _ => 1) (V3 := fun _ => 1) (D2 := fun _ => 1) (D3 := fun _ => 1)
    (P := fun _ => True) (c := c) (q := 3 * q) (k := k) hA c1 D1 (fun _ => le_rfl) (fun _ => le_rfl)
    (fun t ht => absurd trivial ht) (fun t _ => ?_) (fun K => ?_) ⟨0, fun K => ⟨1, zero_le_one, fun t _ => ?_⟩⟩
    ⟨0, fun K => ⟨1, zero_le_one, fun t _ => ?_⟩⟩ fun t _ => ?_
  · rw [n3_one, mul_one, mul_one]; exact hf t
  · obtain ⟨C, hC, h⟩ := h1 K; exact ⟨C, hC, fun t _ => h t⟩
  · simp [n3_one]
  · simp [n3_one]
  · have h3 := Lib.Ward.fac3 (Lib.Ward.one_le_dd x0 (a t)) (Lib.Ward.one_le_dd x0 (a' t)) (Lib.Ward.one_le_dd x0 (a'' t))
    set D := Lib.Ward.dd x0 (a t) * Lib.Ward.dd x0 (a' t) * Lib.Ward.dd x0 (a'' t)
    have e1 : 1 + enorm4 (a t) ≤ c * (D * 1 * 1) := by
      rw [mul_one, mul_one]; exact (Lib.Ward.w_le_dd x0 (a t)).trans (mul_le_mul_of_nonneg_left h3.1 c0)
    have e2 : 1 + enorm4 (a' t) ≤ c * (D * 1 * 1) := by
      rw [mul_one, mul_one]; exact (Lib.Ward.w_le_dd x0 (a' t)).trans (mul_le_mul_of_nonneg_left h3.2.1 c0)
    have e3 : 1 + enorm4 (a'' t) ≤ c * (D * 1 * 1) := by
      rw [mul_one, mul_one]; exact (Lib.Ward.w_le_dd x0 (a'' t)).trans (mul_le_mul_of_nonneg_left h3.2.2.1 c0)
    refine (hWb t).trans ?_
    rw [pow_mul]
    have := Lib.Ward.wt_nn (a t); have := Lib.Ward.wt_nn (a' t); have := Lib.Ward.wt_nn (a'' t)
    refine pow_le_pow_left₀ (by positivity) ?_ q
    calc _ ≤ (c * (D * 1 * 1)) * (c * (D * 1 * 1)) * (c * (D * 1 * 1)) :=
          mul_le_mul (mul_le_mul e1 e2 (Lib.Ward.wt_nn _) (by linarith)) e3 (Lib.Ward.wt_nn _) (by nlinarith)
      _ = _ := by ring

end YMFlow.M3.Proofs.Reduction
