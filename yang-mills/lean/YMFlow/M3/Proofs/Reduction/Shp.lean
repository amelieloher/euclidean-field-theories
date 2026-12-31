module

public import YMFlow.M3.Proofs.Reduction.Eng

/-!
# l.reduction, helper: the shapes of the graphs

Absolute convergence of the cubic and ghost graphs around a fixed label of the first vertex: with a cutoff weight
(`cub_w`, `gh_w`), or with one line decaying faster than every power (`cub_d1`-`cub_d3`, `gh_dG`, `gh_dN1`,
`gh_dN2`, from `theta_sm`). A vertex decaying from its first label also decays from any other label (`Dec.re`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

/-- **Change of the anchor of a decay bound.** -/
theorem Dec.re {α : Type} {x : α → Lib.Ward.T3} {D w0 D' w' : α → ℝ} (h : Lib.Ward.Dec x D w0) (hD : ∀ a, 1 ≤ D a)
    (hD' : ∀ a, 0 ≤ D' a) (j : ℕ) (h1 : ∀ a, D' a ≤ D a ^ j) (h2 : ∀ a, 0 ≤ w0 a)
    (h3 : ∀ a, w0 a ≤ w' a * D a) : ∃ m : ℕ, ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a, Lib.Ward.n3 (x a) * D' a ^ K ≤ C * w' a ^ m := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, fun K => ?_⟩
  obtain ⟨C, hC, hk⟩ := hm (j * K + m)
  refine ⟨C, hC, fun a => ?_⟩
  have d := hD a
  have hDm : 0 < D a ^ m := by positivity
  refine le_of_mul_le_mul_right ?_ hDm
  calc Lib.Ward.n3 (x a) * D' a ^ K * D a ^ m ≤ Lib.Ward.n3 (x a) * (D a ^ j) ^ K * D a ^ m := by
        gcongr
        · exact Lib.Ward.n3_nonneg _
        · exact hD' a
        · exact h1 a
    _ = Lib.Ward.n3 (x a) * D a ^ (j * K + m) := by ring
    _ ≤ C * w0 a ^ m := hk a
    _ ≤ C * (w' a * D a) ^ m := by gcongr; exact h2 a; exact h3 a
    _ = C * w' a ^ m * D a ^ m := by ring

section

variable {F Gp : Type} {v : Lib.Ward.VD F Gp} {pF : F → Dir → ℝ} {pG : Gp → Dir → ℝ}

/-- The weight of the labels of the cubic graph. -/
def Wc (v : Lib.Ward.VD F Gp) (l : Fin 5 → F) : ℝ := v.wF (l 0) * (v.wF (l 1) * (v.wF (l 2) * (v.wF (l 3) * v.wF (l 4))))

/-- The weight of the labels of the ghost graph. -/
def Wg (v : Lib.Ward.VD F Gp) (p : F × Gp × F × Gp × F) : ℝ :=
  v.wF p.1 * (v.wG p.2.1 * (v.wF p.2.2.1 * (v.wG p.2.2.2.1 * v.wF p.2.2.2.2)))

theorem isWt_Wc (hF : Lib.Ward.IsWt v.wF) : Lib.Ward.IsWt (Wc v) :=
  (hF.prod (hF.prod (hF.prod (hF.prod hF)))).comp (Lib.Ward.fin5E F).injective

theorem isWt_Wg (hF : Lib.Ward.IsWt v.wF) (hG : Lib.Ward.IsWt v.wG) : Lib.Ward.IsWt (Wg v) := hF.prod (hG.prod (hF.prod (hG.prod hF)))

variable (h : Lib.Ward.Str v pF pG)
include h

/-- The decay of `Φ'''` from its first label. -/
theorem Str.Sd : ∃ m : ℕ, ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i a b, Lib.Ward.n3 (v.S i a b) * (Lib.Ward.dd (pF i) (pF a) * Lib.Ward.dd (pF i) (pF b)) ^ K ≤
    C * (1 + enorm4 (pF i)) ^ m := by
  obtain ⟨m, hm⟩ := h.S
  exact ⟨m, fun K => let ⟨C, hC, hk⟩ := hm K; ⟨C, hC, fun i a b => by have := hk (i, a, b); dsimp only at this; rwa [h.wF] at this⟩⟩

/-- The decay of `𝒟_i(k,φ)` from `i`. -/
theorem Str.D1r : ∃ m : ℕ, ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i k φ,
    Lib.Ward.n3 (v.D1 i k φ) * (Lib.Ward.dd (pF i) (pF k) * Lib.Ward.dd (pF i) (pG φ)) ^ K ≤ C * (1 + enorm4 (pF i)) ^ m := by
  obtain ⟨m, hm⟩ := h.D1
  exact ⟨m, fun K => let ⟨C, hC, hk⟩ := hm K; ⟨C, hC, fun i k φ => by have := hk (i, k, φ); dsimp only at this; rwa [h.wF] at this⟩⟩

/-- The decay of `𝒟_i(k,φ)` from `φ`. -/
theorem Str.D1g : ∃ m : ℕ, ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i k φ,
    Lib.Ward.n3 (v.D1 i k φ) * (Lib.Ward.dd (pG φ) (pF i) * Lib.Ward.dd (pG φ) (pF k)) ^ K ≤ C * (1 + enorm4 (pG φ)) ^ m := by
  have hre := Dec.re h.D1 (fun _ => one_le_mul_of_one_le_of_one_le (Lib.Ward.one_le_dd _ _) (Lib.Ward.one_le_dd _ _))
    (D' := fun p : F × F × Gp => Lib.Ward.dd (pG p.2.2) (pF p.1) * Lib.Ward.dd (pG p.2.2) (pF p.2.1))
    (w' := fun p : F × F × Gp => 1 + enorm4 (pG p.2.2))
    (fun _ => mul_nonneg (zero_le_one.trans (Lib.Ward.one_le_dd _ _)) (zero_le_one.trans (Lib.Ward.one_le_dd _ _))) 2
    (fun p => by
      have a1 := Lib.Ward.one_le_dd (pF p.1) (pF p.2.1)
      have a2 := Lib.Ward.one_le_dd (pF p.1) (pG p.2.2)
      have e1 : Lib.Ward.dd (pG p.2.2) (pF p.1) = Lib.Ward.dd (pF p.1) (pG p.2.2) := Lib.Ward.dd_comm _ _
      have e2 : Lib.Ward.dd (pG p.2.2) (pF p.2.1) ≤ Lib.Ward.dd (pF p.1) (pG p.2.2) * Lib.Ward.dd (pF p.1) (pF p.2.1) := by
        rw [← e1]; exact Lib.Ward.dd_tri _ _ _
      show Lib.Ward.dd (pG p.2.2) (pF p.1) * Lib.Ward.dd (pG p.2.2) (pF p.2.1) ≤ (Lib.Ward.dd (pF p.1) (pF p.2.1) * Lib.Ward.dd (pF p.1) (pG p.2.2)) ^ 2
      rw [e1]
      calc Lib.Ward.dd (pF p.1) (pG p.2.2) * Lib.Ward.dd (pG p.2.2) (pF p.2.1)
          ≤ Lib.Ward.dd (pF p.1) (pG p.2.2) * (Lib.Ward.dd (pF p.1) (pG p.2.2) * Lib.Ward.dd (pF p.1) (pF p.2.1)) :=
            mul_le_mul_of_nonneg_left e2 (by linarith)
        _ ≤ _ := by nlinarith [mul_le_mul a1 a2 zero_le_one (by linarith)])
    (fun p => by show 0 ≤ v.wF p.1; rw [h.wF]; exact Lib.Ward.wt_nn _)
    (fun p => by
      show v.wF p.1 ≤ (1 + enorm4 (pG p.2.2)) * (Lib.Ward.dd (pF p.1) (pF p.2.1) * Lib.Ward.dd (pF p.1) (pG p.2.2))
      rw [h.wF]
      refine (Lib.Ward.w_le_dd (pG p.2.2) (pF p.1)).trans (mul_le_mul_of_nonneg_left ?_ (Lib.Ward.wt_nn _))
      rw [Lib.Ward.dd_comm]; exact le_mul_of_one_le_left (by linarith [Lib.Ward.one_le_dd (pF p.1) (pG p.2.2)]) (Lib.Ward.one_le_dd _ _))
  obtain ⟨m, hm⟩ := hre
  exact ⟨m, fun K => let ⟨C, hC, hk⟩ := hm K; ⟨C, hC, fun i k φ => hk (i, k, φ)⟩⟩

/-- The decay of `𝒟_i(k,φ)` from `k`. -/
theorem Str.D1k : ∃ m : ℕ, ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i k φ,
    Lib.Ward.n3 (v.D1 i k φ) * (Lib.Ward.dd (pF k) (pF i) * Lib.Ward.dd (pF k) (pG φ)) ^ K ≤ C * (1 + enorm4 (pF k)) ^ m := by
  have hre := Dec.re h.D1 (fun _ => one_le_mul_of_one_le_of_one_le (Lib.Ward.one_le_dd _ _) (Lib.Ward.one_le_dd _ _))
    (D' := fun p : F × F × Gp => Lib.Ward.dd (pF p.2.1) (pF p.1) * Lib.Ward.dd (pF p.2.1) (pG p.2.2))
    (w' := fun p : F × F × Gp => 1 + enorm4 (pF p.2.1))
    (fun _ => mul_nonneg (zero_le_one.trans (Lib.Ward.one_le_dd _ _)) (zero_le_one.trans (Lib.Ward.one_le_dd _ _))) 2
    (fun p => by
      have a1 := Lib.Ward.one_le_dd (pF p.1) (pF p.2.1)
      have a2 := Lib.Ward.one_le_dd (pF p.1) (pG p.2.2)
      have e1 : Lib.Ward.dd (pF p.2.1) (pF p.1) = Lib.Ward.dd (pF p.1) (pF p.2.1) := Lib.Ward.dd_comm _ _
      have e2 : Lib.Ward.dd (pF p.2.1) (pG p.2.2) ≤ Lib.Ward.dd (pF p.1) (pF p.2.1) * Lib.Ward.dd (pF p.1) (pG p.2.2) := by
        rw [← e1]; exact Lib.Ward.dd_tri _ _ _
      show Lib.Ward.dd (pF p.2.1) (pF p.1) * Lib.Ward.dd (pF p.2.1) (pG p.2.2) ≤ (Lib.Ward.dd (pF p.1) (pF p.2.1) * Lib.Ward.dd (pF p.1) (pG p.2.2)) ^ 2
      rw [e1]
      calc Lib.Ward.dd (pF p.1) (pF p.2.1) * Lib.Ward.dd (pF p.2.1) (pG p.2.2)
          ≤ Lib.Ward.dd (pF p.1) (pF p.2.1) * (Lib.Ward.dd (pF p.1) (pF p.2.1) * Lib.Ward.dd (pF p.1) (pG p.2.2)) :=
            mul_le_mul_of_nonneg_left e2 (by linarith)
        _ ≤ _ := by nlinarith [mul_le_mul a1 a2 zero_le_one (by linarith)])
    (fun p => by show 0 ≤ v.wF p.1; rw [h.wF]; exact Lib.Ward.wt_nn _)
    (fun p => by
      show v.wF p.1 ≤ (1 + enorm4 (pF p.2.1)) * (Lib.Ward.dd (pF p.1) (pF p.2.1) * Lib.Ward.dd (pF p.1) (pG p.2.2))
      rw [h.wF]
      refine (Lib.Ward.w_le_dd (pF p.2.1) (pF p.1)).trans (mul_le_mul_of_nonneg_left ?_ (Lib.Ward.wt_nn _))
      rw [Lib.Ward.dd_comm]; exact le_mul_of_one_le_right (by linarith [Lib.Ward.one_le_dd (pF p.1) (pF p.2.1)]) (Lib.Ward.one_le_dd _ _))
  obtain ⟨m, hm⟩ := hre
  exact ⟨m, fun K => let ⟨C, hC, hk⟩ := hm K; ⟨C, hC, fun i k φ => hk (i, k, φ)⟩⟩


/-! ### Two vertices joined by a decaying line -/

theorem cub_d1 (hF : Lib.Ward.IsWt v.wF) (i : F) {f L : (Fin 5 → F) → Lib.Ward.T3} {A : ℝ} {k : ℕ} (hA : 0 ≤ A)
    (hL : ∃ m : ℕ, ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ l, Lib.Ward.n3 (L l) * Lib.Ward.dd (pF i) (pF (l 2)) ^ K ≤ C * (1 + enorm4 (pF i)) ^ m)
    (hf : ∀ l, Lib.Ward.n3 (f l) ≤ Lib.Ward.n3 (v.S i (l 0) (l 1)) * Lib.Ward.n3 (L l) * Lib.Ward.n3 (v.S (l 2) (l 3) (l 4)) * (A * Wc v l ^ k)) :
    Lib.Ward.Sm f := by
  obtain ⟨mS, hS⟩ := (Str.Sd h)
  refine theta_sm (isWt_Wc hF) (pF i) (a := fun l => pF (l 0)) (a' := fun l => pF (l 1)) (pA := fun _ => pF i)
    (pB := fun l => pF (l 2)) (b := fun l => pF (l 3)) (b' := fun l => pF (l 4)) (q := 1) hA hf (fun K => ?_) hL
    ⟨mS, fun K => ?_⟩ (fun l => ?_) (fun l => ?_)
  · obtain ⟨C, hC, hk⟩ := hS K
    exact ⟨C * (1 + enorm4 (pF i)) ^ mS, mul_nonneg hC (pow_nonneg (Lib.Ward.wt_nn _) _), fun l => hk i (l 0) (l 1)⟩
  · obtain ⟨C, hC, hk⟩ := hS K
    exact ⟨C, hC, fun l => hk (l 2) (l 3) (l 4)⟩
  · exact le_mul_of_one_le_right (Lib.Ward.wt_nn _) (one_le_mul_of_one_le_of_one_le (Lib.Ward.one_le_dd _ _) (Lib.Ward.one_le_dd _ _))
  · simp only [Wc, h.wF, pow_one]; exact le_of_eq (by ring)

theorem cub_d2 (hF : Lib.Ward.IsWt v.wF) (hS1 : ∀ a b c, v.S a b c = v.S b a c) (i : F) {f L : (Fin 5 → F) → Lib.Ward.T3} {A : ℝ}
    {k : ℕ} (hA : 0 ≤ A)
    (hL : ∃ m : ℕ, ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ l, Lib.Ward.n3 (L l) * Lib.Ward.dd (pF (l 0)) (pF (l 3)) ^ K ≤
      C * (1 + enorm4 (pF (l 0))) ^ m)
    (hf : ∀ l, Lib.Ward.n3 (f l) ≤ Lib.Ward.n3 (v.S i (l 0) (l 1)) * Lib.Ward.n3 (L l) * Lib.Ward.n3 (v.S (l 2) (l 3) (l 4)) * (A * Wc v l ^ k)) :
    Lib.Ward.Sm f := by
  obtain ⟨mS, hS⟩ := (Str.Sd h)
  refine theta_sm (isWt_Wc hF) (pF i) (V2 := fun l => v.S (l 3) (l 2) (l 4)) (a := fun l => pF (l 0))
    (a' := fun l => pF (l 1)) (pA := fun l => pF (l 0)) (pB := fun l => pF (l 3)) (b := fun l => pF (l 2))
    (b' := fun l => pF (l 4)) (q := 1) hA (fun l => by rw [← hS1]; exact hf l) (fun K => ?_) hL
    ⟨mS, fun K => ?_⟩ (fun l => ?_) (fun l => ?_)
  · obtain ⟨C, hC, hk⟩ := hS K
    exact ⟨C * (1 + enorm4 (pF i)) ^ mS, mul_nonneg hC (pow_nonneg (Lib.Ward.wt_nn _) _), fun l => hk i (l 0) (l 1)⟩
  · obtain ⟨C, hC, hk⟩ := hS K
    exact ⟨C, hC, fun l => hk (l 3) (l 2) (l 4)⟩
  · exact (Lib.Ward.w_le_dd _ _).trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (zero_le_one.trans (Lib.Ward.one_le_dd _ _))
      (Lib.Ward.one_le_dd _ _)) (Lib.Ward.wt_nn _))
  · simp only [Wc, h.wF, pow_one]; exact le_of_eq (by ring)

theorem cub_d3 (hF : Lib.Ward.IsWt v.wF) (hS1 : ∀ a b c, v.S a b c = v.S b a c) (hS2 : ∀ a b c, v.S a b c = v.S a c b)
    (i : F) {f L : (Fin 5 → F) → Lib.Ward.T3} {A : ℝ} {k : ℕ} (hA : 0 ≤ A)
    (hL : ∃ m : ℕ, ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ l, Lib.Ward.n3 (L l) * Lib.Ward.dd (pF (l 1)) (pF (l 4)) ^ K ≤
      C * (1 + enorm4 (pF (l 1))) ^ m)
    (hf : ∀ l, Lib.Ward.n3 (f l) ≤ Lib.Ward.n3 (v.S i (l 0) (l 1)) * Lib.Ward.n3 (L l) * Lib.Ward.n3 (v.S (l 2) (l 3) (l 4)) * (A * Wc v l ^ k)) :
    Lib.Ward.Sm f := by
  obtain ⟨mS, hS⟩ := (Str.Sd h)
  have e : ∀ l : Fin 5 → F, v.S (l 2) (l 3) (l 4) = v.S (l 4) (l 3) (l 2) := fun l => by
    rw [hS2, hS1, hS2]
  refine theta_sm (isWt_Wc hF) (pF i) (V2 := fun l => v.S (l 4) (l 3) (l 2)) (a := fun l => pF (l 0))
    (a' := fun l => pF (l 1)) (pA := fun l => pF (l 1)) (pB := fun l => pF (l 4)) (b := fun l => pF (l 3))
    (b' := fun l => pF (l 2)) (q := 1) hA (fun l => by rw [← e]; exact hf l) (fun K => ?_) hL
    ⟨mS, fun K => ?_⟩ (fun l => ?_) (fun l => ?_)
  · obtain ⟨C, hC, hk⟩ := hS K
    exact ⟨C * (1 + enorm4 (pF i)) ^ mS, mul_nonneg hC (pow_nonneg (Lib.Ward.wt_nn _) _), fun l => hk i (l 0) (l 1)⟩
  · obtain ⟨C, hC, hk⟩ := hS K
    exact ⟨C, hC, fun l => hk (l 4) (l 3) (l 2)⟩
  · exact (Lib.Ward.w_le_dd _ _).trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (zero_le_one.trans (Lib.Ward.one_le_dd _ _))
      (Lib.Ward.one_le_dd _ _)) (Lib.Ward.wt_nn _))
  · simp only [Wc, h.wF, pow_one]; exact le_of_eq (by ring)

theorem gh_dG (hF : Lib.Ward.IsWt v.wF) (hG : Lib.Ward.IsWt v.wG) (i : F) {f L : F × Gp × F × Gp × F → Lib.Ward.T3} {A : ℝ} {k : ℕ}
    (hA : 0 ≤ A)
    (hL : ∃ m : ℕ, ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p, Lib.Ward.n3 (L p) * Lib.Ward.dd (pF i) (pF p.1) ^ K ≤ C * (1 + enorm4 (pF i)) ^ m)
    (hf : ∀ p, Lib.Ward.n3 (f p) ≤ Lib.Ward.n3 (v.D1 i p.2.2.1 p.2.2.2.1) * Lib.Ward.n3 (L p) * Lib.Ward.n3 (v.D1 p.1 p.2.2.2.2 p.2.1) *
      (A * Wg v p ^ k)) : Lib.Ward.Sm f := by
  obtain ⟨mS, hS⟩ := (Str.D1r h)
  refine theta_sm (isWt_Wg hF hG) (pF i) (a := fun p => pF p.2.2.1) (a' := fun p => pG p.2.2.2.1)
    (pA := fun _ => pF i) (pB := fun p => pF p.1) (b := fun p => pF p.2.2.2.2) (b' := fun p => pG p.2.1) (q := 1) hA hf
    (fun K => ?_) hL ⟨mS, fun K => ?_⟩ (fun p => ?_) (fun p => ?_)
  · obtain ⟨C, hC, hk⟩ := hS K
    exact ⟨C * (1 + enorm4 (pF i)) ^ mS, mul_nonneg hC (pow_nonneg (Lib.Ward.wt_nn _) _), fun p => hk i _ _⟩
  · obtain ⟨C, hC, hk⟩ := hS K
    exact ⟨C, hC, fun p => hk _ _ _⟩
  · exact le_mul_of_one_le_right (Lib.Ward.wt_nn _) (one_le_mul_of_one_le_of_one_le (Lib.Ward.one_le_dd _ _) (Lib.Ward.one_le_dd _ _))
  · simp only [Wg, h.wF, h.wG, pow_one]; exact le_of_eq (by ring)

theorem gh_dN1 (hF : Lib.Ward.IsWt v.wF) (hG : Lib.Ward.IsWt v.wG) (i : F) {f L : F × Gp × F × Gp × F → Lib.Ward.T3} {A : ℝ} {k : ℕ}
    (hA : 0 ≤ A)
    (hL : ∃ m : ℕ, ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p, Lib.Ward.n3 (L p) * Lib.Ward.dd (pF p.2.2.1) (pG p.2.1) ^ K ≤
      C * (1 + enorm4 (pF p.2.2.1)) ^ m)
    (hf : ∀ p, Lib.Ward.n3 (f p) ≤ Lib.Ward.n3 (v.D1 i p.2.2.1 p.2.2.2.1) * Lib.Ward.n3 (L p) * Lib.Ward.n3 (v.D1 p.1 p.2.2.2.2 p.2.1) *
      (A * Wg v p ^ k)) : Lib.Ward.Sm f := by
  obtain ⟨mS, hS⟩ := (Str.D1r h)
  obtain ⟨mG, hG'⟩ := (Str.D1g h)
  refine theta_sm (isWt_Wg hF hG) (pF i) (a := fun p => pF p.2.2.1) (a' := fun p => pG p.2.2.2.1)
    (pA := fun p => pF p.2.2.1) (pB := fun p => pG p.2.1) (b := fun p => pF p.1) (b' := fun p => pF p.2.2.2.2)
    (q := 1) hA hf (fun K => ?_) hL ⟨mG, fun K => ?_⟩ (fun p => ?_) (fun p => ?_)
  · obtain ⟨C, hC, hk⟩ := hS K
    exact ⟨C * (1 + enorm4 (pF i)) ^ mS, mul_nonneg hC (pow_nonneg (Lib.Ward.wt_nn _) _), fun p => hk i _ _⟩
  · obtain ⟨C, hC, hk⟩ := hG' K
    exact ⟨C, hC, fun p => hk _ _ _⟩
  · exact (Lib.Ward.w_le_dd _ _).trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (zero_le_one.trans (Lib.Ward.one_le_dd _ _))
      (Lib.Ward.one_le_dd _ _)) (Lib.Ward.wt_nn _))
  · simp only [Wg, h.wF, h.wG, pow_one]; exact le_of_eq (by ring)

theorem gh_dN2 (hF : Lib.Ward.IsWt v.wF) (hG : Lib.Ward.IsWt v.wG) (i : F) {f L : F × Gp × F × Gp × F → Lib.Ward.T3} {A : ℝ} {k : ℕ}
    (hA : 0 ≤ A)
    (hL : ∃ m : ℕ, ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p, Lib.Ward.n3 (L p) * Lib.Ward.dd (pG p.2.2.2.1) (pF p.2.2.2.2) ^ K ≤
      C * (1 + enorm4 (pG p.2.2.2.1)) ^ m)
    (hf : ∀ p, Lib.Ward.n3 (f p) ≤ Lib.Ward.n3 (v.D1 i p.2.2.1 p.2.2.2.1) * Lib.Ward.n3 (L p) * Lib.Ward.n3 (v.D1 p.1 p.2.2.2.2 p.2.1) *
      (A * Wg v p ^ k)) : Lib.Ward.Sm f := by
  obtain ⟨mS, hS⟩ := (Str.D1r h)
  obtain ⟨mK, hK⟩ := (Str.D1k h)
  refine theta_sm (isWt_Wg hF hG) (pF i) (a := fun p => pF p.2.2.1) (a' := fun p => pG p.2.2.2.1)
    (pA := fun p => pG p.2.2.2.1) (pB := fun p => pF p.2.2.2.2) (b := fun p => pF p.1) (b' := fun p => pG p.2.1)
    (q := 1) hA hf (fun K => ?_) hL ⟨mK, fun K => ?_⟩ (fun p => ?_) (fun p => ?_)
  · obtain ⟨C, hC, hk⟩ := hS K
    exact ⟨C * (1 + enorm4 (pF i)) ^ mS, mul_nonneg hC (pow_nonneg (Lib.Ward.wt_nn _) _), fun p => hk i _ _⟩
  · obtain ⟨C, hC, hk⟩ := hK K
    exact ⟨C, hC, fun p => hk _ _ _⟩
  · exact (Lib.Ward.w_le_dd _ _).trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (zero_le_one.trans (Lib.Ward.one_le_dd _ _))
      (Lib.Ward.one_le_dd _ _)) (Lib.Ward.wt_nn _))
  · simp only [Wg, h.wF, h.wG, pow_one]; exact le_of_eq (by ring)


/-! ### Two vertices at a bounded distance -/

/-- The difference of the centres of the vertices of the cubic graph. -/
def cent (pF : F → Dir → ℝ) (i : F) (l : Fin 5 → F) : Dir → ℝ :=
  (1 / 3 : ℝ) • (pF i + pF (l 0) + pF (l 1)) - (1 / 3 : ℝ) • (pF (l 2) + pF (l 3) + pF (l 4))

theorem cub_w (hF : Lib.Ward.IsWt v.wF) {R : ℝ} (hR : 0 ≤ R) (i : F) {f : (Fin 5 → F) → Lib.Ward.T3} {A : ℝ} {k : ℕ} (hA : 0 ≤ A)
    (f0 : ∀ l, 2 * R < enorm4 (cent pF i l) → f l = 0)
    (hf : ∀ l, Lib.Ward.n3 (f l) ≤ Lib.Ward.n3 (v.S i (l 0) (l 1)) * Lib.Ward.n3 (v.S (l 2) (l 3) (l 4)) * (A * Wc v l ^ k)) : Lib.Ward.Sm f := by
  obtain ⟨m, hm⟩ := h.S
  have wi := h.F1 i
  have w0 : ∀ j, 0 ≤ v.wF j := fun j => zero_le_one.trans (h.F1 j)
  have d0 : ∀ x y : Dir → ℝ, 0 ≤ Lib.Ward.dd x y := fun x y => zero_le_one.trans (Lib.Ward.one_le_dd x y)
  have nr : ∀ l : Fin 5 → F, enorm4 (cent pF i l) ≤ 2 * R → v.wF (l 2) ≤ v.wF i * (1 + 2 * R) *
        (Lib.Ward.dd (pF i) (pF (l 0)) * Lib.Ward.dd (pF i) (pF (l 1)) * (Lib.Ward.dd (pF (l 2)) (pF (l 3)) * Lib.Ward.dd (pF (l 2)) (pF (l 4)))) :=
    fun l hl => by rw [h.wF, h.wF]; exact Lib.Ward.near hl
  have hc : 1 ≤ v.wF i * (1 + 2 * R) := one_le_mul_of_one_le_of_one_le wi (by linarith)
  have hwc : v.wF i ≤ v.wF i * (1 + 2 * R) := le_mul_of_one_le_right (by linarith) (by linarith)
  refine Lib.Ward.core_sm (W := Wc v) (D1 := fun l => Lib.Ward.dd (pF i) (pF (l 0)) * Lib.Ward.dd (pF i) (pF (l 1)))
    (D2 := fun l => Lib.Ward.dd (pF (l 2)) (pF (l 3)) * Lib.Ward.dd (pF (l 2)) (pF (l 4)))
    (V1 := fun l => v.S i (l 0) (l 1)) (V2 := fun l => v.S (l 2) (l 3) (l 4)) (c := v.wF i * (1 + 2 * R))
    (P := fun l => enorm4 (cent pF i l) ≤ 2 * R) (A := A) (k := k)
    (isWt_Wc hF) hA hc
    (fun l => one_le_mul_of_one_le_of_one_le (Lib.Ward.one_le_dd _ _) (Lib.Ward.one_le_dd _ _))
    (fun l => one_le_mul_of_one_le_of_one_le (Lib.Ward.one_le_dd _ _) (Lib.Ward.one_le_dd _ _)) (fun l hl => f0 l (not_le.1 hl))
    (fun l _ => hf l) (fun K => ?_) ⟨m, fun K => ?_⟩ fun l hl => ?_
  · obtain ⟨C, hC, k⟩ := hm K
    exact ⟨C * v.wF i ^ m, mul_nonneg hC (pow_nonneg (w0 i) m), fun l => k (i, l 0, l 1)⟩
  · obtain ⟨C, hC, k⟩ := hm K
    exact ⟨C, hC, fun l hl => (k (l 2, l 3, l 4)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (w0 _) (nr l hl) m) hC)⟩
  · have f1 := Lib.Ward.fac2 (Lib.Ward.one_le_dd (pF i) (pF (l 0))) (Lib.Ward.one_le_dd (pF i) (pF (l 1)))
    have f2 := Lib.Ward.fac2 (Lib.Ward.one_le_dd (pF (l 2)) (pF (l 3))) (Lib.Ward.one_le_dd (pF (l 2)) (pF (l 4)))
    exact Lib.Ward.five_le hc (one_le_mul_of_one_le_of_one_le (Lib.Ward.one_le_dd _ _) (Lib.Ward.one_le_dd _ _))
      (one_le_mul_of_one_le_of_one_le (Lib.Ward.one_le_dd _ _) (Lib.Ward.one_le_dd _ _)) (w0 _) (w0 _) (w0 _) (w0 _) (w0 _)
      ((h.FF i _).trans (mul_le_mul hwc f1.1 (d0 _ _) (by linarith)))
      ((h.FF i _).trans (mul_le_mul hwc f1.2 (d0 _ _) (by linarith))) (nr l hl)
      ((h.FF _ _).trans (mul_le_mul_of_nonneg_left f2.1 (w0 _)))
      ((h.FF _ _).trans (mul_le_mul_of_nonneg_left f2.2 (w0 _)))

theorem gh_w (hF : Lib.Ward.IsWt v.wF) (hGp : Lib.Ward.IsWt v.wG) {R : ℝ} (hR : 0 ≤ R) (i : F) {f : F × Gp × F × Gp × F → Lib.Ward.T3}
    {A : ℝ} {k : ℕ} (hA : 0 ≤ A) (f0 : ∀ p : F × Gp × F × Gp × F, 2 * R < enorm4 (pF i - pF p.1) → f p = 0)
    (hf : ∀ p, Lib.Ward.n3 (f p) ≤ Lib.Ward.n3 (v.D1 i p.2.2.1 p.2.2.2.1) * Lib.Ward.n3 (v.D1 p.1 p.2.2.2.2 p.2.1) * (A * Wg v p ^ k)) :
    Lib.Ward.Sm f := by
  obtain ⟨m, hm⟩ := h.D1
  have wi := h.F1 i
  have w0 : ∀ j, 0 ≤ v.wF j := fun j => zero_le_one.trans (h.F1 j)
  have g0 : ∀ j, 0 ≤ v.wG j := fun j => zero_le_one.trans (h.G1 j)
  have d0 : ∀ x y : Dir → ℝ, 0 ≤ Lib.Ward.dd x y := fun x y => zero_le_one.trans (Lib.Ward.one_le_dd x y)
  have hc : 1 ≤ v.wF i * (1 + 2 * R) := one_le_mul_of_one_le_of_one_le wi (by linarith)
  have hwc : v.wF i ≤ v.wF i * (1 + 2 * R) := le_mul_of_one_le_right (by linarith) (by linarith)
  have nr : ∀ p : F × Gp × F × Gp × F, enorm4 (pF i - pF p.1) ≤ 2 * R → v.wF p.1 ≤ v.wF i * (1 + 2 * R) :=
    fun p hp => (h.FF i p.1).trans (mul_le_mul_of_nonneg_left (by unfold Lib.Ward.dd; linarith) (w0 i))
  refine Lib.Ward.core_sm (W := Wg v) (D1 := fun p => Lib.Ward.dd (pF i) (pF p.2.2.1) * Lib.Ward.dd (pF i) (pG p.2.2.2.1))
    (D2 := fun p => Lib.Ward.dd (pF p.1) (pF p.2.2.2.2) * Lib.Ward.dd (pF p.1) (pG p.2.1))
    (V1 := fun p => v.D1 i p.2.2.1 p.2.2.2.1) (V2 := fun p => v.D1 p.1 p.2.2.2.2 p.2.1)
    (c := v.wF i * (1 + 2 * R)) (P := fun p => enorm4 (pF i - pF p.1) ≤ 2 * R) (A := A) (k := k)
    (isWt_Wg hF hGp) hA hc
    (fun l => one_le_mul_of_one_le_of_one_le (Lib.Ward.one_le_dd _ _) (Lib.Ward.one_le_dd _ _))
    (fun l => one_le_mul_of_one_le_of_one_le (Lib.Ward.one_le_dd _ _) (Lib.Ward.one_le_dd _ _)) (fun p hp => f0 p (not_le.1 hp))
    (fun p _ => hf p) (fun K => ?_) ⟨m, fun K => ?_⟩ fun p hp => ?_
  · obtain ⟨C, hC, k⟩ := hm K
    exact ⟨C * v.wF i ^ m, mul_nonneg hC (pow_nonneg (w0 i) m), fun p => k (i, p.2.2.1, p.2.2.2.1)⟩
  · obtain ⟨C, hC, k⟩ := hm K
    refine ⟨C, hC, fun p hp => (k (p.1, p.2.2.2.2, p.2.1)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (w0 _) ((nr p hp).trans (le_mul_of_one_le_right (by linarith) ?_)) m)
        hC)⟩
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (Lib.Ward.one_le_dd _ _) (Lib.Ward.one_le_dd _ _))
      (one_le_mul_of_one_le_of_one_le (Lib.Ward.one_le_dd _ _) (Lib.Ward.one_le_dd _ _))
  · have f1 := Lib.Ward.fac2 (Lib.Ward.one_le_dd (pF i) (pF p.2.2.1)) (Lib.Ward.one_le_dd (pF i) (pG p.2.2.2.1))
    have f2 := Lib.Ward.fac2 (Lib.Ward.one_le_dd (pF p.1) (pF p.2.2.2.2)) (Lib.Ward.one_le_dd (pF p.1) (pG p.2.1))
    have g1 := one_le_mul_of_one_le_of_one_le (Lib.Ward.one_le_dd (pF i) (pF p.2.2.1)) (Lib.Ward.one_le_dd (pF i) (pG p.2.2.2.1))
    have g2 := one_le_mul_of_one_le_of_one_le (Lib.Ward.one_le_dd (pF p.1) (pF p.2.2.2.2)) (Lib.Ward.one_le_dd (pF p.1) (pG p.2.1))
    have := Lib.Ward.five_le hc g1 g2 (w0 p.2.2.1) (g0 p.2.2.2.1) (w0 p.1) (w0 p.2.2.2.2) (g0 p.2.1)
      ((h.FF i _).trans (mul_le_mul hwc f1.1 (d0 _ _) (by linarith)))
      ((h.FG i _).trans (mul_le_mul hwc f1.2 (d0 _ _) (by linarith)))
      ((nr p hp).trans (le_mul_of_one_le_right (by linarith) (one_le_mul_of_one_le_of_one_le g1 g2)))
      ((h.FF _ _).trans (mul_le_mul_of_nonneg_left f2.1 (w0 _)))
      ((h.FG _ _).trans (mul_le_mul_of_nonneg_left f2.2 (w0 _)))
    exact (le_of_eq (by unfold Wg; ring)).trans this

end

end YMFlow.M3.Proofs.Reduction
