module

public import YMFlow.M3.Proofs.Retained.Lim
public import Mathlib.Data.Fintype.Pi

/-!
# x.retained, stage E2: vertices along a sequence of tori

`VL S V V'`: the vertices `V m` of `d` labels have an exponential decay in the distances of their labels, they grow more slowly than every
exponential, and they converge at every tuple of labels to `V'`. `VL.of_fin`: a convergent family which lives on finitely many labels is
of this class. `VL.ker`, `VL.v3`, `VL.v4`: the classes of `Lim` for two, three and four labels.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace YMFlow.M3.Proofs.Retained

open YMFlow YMFlow.Lib.Ward YMFlow.Lib.Critical VX

variable {L : ℕ → ℕ+} {I : Type} {J : ℕ → Type} (S : Sys L I J) {d : ℕ}

/-- The distance of the labels to the origin. -/
def npS (m : ℕ) (is : Fin d → J m) : ℝ := ∑ r, S.nT m (is r)

/-- The distances of the labels. -/
def ndS (m : ℕ) (is : Fin d → J m) : ℝ := ∑ r, ∑ r', dT S S m (is r) (is r')

/-- The vertices with `d` labels. -/
structure VL (V : ∀ m, (Fin d → J m) → T3) (V' : (Fin d → I) → T3) : Prop where
  bd : ∃ κ : ℝ, 0 < κ ∧ ∀ θ : ℝ, 0 < θ → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop, ∀ is, n3 (V m is) ≤ C * Real.exp (θ * npS S m is - κ * ndS S m is)
  lim : ∀ is, Tendsto (fun m => V m fun r => S.pr m (is r)) atTop (𝓝 (V' is))

variable {S}

theorem ndS_nonneg (m : ℕ) (is : Fin d → J m) : 0 ≤ ndS S m is :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => dT_nonneg _ _ _ _ _

section Small

variable {V' : I → I → T3} {V : ∀ m, J m → J m → T3}

theorem ndS_le {m : ℕ} (is : Fin d → J m) (r₀ : Fin d) : ∑ r, dT S S m (is r₀) (is r) ≤ ndS S m is :=
  Finset.single_le_sum (f := fun r => ∑ r', dT S S m (is r) (is r')) (fun _ _ => Finset.sum_nonneg fun _ _ => dT_nonneg _ _ _ _ _)
    (Finset.mem_univ r₀)

/-- All labels are near the first one. -/
theorem npS_le {m : ℕ} (is : Fin d → J m) (r₀ : Fin d) : npS S m is ≤ d * S.nT m (is r₀) + ∑ r, dT S S m (is r₀) (is r) := by
  have h : ∀ r, S.nT m (is r) ≤ S.nT m (is r₀) + dT S S m (is r₀) (is r) := fun r => nT_tri S m _ _
  refine (Finset.sum_le_sum fun r _ => h r).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The bound from the first label. -/
theorem VL.bd0 {d : ℕ} {V : ∀ m, (Fin (d + 1) → J m) → T3} {V' : (Fin (d + 1) → I) → T3} (h : VL S V V') : ∃ κ : ℝ, 0 < κ ∧ ∀ θ : ℝ, 0 < θ →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop, ∀ is, n3 (V m is) ≤ C * Real.exp (θ * S.nT m (is 0) - κ * ∑ r, dT S S m (is 0) (is r)) := by
  obtain ⟨κ, hκ, h1⟩ := h.bd
  refine ⟨κ / 2, half_pos hκ, fun θ hθ => ?_⟩
  set θ' := min (θ / (d + 1 : ℕ)) (κ / 2)
  have hd : (0 : ℝ) < (d + 1 : ℕ) := by positivity
  have hθ' : 0 < θ' := lt_min (div_pos hθ hd) (half_pos hκ)
  obtain ⟨C, hC, h2⟩ := h1 θ' hθ'
  refine ⟨C, hC, h2.mono fun m hm is => (hm is).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)⟩
  have a1 := mul_le_mul_of_nonneg_left (npS_le (S := S) is 0) hθ'.le
  have a2 := mul_le_mul_of_nonneg_left (ndS_le (S := S) is 0) hκ.le
  have a3 : θ' * ((d + 1 : ℕ) * S.nT m (is 0)) ≤ θ * S.nT m (is 0) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hd).1 (min_le_left _ _)) (S.nT_nonneg _ _)
  have a4 : θ' * ∑ r, dT S S m (is 0) (is r) ≤ κ / 2 * ∑ r, dT S S m (is 0) (is r) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (Finset.sum_nonneg fun _ _ => dT_nonneg _ _ _ _ _)
  linarith

/-- **Two labels.** -/
theorem VL.ker {V : ∀ m, (Fin 2 → J m) → T3} {V' : (Fin 2 → I) → T3} (h : VL S V V') : KerL S (fun m a b => V m ![a, b]) fun a b => V' ![a, b] where
  bd := by
    obtain ⟨κ, hκ, h1⟩ := h.bd0
    refine ⟨κ, hκ, fun θ hθ => ?_⟩
    obtain ⟨C, hC, h2⟩ := h1 θ hθ
    refine ⟨C, hC, h2.mono fun m hm a b => (hm ![a, b]).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)⟩
    have := mul_nonneg hκ.le (dT_self_nonneg S m a a)
    have e : (∑ r : Fin (1 + 1), dT S S m (![a, b] 0) (![a, b] r)) = dT S S m a a + dT S S m a b :=
      Fin.sum_univ_two fun r : Fin 2 => dT S S m (![a, b] 0) (![a, b] r)
    rw [e]
    show θ * S.nT m a - κ * (dT S S m a a + dT S S m a b) ≤ _
    linarith
  lim a b := by
    refine (h.lim ![a, b]).congr fun m => congrArg (V m) (funext fun r => ?_)
    fin_cases r <;> rfl

/-- **Three labels.** -/
theorem VL.v3 {V : ∀ m, (Fin 3 → J m) → T3} {V' : (Fin 3 → I) → T3} (h : VL S V V') :
    V3L S (fun m k a b => V m ![k, a, b]) fun k a b => V' ![k, a, b] where
  bd := by
    obtain ⟨κ, hκ, h1⟩ := h.bd0
    refine ⟨κ, hκ, fun θ hθ => ?_⟩
    obtain ⟨C, hC, h2⟩ := h1 θ hθ
    refine ⟨C, hC, h2.mono fun m hm k a b => (hm ![k, a, b]).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)⟩
    have := mul_nonneg hκ.le (dT_self_nonneg S m k k)
    rw [Fin.sum_univ_three]
    show θ * S.nT m k - κ * (dT S S m k k + dT S S m k a + dT S S m k b) ≤ _
    linarith
  lim k a b := by
    refine (h.lim ![k, a, b]).congr fun m => congrArg (V m) (funext fun r => ?_)
    fin_cases r <;> rfl

/-- **Four labels.** -/
theorem VL.v4 {V : ∀ m, (Fin 4 → J m) → T3} {V' : (Fin 4 → I) → T3} (h : VL S V V') :
    V4L S (fun m k l a b => V m ![k, l, a, b]) fun k l a b => V' ![k, l, a, b] where
  bd := by
    obtain ⟨κ, hκ, h1⟩ := h.bd0
    refine ⟨κ, hκ, fun θ hθ => ?_⟩
    obtain ⟨C, hC, h2⟩ := h1 θ hθ
    refine ⟨C, hC, h2.mono fun m hm k l a b => (hm ![k, l, a, b]).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)⟩
    have := mul_nonneg hκ.le (dT_self_nonneg S m k k)
    rw [Fin.sum_univ_four]
    show θ * S.nT m k - κ * (dT S S m k k + dT S S m k l + dT S S m k a + dT S S m k b) ≤ _
    linarith
  lim k l a b := by
    refine (h.lim ![k, l, a, b]).congr fun m => congrArg (V m) (funext fun r => ?_)
    fin_cases r <;> rfl

end Small

end YMFlow.M3.Proofs.Retained
