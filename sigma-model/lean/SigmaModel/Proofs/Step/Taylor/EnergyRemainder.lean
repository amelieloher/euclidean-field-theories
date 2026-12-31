module

public import SigmaModel.Proofs.Step.Taylor.SpinRemainder

/-! Sixth-order chord energy remainder in ModelTaylor (L2081–L2086). -/

public section

namespace SigmaModel.ModelTaylorAux

open Tools

/-- The bilinear chord energy is its tangent product plus the quadratic-normal product,
with a remainder containing six small chord factors, through any fixed jet order. -/
theorem chord_energy_remainder (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {G J : Type} {n : ℕ} {u B : ℝ} {V : Config G n}
      (e : Config G n → Sph n) (f : J → Config G n → Sph n),
      0 ≤ B → B ≤ 1 →
      (∀ i, JetAt r u (fun v => (f i v : Amb n) - e v) V B) →
      ∀ a b c d : J,
        JetAt r u (fun v =>
          inner ℝ ((f b v : Amb n) - f a v) ((f d v : Amb n) - f c v) -
          inner ℝ (tang (e v : Amb n) (f b v) - tang (e v : Amb n) (f a v))
            (tang (e v : Amb n) (f d v) - tang (e v : Amb n) (f c v)) -
          ((‖tang (e v : Amb n) (f a v)‖ ^ 2 -
            ‖tang (e v : Amb n) (f b v)‖ ^ 2) / 2) *
          ((‖tang (e v : Amb n) (f c v)‖ ^ 2 -
            ‖tang (e v : Amb n) (f d v)‖ ^ 2) / 2)) V (C * B ^ 6) := by
  let Q : ℝ := 2 ^ r * (((r : ℝ) + 1) ^ r) ^ 2
  let C := Q * (Q ^ 3 / 4) * (2 * Q + Q ^ 3 / 4)
  refine ⟨C, by dsimp [C, Q]; positivity, ?_⟩
  intro G J n u B V e f hB hB₁ hf a b c d
  let N (i : J) (v : Config G n) := inner ℝ (e v : Amb n) (f i v : Amb n) - 1
  let P (i : J) (v : Config G n) := -‖tang (e v : Amb n) (f i v)‖ ^ 2 / 2
  let D (i : J) (v : Config G n) := N i v - P i v
  have hN (i : J) : JetAt r u (N i) V (Q * B ^ 2 / 2) :=
    moving_normal_jet e (f i) (hf i)
  have hD (i : J) : JetAt r u (D i) V (Q ^ 3 * B ^ 4 / 8) := by
    have he : D i = fun v => inner ℝ (e v : Amb n) (f i v : Amb n) - 1 +
        inner ℝ (tang (e v : Amb n) (f i v)) (tang (e v : Amb n) (f i v)) / 2 := by
      funext v
      simp only [D, N, P, real_inner_self_eq_norm_sq]
      ring
    rw [he]
    exact moving_normal_remainder_jet e (f i) (hf i)
  have hP (i : J) : JetAt r u (P i) V ((Q / 2 + Q ^ 3 / 8) * B ^ 2) := by
    have he : P i = fun v => N i v - D i v := by funext v; simp [D]
    rw [he]
    apply jetAt_mono (jetAt_sub (hN i) (hD i))
    have hb : B ^ 4 ≤ B ^ 2 := pow_le_pow_of_le_one hB hB₁ (by decide : 2 ≤ 4)
    calc
      _ ≤ Q * B ^ 2 / 2 + Q ^ 3 * B ^ 2 / 8 := by gcongr
      _ = _ := by ring
  have h₁ := jetAt_mul (jetAt_sub (hD b) (hD a)) (jetAt_sub (hN d) (hN c))
  have h₂ := jetAt_mul (jetAt_sub (hP b) (hP a)) (jetAt_sub (hD d) (hD c))
  have h := jetAt_add h₁ h₂
  have he : (fun v =>
      inner ℝ ((f b v : Amb n) - f a v) ((f d v : Amb n) - f c v) -
        inner ℝ (tang (e v : Amb n) (f b v) - tang (e v : Amb n) (f a v))
          (tang (e v : Amb n) (f d v) - tang (e v : Amb n) (f c v)) -
        ((‖tang (e v : Amb n) (f a v)‖ ^ 2 -
          ‖tang (e v : Amb n) (f b v)‖ ^ 2) / 2) *
        ((‖tang (e v : Amb n) (f c v)‖ ^ 2 -
          ‖tang (e v : Amb n) (f d v)‖ ^ 2) / 2)) =
      fun v => (D b v - D a v) * (N d v - N c v) +
        (P b v - P a v) * (D d v - D c v) := by
    funext v
    rw [chord_inner_split (e v) (f a v) (f b v) (f c v) (f d v)]
    simp only [N, P, D]
    ring
  rw [he]
  apply jetAt_mono h
  dsimp [Q, C]
  exact le_of_eq (by ring)

end SigmaModel.ModelTaylorAux
