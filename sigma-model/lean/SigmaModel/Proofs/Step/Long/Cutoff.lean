module

public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
public import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff
public import SigmaModel.Proofs.Tools.Jet.Products

/-! Cutoff jet estimates for MovedLong (L1818–L1823, L1875–L1878).
Since the undifferentiated factors lie in [0,1], the finite product has polynomial cost. -/

public section

namespace SigmaModel.MovedLongAux

open LiftFlatScore LocDerivative

/-- A differentiated cutoff pays a polynomial in the inverse width of its transition. -/
theorem cutoff_budget : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
      {f : D → ℝ} {x : D} {A a b v : ℝ},
      0 < v → v ≤ 1 → v ≤ b - a → LiftFlatScore.JetAt 8 f x A →
      let c := fun t => Bg.descendingCutoff a b (f t)
      ContDiffAt ℝ 8 c x ∧ ∀ j ≤ 8,
        ‖iteratedFDeriv ℝ j c x‖ ≤ (C * v⁻¹ ^ 8 * (max 1 A) ^ 8) ^ j := by
  classical
  have hs (j : Fin 9) := Bg.RescaledCutoff.proof j
  choose c hc h using hs
  let J : ℝ := 1 + ∑ j, c j
  have hJ : 1 ≤ J := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (hc j).le)
  refine ⟨40320 * J, by linarith, ?_⟩
  intro D _ _ f x A a b v hv hv' hvw hf g
  have hab : a < b := by linarith
  have h0 := h (0 : Fin 9) a b hab
  have hg : LiftFlatScore.JetAt 8 (Bg.descendingCutoff a b) (f x) (J * v⁻¹ ^ 8) := by
    refine ⟨h0.1.contDiffAt.of_le (by simp), fun j hj => ?_⟩
    let i : Fin 9 := ⟨j, by omega⟩
    have hi := (h i a b hab).2.2.2.2 (f x)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    have hci : c i ≤ J := by
      have hs := Finset.single_le_sum (f := c) (s := Finset.univ)
        (fun j _ => (hc j).le) (Finset.mem_univ i)
      dsimp [J]
      linarith
    refine hi.trans ?_
    have hpow : (b - a)⁻¹ ^ j ≤ v⁻¹ ^ 8 := by
      have ha : (b-a)⁻¹ ≤ v⁻¹ := inv_anti₀ hv hvw
      have hv₁ : 1 ≤ v⁻¹ := one_le_inv₀ hv |>.2 hv'
      exact (pow_le_pow_left₀ (by positivity : 0 ≤ (b-a)⁻¹) ha j).trans
        (pow_le_pow_right₀ hv₁ hj)
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul hci hpow (by positivity) (by linarith)
  have hmain := hf.comp hg
  let R := 40320 * J * v⁻¹ ^ 8 * (max 1 A) ^ 8
  have hR : 1 ≤ R := by
    dsimp [R]
    have h₁ : 1 ≤ v⁻¹ := one_le_inv₀ hv |>.2 hv'
    have h₂ : 1 ≤ v⁻¹ ^ 8 := by simpa using one_le_pow₀ (n := 8) h₁
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith) h₂) (one_le_pow₀ (le_max_left _ _))
  refine ⟨hmain.smooth, fun j hj => ?_⟩
  by_cases hj₀ : j = 0
  · subst j
    rw [norm_iteratedFDeriv_zero, pow_zero, Real.norm_eq_abs]
    exact (abs_of_nonneg (h0.2.1 _).1).trans_le (h0.2.1 _).2
  · have hbound : ‖iteratedFDeriv ℝ j g x‖ ≤ R := by
      refine (hmain.norm_le j hj).trans_eq ?_
      dsimp [R]
      change (40320 : ℝ) * (J * v⁻¹ ^ 8) * (max 1 A) ^ 8 = _
      ring
    exact hbound.trans (by
      change R ≤ R ^ j
      exact le_self_pow₀ hR (Nat.pos_of_ne_zero hj₀).ne')

/-- For a finite collection of cutoffs the jet is bounded by a polynomial of the count
and the largest derivative rate. -/
theorem cutoff_product {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {x : D} (S : Finset I) (f : I → D → ℝ) (B : ℝ) (hB : 1 ≤ B)
    (hs : ∀ i ∈ S, ContDiffAt ℝ 8 (f i) x)
    (hb : ∀ i ∈ S, ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (f i) x‖ ≤ B ^ j) :
    LiftFlatScore.JetAt 8 (fun z => ∏ i ∈ S, f i z) x (((1 + S.card) * B) ^ 8) := by
  have h := Tools.jetBound_finset_prod_at S hs (a := fun _ => 1) (B := fun _ => B)
    (fun _ _ => zero_le_one.trans hB) (fun i hi j hj => by simpa using hb i hi j hj)
  refine ⟨h.1, fun j hj => ?_⟩
  have h' := h.2 j hj
  simp only [Finset.prod_const_one, Finset.sum_const, one_mul, nsmul_eq_mul] at h'
  exact h'.trans ((pow_le_pow_left₀ (by positivity) (by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) S.card) (zero_le_one.trans hB)]) j).trans
    (pow_le_pow_right₀
      (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (Nat.cast_nonneg _)) hB) hj))

end SigmaModel.MovedLongAux


