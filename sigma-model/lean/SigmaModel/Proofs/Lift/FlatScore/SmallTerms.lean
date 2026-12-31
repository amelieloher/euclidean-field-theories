module

public import SigmaModel.Proofs.Lift.FlatScore.ChartData
public import SigmaModel.Proofs.Lift.FlatScore.KineticDefect
public import SigmaModel.Proofs.Lift.FlatScore.PolynomialJets
public import SigmaModel.Proofs.Lift.FlatScore.ScalarJets

/-!
# The area and polynomial terms of the flat score

The log-area term of L3877 and L3900 is quadratic in the noise scale. The
explicit polynomials in L3892 cost at most one inverse power of the strength.
-/

@[expose] public section

open Filter

namespace SigmaModel.LiftFlatScore

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

def chartArea (e : Sph n) (p : D.CommonCoords) : ℝ :=
  ∑ x, Real.log (1 - spinNoise D.strength ^ 2 * ‖clippedTangent D e p x‖ ^ 2) / 2

theorem area_jets (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (D : LiftStepData n L)
    (e : Sph n) (p : D.CommonCoords), 1 ≤ Real.log D.strength → 1 ≤ D.strength →
    |scale D| ≤ 1 / 16 → coherent D e p →
    JetAt 5 (chartArea D e) p (4 * (L : ℝ) ^ 2 * C *
      D.strength⁻¹ * Real.log D.strength ^ 200) := by
  obtain ⟨A, hA, hclip⟩ := inputClip_jets n 5
  let B := 2 ^ (5 : ℕ) * A * A
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hA) hA
  obtain ⟨C, hC, hlog⟩ := log_one_sub_jets B hB
  refine ⟨C, hC, ?_⟩
  intro L _ D e p hs hb ht hc
  let t := scale D
  let f := fun x q => ‖inputClip D e x q‖ ^ 2
  have hsmall : t ^ 2 ≤ 1 / 256 := by nlinarith [sq_abs t, abs_nonneg t]
  have hF (x : Fine D) : JetAt 5 (fun q => Real.log (1 - t ^ 2 * f x q) / 2) p
      (C * t ^ 2) := by
    have hc := hclip L D e x p hs
    have hf : JetAt 5 (f x) p B := by simpa [f, B, real_inner_self_eq_norm_sq] using hc.inner hc
    have hval : f x p ≤ 4 := by
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_unitClip_le (inputRaw D e x p)) 2).trans_eq
        (by norm_num)
    have hz : t ^ 2 * f x p ≤ 1 / 2 :=
      (mul_le_mul hsmall hval (by dsimp [f]; positivity) (by norm_num)).trans (by norm_num)
    have h := hlog hf (sq_nonneg t) (hsmall.trans (by norm_num)) (by dsimp [f]; positivity) hz
    simp only [div_eq_inv_mul]
    refine (h.smul (2 : ℝ)⁻¹).mono (mul_le_of_le_one_left (by positivity) ?_)
    norm_num
  have hsum := JetAt.sum Finset.univ (fun x _ => hF x)
  have heq : chartArea D e =ᶠ[nhds p] fun q => ∑ x, Real.log (1 - t ^ 2 * f x q) / 2 := by
    filter_upwards [coherent_at D hc] with q hq
    unfold chartArea
    refine Finset.sum_congr rfl fun x _ => ?_
    have hclip' : clippedTangent D e q x = radius D • modelTangent D e x q :=
      modelTangent_eq D (zero_lt_one.trans_le hs) (hq _)
    rw [hclip', norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      modelTangent_norm D (zero_lt_one.trans_le hs) (hq _)]
    dsimp [f, t, scale]
    rw [mul_pow, mul_assoc]
  refine (hsum.congr heq).mono ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (sites_card_bound L hs) (by positivity)).trans_eq ?_
  dsimp [t, scale]
  rw [mul_pow, spinNoise_sq (zero_lt_one.trans_le hb)]
  dsimp [radius]
  ring_nf

private theorem poly_scale_le {b R : ℝ} (hb : 1 ≤ b) (hR : 1 ≤ R) {j : ℕ × ℕ}
    (hj : j ∈ polyOrders) :
    b ^ ((j.2 : ℤ) - j.1) * (spinNoise b * R) ^ (2 * j.2) ≤ b⁻¹ * R ^ 6 := by
  rw [mul_pow, pow_mul (spinNoise b), spinNoise_sq (zero_lt_one.trans_le hb)]
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hb'' : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
  have hi : ∀ k : ℕ, 1 ≤ k → (b⁻¹) ^ k ≤ b⁻¹ := fun k hk =>
    calc
      _ = b⁻¹ * (b⁻¹) ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hb'')
  have hr : ∀ k : ℕ, k ≤ 6 → R ^ k ≤ R ^ 6 := fun _ => pow_le_pow_right₀ hR
  simp [polyOrders] at hj
  have hcoef (p : ℕ × ℕ) (hp : p = (1, 2) ∨ p = (1, 1) ∨ p = (2, 3) ∨
      p = (2, 2) ∨ p = (2, 1)) :
      b ^ ((p.2 : ℤ) - p.1) * ((b⁻¹) ^ p.2 * R ^ (2 * p.2)) =
        (b⁻¹) ^ p.1 * R ^ (2 * p.2) := by
    rcases hp with h | h | h | h | h <;> subst p <;> norm_num <;> field_simp [hb'.ne']
  rw [hcoef j hj]
  have hj₁ : 1 ≤ j.1 := by rcases hj with h | h | h | h | h <;> simp [h]
  have hj₂ : 2 * j.2 ≤ 6 := by rcases hj with h | h | h | h | h <;> simp [h]
  exact mul_le_mul (hi _ hj₁) (hr _ hj₂) (by positivity) (by positivity)

theorem polynomial_jets (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n L : ℕ} [NeZero L] (D : LiftStepData n L) (σ : ℕ → ℕ → ℝ)
      {B : ℝ}, 0 ≤ B → CoefBound (D.rules.poly D.level) σ B →
      ∀ (e : Sph n) (p : D.CommonCoords), 1 ≤ Real.log D.strength → 1 ≤ D.strength →
      0 ≤ scale D → |scale D| * 2 ≤ 1 → coherent D e p →
      (∀ x, JetAt 5 (inputOffset D e x) p A ∧
        JetAt 5 (fun u => ((D.commonRead e u).1 x : Amb n)) p A) →
      JetAt 5 (fun u => LiftActionPart.value D .poly (D.commonRead e u).1 (D.commonRead e u).2) p
        (4 * (L : ℝ) ^ 2 * C * B * D.strength⁻¹ * Real.log D.strength ^ 440) := by
  obtain ⟨C, hC, hpoly⟩ := polynomial_anchor_jets A hA
  refine ⟨5 * C, by positivity, ?_⟩
  intro n L _ D σ B hB ha e p hs hb ht ht₁ hc hq
  let s := Real.log D.strength
  let R := radius D
  let T := (liftAux L D.strength).per 0
  let q := fun u x => (D.commonRead e u).1 (T.proj (toLattice x))
  let ξ := fun u x => inputOffset D e (T.proj (toLattice x)) u
  let K := D.strength⁻¹ * R ^ 6 * C * B
  have heq : ∀ᶠ u in nhds p, ∀ x, (q u x : Amb n) = e + scale D • ξ u x :=
    (coherent_at D hc).mono fun u hu x =>
      actual_readout D (zero_lt_one.trans_le hs) ht₁ hu _
  let f := fun (o : Fine D) (j : ℕ × ℕ) (u : D.CommonCoords) => D.strength ^ ((j.2 : ℤ) - j.1) *
    ∑' d : Fin j.2 → Site 0 0 × Site 0 0,
      if (∑ i, (euclNorm (toLattice (d i).1) + euclNorm (toLattice (d i).2))) ≤ (1 + s) ^ 5
      then D.rules.poly D.level j.1 j.2 d * polyTermOn D.rules.sym d (toPlane (T.lift o)) (q u)
      else 0
  have hF o j (hj : j ∈ polyOrders) : JetAt 5 (f o j) p K := by
    refine (hpoly D.rules.sym (D.rules.poly D.level) σ (toPlane (T.lift o)) ht hb heq
      (fun x => (hq _).2) (fun x => (hq _).1) ha j hj).mono ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hC.le) hB
    exact poly_scale_le hb (one_le_pow₀ hs) hj
  have hp : JetAt 5 (fun u => ∑ o, ∑ j ∈ polyOrders, f o j u) p
      ((Fintype.card (Fine D) : ℝ) * (5 * K)) := by
    have h := JetAt.sum Finset.univ (fun o _ => JetAt.sum polyOrders (hF o))
    have hcard : polyOrders.card = 5 := by decide
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] using h
  have he : (fun u => LiftActionPart.value D .poly (D.commonRead e u).1 (D.commonRead e u).2) =
      fun u => ∑ o, ∑ j ∈ polyOrders, f o j u := by
    funext u
    simp only [LiftActionPart.value, spinActionFold, spinActionMain, add_sub_cancel_left]
    rfl
  rw [he]
  refine hp.mono ((mul_le_mul_of_nonneg_right (sites_card_bound L hs) (by positivity)).trans_eq ?_)
  dsimp [R, radius, K]
  ring_nf

end

end SigmaModel.LiftFlatScore
