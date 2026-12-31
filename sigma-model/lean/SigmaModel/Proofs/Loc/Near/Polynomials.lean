module

public import SigmaModel.Proofs.Loc.Near.PolySeries
public import SigmaModel.Proofs.Loc.Near.Ambient
import Mathlib.Tactic.Linarith

/-! The five polynomial orders of the frozen exponent and its discarded
diameters in `LocDerivativeNear` (L2890 and L3002–L3008). -/

public section

namespace SigmaModel.LocNear

open LocSiteSums

variable {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ} (T : Periods G)

@[expose] noncomputable def polynomialPart (a : PolyCoef) (b : ℝ)
    (sym : Finset (Bool × Bool × Bool))
    (keep : (p : ℕ × ℕ) → G → (Fin p.2 → Site 0 0 × Site 0 0) → Prop)
    (q : Config G n) : ℝ :=
  ∑ p ∈ polyOrders, b ^ ((p.2 : ℤ) - p.1) * polygonOrder T a p sym (keep p) q

private theorem order_power_le {p : ℕ × ℕ} (hp : p ∈ polyOrders) {b : ℝ} (hb : 1 ≤ b) :
    b ^ ((p.2 : ℤ) - p.1) ≤ b := by
  have hh : (p.2 : ℤ) - p.1 ≤ 1 := by
    simp [polyOrders] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  simpa using zpow_le_zpow_right₀ hb hh

open Classical in
theorem polynomial_local (n r : ℕ) (σ : ℕ → ℕ → ℝ)
    (hs : ∀ p ∈ polyOrders, 0 < σ p.1 p.2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {G : Type} [Fintype G] [AddCommGroup G] (T : Periods G)
      (a : PolyCoef) (C_L : ℝ) (_ha : CoefBound a σ C_L)
      (b : ℝ) (_hb : 1 ≤ b) (sym : Finset (Bool × Bool × Bool))
      (keep : (p : ℕ × ℕ) → G → (Fin p.2 → Site 0 0 × Site 0 0) → Prop)
      (R : ℝ) (_hR : 0 ≤ R) (_hkeep : ∀ p ∈ polyOrders, ∀ o d, keep p o d → R ≤ polyLength d)
      (S : Finset G) (q : Config G n),
      ∃ f : (G → Amb n) → ℝ, ∃ t : ℝ, ContDiff ℝ r f ∧
        (∀ z : Config G n, (∀ x ∉ S, z x = q x) →
          polynomialPart T a b sym keep z = f (Bg.ambientConfig z) + t) ∧
        ∀ z : G → Amb n, ∀ j ≤ r,
          ‖iteratedFDeriv ℝ j f z‖ ≤ C * S.card * C_L *
            Real.exp (-c * R) * (18 : ℝ) ^ j * b := by
  obtain ⟨C, hC, h⟩ := polygon_order_local n r
  have hne : polyOrders.Nonempty := ⟨(1, 2), by simp [polyOrders]⟩
  let c := polyOrders.inf' hne (fun p => σ p.1 p.2)
  have hc : 0 < c := (Finset.lt_inf'_iff _).mpr hs
  refine ⟨5 * C, c, by positivity, hc, ?_⟩
  intro G _ _ T a CL ha b hb sym keep R hR hkeep S q
  have hCL : 0 ≤ CL := by simpa using (ha (1, 2) (by simp [polyOrders])).2 ∅
  choose f t hf he hj using fun (p : {p // p ∈ polyOrders}) =>
    h T a σ CL ha p.1 p.2 sym (keep p.1) R (hkeep p.1 p.2) S q
  let f' := fun z : G → Amb n => ∑ p : {p // p ∈ polyOrders},
    b ^ ((p.1.2 : ℤ) - p.1.1) * f p z
  let t' := ∑ p : {p // p ∈ polyOrders}, b ^ ((p.1.2 : ℤ) - p.1.1) * t p
  have hcast (p : {p // p ∈ polyOrders}) : (0 : ℝ) ≤ b ^ ((p.1.2 : ℤ) - p.1.1) :=
    zpow_nonneg (zero_le_one.trans hb) _
  have hfs (p : {p // p ∈ polyOrders}) :
      ContDiff ℝ r (fun z => b ^ ((p.1.2 : ℤ) - p.1.1) * f p z) :=
    contDiff_const.mul (hf p)
  refine ⟨f', t', ContDiff.sum fun p _ => hfs p, ?_, ?_⟩
  · intro z hz
    rw [polynomialPart, ← Finset.sum_attach]
    simp only [he _ z hz, mul_add, Finset.sum_add_distrib, f', t', Finset.attach_eq_univ]
  · intro z j hj'
    have hjr : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj'
    unfold f'
    rw [iteratedFDeriv_fun_sum_apply (fun p _ => (hfs p).contDiffAt.of_le hjr)]
    refine (norm_sum_le _ _).trans ?_
    have hterm (p : {p // p ∈ polyOrders}) :
        ‖iteratedFDeriv ℝ j (fun z => b ^ ((p.1.2 : ℤ) - p.1.1) * f p z) z‖ ≤
          C * S.card * CL * Real.exp (-c * R) * (18 : ℝ) ^ j * b := by
      change ‖iteratedFDeriv ℝ j (fun z => b ^ ((p.1.2 : ℤ) - p.1.1) • f p z) z‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply' ((hf p).contDiffAt.of_le hjr),
        norm_smul, Real.norm_of_nonneg (hcast p)]
      refine (mul_le_mul_of_nonneg_left (hj p z j hj') (hcast p)).trans ?_
      calc
        _ ≤ b * (C * S.card * CL * Real.exp (-σ p.1.1 p.1.2 * R) * (18 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_right (order_power_le p.2 hb) (by positivity)
        _ ≤ b * (C * S.card * CL * Real.exp (-c * R) * (18 : ℝ) ^ j) := by
          gcongr
          exact Finset.inf'_le _ p.2
        _ = _ := by ring
    refine (Finset.sum_le_sum fun p _ => hterm p).trans_eq ?_
    have hc' : Fintype.card {p // p ∈ polyOrders} = 5 := by decide
    rw [Finset.sum_const, Finset.card_univ, hc', nsmul_eq_mul]
    push_cast
    ring

omit [Fintype G] in
open Classical in
private theorem polygon_series_summable {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ}
    (ha : CoefBound a σ C) {p : ℕ × ℕ} (hp : p ∈ polyOrders)
    (sym : Finset (Bool × Bool × Bool)) (keep : G → (Fin p.2 → Site 0 0 × Site 0 0) → Prop)
    (o : G) (q : Config G n) :
    Summable (fun d => if keep o d
      then a p.1 p.2 d * polyTermOn sym d (toPlane (T.lift o)) (T.extend q) else 0) := by
  let W := fun d : Fin p.2 → Site 0 0 × Site 0 0 =>
    |a p.1 p.2 d| * ((displacementFactor d) ^ 3 * Real.exp (σ p.1 p.2 * polyLength d))
  have hW : Summable W := (weighted_polygon_budget ha hp).1
  refine (hW.mul_left 2).of_norm_bounded fun d => ?_
  have hD₀ : 0 ≤ displacementFactor d := zero_le_one.trans (displacement_one_le d)
  split_ifs with hd
  · rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul_of_nonneg_left (polyTermOn_bound _ _ _ _) (abs_nonneg _)).trans ?_
    have hD : displacementFactor d ≤ displacementFactor d ^ 3 := by
      simpa only [pow_one] using
        pow_le_pow_right₀ (displacement_one_le d) (show 1 ≤ 3 by decide)
    have he := Real.one_le_exp (by
      have hσ := (ha p hp).1
      unfold polyLength
      positivity : 0 ≤ σ p.1 p.2 * polyLength d)
    dsimp [W]
    rw [mul_left_comm 2]
    gcongr
    exact hD.trans (le_mul_of_one_le_right (by positivity) he)
  · rw [norm_zero]
    dsimp [W]
    positivity

open Classical in
theorem polynomial_partition {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ}
    (ha : CoefBound a σ C) (b : ℝ) (sym : Finset (Bool × Bool × Bool))
    (keep test : (p : ℕ × ℕ) → G → (Fin p.2 → Site 0 0 × Site 0 0) → Prop)
    (q : Config G n) :
    polynomialPart T a b sym keep q =
      polynomialPart T a b sym (fun p o d => keep p o d ∧ test p o d) q +
        polynomialPart T a b sym (fun p o d => keep p o d ∧ ¬ test p o d) q := by
  unfold polynomialPart
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← mul_add]
  congr 1
  unfold polygonOrder
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [← (polygon_series_summable T ha hp sym (fun o d => keep p o d ∧ test p o d) o q).tsum_add
    (polygon_series_summable T ha hp sym (fun o d => keep p o d ∧ ¬ test p o d) o q)]
  refine tsum_congr fun d => ?_
  by_cases h : keep p o d <;> by_cases ht : test p o d <;> simp [h, ht]

end SigmaModel.LocNear
