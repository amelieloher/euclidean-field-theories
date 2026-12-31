module

public import Phi44Eps.Defs.S10.Weights
public import Phi44Eps.Proofs.S10.Compare.Point
public import Phi44Eps.Statements.S9.LinearEquation
import Phi44Eps.Proofs.S10.Compare.Weighted

/-!
# The norms of the differences for a weight, and the linear equation

Paper `paper/phi44eps.tex`, lines 3694–3706. A `Setting` is a situation of Proposition 10.5 with a weight and with the bounds of Theorem 9.10. `Dom X Y` says that `X ≤ A Y` for all settings, with one constant `A`.
The initial values are bounded by `𝓘`, and the linear equation gives `‖T₅‖_w + ‖T₆‖_w ≤ C ε (𝓘 + Σ)`, `‖T₇‖_w + ‖T₈‖_w ≤ C ε² (𝓘 + Σ)` and `Σ ≤ C (𝓘 + ‖base‖_w)`, where `Σ` is the norm of `∑_{ℓ ≤ 8} ‖T_ℓ‖`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Compare

/-! ### Domination -/

section Dom

variable {κ : Type*}

/-- `X ≤ A Y` with one constant. -/
@[expose] def Dom (X Y : κ → ℝ≥0∞) : Prop := ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ i, X i ≤ A * Y i

variable {X X' Y Z : κ → ℝ≥0∞}

theorem Dom.of_le (h : ∀ i, X i ≤ Y i) : Dom X Y := ⟨1, ENNReal.one_ne_top, fun i => by rw [one_mul]; exact h i⟩

theorem Dom.trans (h : Dom X Y) (h' : Dom Y Z) : Dom X Z := by
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨B, hB, h'⟩ := h'
  exact ⟨A * B, by finiteness, fun i => (h i).trans (by rw [mul_assoc]; exact mul_le_mul' le_rfl (h' i))⟩

theorem Dom.add (h : Dom X Z) (h' : Dom X' Z) : Dom (fun i => X i + X' i) Z := by
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨B, hB, h'⟩ := h'
  exact ⟨A + B, by finiteness, fun i => (add_le_add (h i) (h' i)).trans_eq (add_mul _ _ _).symm⟩

theorem Dom.mul (f : κ → ℝ≥0∞) (h : Dom X Y) : Dom (fun i => f i * X i) fun i => f i * Y i := by
  obtain ⟨A, hA, h⟩ := h
  exact ⟨A, hA, fun i => (mul_le_mul' le_rfl (h i)).trans_eq (mul_left_comm _ _ _)⟩

theorem Dom.const_mul {B : ℝ≥0∞} (hB : B ≠ ⊤) (h : Dom X Y) : Dom (fun i => B * X i) Y := by
  obtain ⟨A, hA, h⟩ := h
  exact ⟨B * A, by finiteness, fun i => (mul_le_mul' le_rfl (h i)).trans_eq (mul_assoc _ _ _).symm⟩

theorem Dom.sum {σ : Type*} (s : Finset σ) {X : σ → κ → ℝ≥0∞} (h : ∀ k ∈ s, Dom (X k) Y) : Dom (fun i => ∑ k ∈ s, X k i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, ENNReal.zero_ne_top, fun i => by simp⟩
  | insert k s hk ih =>
    simp only [sum_insert hk]
    exact (h k (mem_insert_self _ _)).add (ih fun k' hk' => h k' (mem_insert_of_mem hk'))

end Dom

/-! ### Settings -/

/-- `dist_R`, in terms of the differences. -/
@[expose] noncomputable def Duo.dist {C : ℝ≥0∞} (D : Duo C) (R : ℝ) : ℝ≥0∞ :=
  D.dy R + D.dp R + ∑ l ∈ Icc 1 4, Duo.dt l D R + (ENNReal.ofReal D.ε)⁻¹ * (D.d4 R + Duo.dt 5 D R + Duo.dt 6 D R) + (ENNReal.ofReal D.ε)⁻¹ ^ 2 * (D.d6 R + Duo.dt 7 D R + Duo.dt 8 D R)

/-- A situation of Proposition 10.5 with a weight and the bounds of Theorem 9.10. -/
structure Setting (C : ℝ≥0∞) (c K : ℝ) where
  D : Duo C
  θ : ℝ
  w : ℝ → ℝ
  weight : IsComparisonWeight θ D.S w
  θ_le : θ ≤ 1 / 100
  θ_le' : θ ≤ c / 2
  bounds : LinearEquationBounds 4 8 c K 1 D.S (fun R => max (D.fst R).g (D.snd R).g) (fun l R => formNorm (D.form l R)) (fun l R => formNormZero (D.form l R))
    fun _ R => ENNReal.ofReal (((D.N₁ ^ 2)⁻¹ + (D.N₂ ^ 2)⁻¹) * (R ^ 2)⁻¹)

namespace Setting

variable {C : ℝ≥0∞} {c K : ℝ}

/-- `ε`. -/
@[expose] noncomputable def e (i : Setting C c K) : ℝ≥0∞ := ENNReal.ofReal i.D.ε

/-- `‖F‖_w`. -/
@[expose] noncomputable def nrm (F : Duo C → ℝ → ℝ≥0∞) (i : Setting C c K) : ℝ≥0∞ := weightedSup i.D.S i.w (F i.D)

/-- `𝓘`. -/
@[expose] noncomputable def init (i : Setting C c K) : ℝ≥0∞ := comparisonInitial i.D.ε i.D.S i.w (i.D.dist 1)

/-- `𝓘 + ‖base‖_w`. -/
@[expose] noncomputable def J (i : Setting C c K) : ℝ≥0∞ := i.init + nrm Duo.base i

theorem one_mem (i : Setting C c K) : (1 : ℝ) ∈ lengthWindow i.D.S := one_mem_lengthWindow i.D.one_lt

theorem e_ne_zero (i : Setting C c K) : i.e ≠ 0 := Duo.size_ne_zero ⟨i.D, 1, i.one_mem⟩

theorem e_ne_top (i : Setting C c K) : i.e ≠ ⊤ := ENNReal.ofReal_ne_top

theorem e_le (i : Setting C c K) : i.e ≤ 1 := Duo.size_le ⟨i.D, 1, i.one_mem⟩

theorem mul_inv (i : Setting C c K) : i.e * i.e⁻¹ = 1 := ENNReal.mul_inv_cancel i.e_ne_zero i.e_ne_top

theorem init_le_J (i : Setting C c K) : i.init ≤ i.J := le_self_add

theorem nrm_dom {F G : Duo C → ℝ → ℝ≥0∞} (h : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ j : Duo.At C, F j.1 j.2 ≤ A * G j.1 j.2) : Dom (nrm (c := c) (K := K) F) (nrm G) := by
  obtain ⟨A, hA, h⟩ := h
  exact ⟨A, hA, fun i => (weightedSup_mono fun R hR => h ⟨i.D, R, hR⟩).trans (weightedSup_const_mul_le A)⟩

theorem nrm_mono {F G : Duo C → ℝ → ℝ≥0∞} (h : ∀ D R, F D R ≤ G D R) (i : Setting C c K) : nrm F i ≤ nrm G i := weightedSup_mono fun R _ => h i.D R

theorem nrm_add (F G : Duo C → ℝ → ℝ≥0∞) (i : Setting C c K) : nrm (fun D R => F D R + G D R) i ≤ nrm F i + nrm G i := weightedSup_add_le

theorem nrm_mul (a : Duo C → ℝ≥0∞) (F : Duo C → ℝ → ℝ≥0∞) (i : Setting C c K) : nrm (fun D R => a D * F D R) i ≤ a i.D * nrm F i := weightedSup_const_mul_le _

/-! ### The initial values -/

private theorem at_one (i : Setting C c K) {F : Duo C → ℝ → ℝ≥0∞} (h : F i.D 1 ≤ i.D.dist 1) : ENNReal.ofReal (i.w 1) * F i.D 1 ≤ i.init :=
  (mul_le_mul' le_rfl (h.trans le_self_add)).trans le_self_add

private theorem at_one_scaled (i : Setting C c K) {F : Duo C → ℝ → ℝ≥0∞} (k : ℕ) (h : i.e⁻¹ ^ k * F i.D 1 ≤ i.D.dist 1) : ENNReal.ofReal (i.w 1) * F i.D 1 ≤ i.e ^ k * i.init := by
  have h1 : F i.D 1 = i.e ^ k * (i.e⁻¹ ^ k * F i.D 1) := by rw [← mul_assoc, ← mul_pow, i.mul_inv, one_pow, one_mul]
  have h2 := i.at_one (F := fun _ _ => i.e⁻¹ ^ k * F i.D 1) h
  rw [h1, mul_left_comm]
  exact mul_le_mul' le_rfl h2

theorem init_dp (i : Setting C c K) : ENNReal.ofReal (i.w 1) * i.D.dp 1 ≤ i.init := i.at_one (by
  unfold Duo.dist
  exact (((le_add_of_nonneg_left zero_le).trans le_self_add).trans le_self_add).trans le_self_add)

theorem init_low (i : Setting C c K) {l : ℕ} (hl : l ∈ Icc 1 4) : ENNReal.ofReal (i.w 1) * Duo.dt l i.D 1 ≤ i.init := i.at_one (F := Duo.dt l) (by
  unfold Duo.dist
  exact (((single_le_sum (f := fun l => Duo.dt l i.D 1) (fun _ _ => zero_le) hl).trans (le_add_of_nonneg_left zero_le)).trans le_self_add).trans le_self_add)

private theorem mid (i : Setting C c K) {x : ℝ≥0∞} (hx : x ≤ i.D.d4 1 + Duo.dt 5 i.D 1 + Duo.dt 6 i.D 1) : i.e⁻¹ ^ 1 * x ≤ i.D.dist 1 := by
  unfold Duo.dist
  rw [pow_one]
  exact ((mul_le_mul' le_rfl hx).trans (le_add_of_nonneg_left zero_le)).trans le_self_add

private theorem high (i : Setting C c K) {x : ℝ≥0∞} (hx : x ≤ i.D.d6 1 + Duo.dt 7 i.D 1 + Duo.dt 8 i.D 1) : i.e⁻¹ ^ 2 * x ≤ i.D.dist 1 := by
  unfold Duo.dist
  exact (mul_le_mul' le_rfl hx).trans (le_add_of_nonneg_left zero_le)

theorem init_d4 (i : Setting C c K) : ENNReal.ofReal (i.w 1) * i.D.d4 1 ≤ i.e ^ 1 * i.init := i.at_one_scaled 1 (i.mid (le_self_add.trans le_self_add))

theorem init_d6 (i : Setting C c K) : ENNReal.ofReal (i.w 1) * i.D.d6 1 ≤ i.e ^ 2 * i.init := i.at_one_scaled 2 (i.high (le_self_add.trans le_self_add))

theorem init_mid (i : Setting C c K) {l : ℕ} (hl : l = 5 ∨ l = 6) : ENNReal.ofReal (i.w 1) * Duo.dt l i.D 1 ≤ i.e ^ 1 * i.init := i.at_one_scaled (F := Duo.dt l) 1 (i.mid (by
  rcases hl with rfl | rfl
  · exact (le_add_of_nonneg_left zero_le).trans le_self_add
  · exact le_add_of_nonneg_left zero_le))

theorem init_high (i : Setting C c K) {l : ℕ} (hl : l = 7 ∨ l = 8) : ENNReal.ofReal (i.w 1) * Duo.dt l i.D 1 ≤ i.e ^ 2 * i.init := i.at_one_scaled (F := Duo.dt l) 2 (i.high (by
  rcases hl with rfl | rfl
  · exact (le_add_of_nonneg_left zero_le).trans le_self_add
  · exact le_add_of_nonneg_left zero_le))

theorem slack_le_init (i : Setting C c K) : nrm Duo.sl i ≤ i.init := by
  refine (nrm_mul (fun D => ENNReal.ofReal D.ε ^ 2) (fun _ R => ENNReal.ofReal (R ^ (-2 : ℝ))) i).trans ?_
  refine (mul_le_mul' le_rfl (weightedSup_sq_le i.weight (i.θ_le.trans (by norm_num)) i.D.one_lt)).trans ?_
  rw [mul_comm, ← ENNReal.ofReal_pow i.D.ε_pos.le]
  exact (mul_le_mul' le_rfl (le_add_of_nonneg_left zero_le)).trans le_self_add

theorem window_le_init (i : Setting C c K) : (weightedSup i.D.S i.w fun R => ENNReal.ofReal R / i.D.S) ≤ i.init := le_add_of_nonneg_left zero_le

/-! ### The linear equation -/

/-- The error of the linear equation. -/
private noncomputable def lin (D : Duo C) (R : ℝ) : ℝ≥0∞ := ENNReal.ofReal (((D.N₁ ^ 2)⁻¹ + (D.N₂ ^ 2)⁻¹) * (R ^ 2)⁻¹)

private theorem inv_sq_le {ε N : ℝ} (hε : 0 < ε) (h : ε ^ (-2 : ℝ) ≤ N) : (N ^ 2)⁻¹ ≤ ε ^ 4 := by
  have h0 : ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ := by rw [Real.rpow_neg hε.le, Real.rpow_ofNat]
  rw [h0] at h
  have h1 : (0 : ℝ) < (ε ^ 2)⁻¹ := by positivity
  refine (inv_anti₀ (by positivity) (pow_le_pow_left₀ h1.le h 2)).trans_eq ?_
  rw [inv_pow, inv_inv, ← pow_mul]

private theorem lin_le (i : Setting C c K) : nrm lin i ≤ 2 * (i.e ^ 2 * i.init) := by
  have h (R : ℝ) (hR : R ∈ lengthWindow i.D.S) : lin i.D R ≤ 2 * i.e ^ 2 * i.D.sl R := by
    have hε := i.D.ε_pos
    have hR0 : 0 < R := one_pos.trans_le hR.1
    have e1 : 2 * i.e ^ 2 * i.D.sl R = ENNReal.ofReal (2 * i.D.ε ^ 4 * (R ^ 2)⁻¹) := by
      unfold Duo.sl e
      rw [Real.rpow_neg hR0.le, Real.rpow_ofNat, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_pow hε.le, ENNReal.ofReal_ofNat]
      ring
    rw [e1]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h1 := inv_sq_le hε i.D.wait₁
    have h2 := inv_sq_le hε i.D.wait₂
    linarith
  refine (weightedSup_mono h).trans ((weightedSup_const_mul_le _).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl i.slack_le_init)

section Linear

variable (i : Setting C c K)

private theorem weighted (hK : 0 ≤ K) : LinearEquationBounds 4 8 (c / 2) K 1 i.D.S (fun R => max (i.D.fst R).g (i.D.snd R).g) (fun l R => ENNReal.ofReal (i.w R) * formNorm (i.D.form l R))
    (fun l R => ENNReal.ofReal (i.w R) * formNormZero (i.D.form l R)) fun _ R => ENNReal.ofReal (i.w R) * ENNReal.ofReal (((i.D.N₁ ^ 2)⁻¹ + (i.D.N₂ ^ 2)⁻¹) * (R ^ 2)⁻¹) :=
  i.bounds.weighted one_pos hK (w := i.w) fun r R h1 h2 h3 => by
  have hr : r ∈ lengthWindow i.D.S := ⟨h1, (ENNReal.ofReal_le_ofReal h2).trans_lt h3⟩
  have h4 := i.weight.le_rpow r hr R ⟨h1.trans h2, h3⟩ h2
  rw [div_le_iff₀ (i.weight.pos r hr)] at h4
  refine h4.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ?_ i.θ_le') (i.weight.pos r hr).le)
  rw [one_le_div (one_pos.trans_le h1)]
  exact h2

private theorem step (hc : 0 < c) (hK : 0 ≤ K) {R : ℝ} (hR : R ∈ lengthWindow i.D.S) {A₀ B : ℝ≥0∞} {F : ℝ → ℝ≥0∞} (hF : ∀ r ∈ lengthWindow i.D.S, F r ≤ B) :
    ENNReal.ofReal (K * (1 / R) ^ (c / 2)) * A₀ + ENNReal.ofReal K * ⨆ r ∈ Set.Icc 1 R, ENNReal.ofReal ((r / R) ^ (c / 2)) * F r ≤ ENNReal.ofReal K * (A₀ + B) := by
  have hR0 : 0 < R := one_pos.trans_le hR.1
  have h1 {r : ℝ} (h0 : 1 ≤ r) (h : r ≤ R) : (r / R) ^ (c / 2) ≤ 1 := Real.rpow_le_one (by positivity) ((div_le_one hR0).2 h) (by positivity)
  rw [mul_add]
  refine add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hK (h1 le_rfl hR.1))) le_rfl) (mul_le_mul' le_rfl (iSup₂_le fun r hr => ?_))
  exact (mul_le_mul' (ENNReal.ofReal_le_one.2 (h1 hr.1 hr.2)) (hF r ⟨hr.1, (ENNReal.ofReal_le_ofReal hr.2).trans_lt hR.2⟩)).trans_eq (one_mul _)

/-- `‖∑_{ℓ ≤ 8} T_ℓ‖_w`. -/
@[expose] noncomputable def total (i : Setting C c K) : ℝ≥0∞ := nrm (fun D R => ∑ l ∈ Icc 1 8, Duo.dt l D R) i

theorem dt_le_total {l : ℕ} (hl : l ∈ Icc 1 8) : nrm (Duo.dt l) i ≤ i.total := nrm_mono (fun D R => single_le_sum (f := fun l => Duo.dt l D R) (fun _ _ => zero_le) hl) i

private theorem gap_le (hc : 0 < c) (hK : 0 ≤ K) {B : ℝ≥0∞} (hB : ∀ j : Duo.At C, ‖(j.1.fst j.2).g‖ₑ ≤ B * Duo.size j ∧ ‖(j.1.snd j.2).g‖ₑ ≤ B * Duo.size j) {l : ℕ} (h4 : 4 < l) (h8 : l ≤ 8) :
    nrm (Duo.dt l) i ≤ ENNReal.ofReal K * (ENNReal.ofReal (i.w 1) * Duo.dt l i.D 1 + (∑ k ∈ Icc 2 l, (B * i.e) ^ (k / 2) * nrm (Duo.dt (l + 1 - k)) i + nrm lin i)) := by
  refine weightedSup_le fun R hR => ((i.weighted hK).gap R hR.1 hR.2 l h4 h8).trans (i.step hc hK hR fun r hr => ?_)
  refine add_le_add (sum_le_sum fun k _ => mul_le_mul' ?_ (le_weightedSup (F := Duo.dt (l + 1 - k) i.D) hr)) (le_weightedSup (F := lin i.D) hr)
  obtain ⟨g1, g2⟩ := hB ⟨i.D, r, hr⟩
  have h1 : ‖max (i.D.fst r).g (i.D.snd r).g‖ₑ ≤ B * i.e := by
    rcases max_choice (i.D.fst r).g (i.D.snd r).g with h | h <;> rw [h]
    exacts [g1, g2]
  refine (Real.ofReal_le_enorm _).trans ?_
  rw [enorm_pow]
  exact pow_le_pow_left₀ zero_le h1 _

private theorem all_le (hc : 0 < c) (hK : 0 ≤ K) :
    i.total ≤ ENNReal.ofReal K * ((∑ l ∈ Icc 1 8, ENNReal.ofReal (i.w 1) * Duo.dt l i.D 1) + (nrm (fun D R => ∑ l ∈ Icc 1 4, formNormZero (D.form l R)) i + 8 * nrm lin i)) := by
  refine weightedSup_le fun R hR => ?_
  rw [mul_sum]
  refine ((i.weighted hK).all R hR.1 hR.2).trans (i.step hc hK hR fun r hr => add_le_add ?_ ?_)
  · rw [← mul_sum]
    exact le_weightedSup (F := fun R => ∑ l ∈ Icc 1 4, formNormZero (i.D.form l R)) hr
  · rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
    exact mul_le_mul' (by norm_num) (le_weightedSup (F := lin i.D) hr)

end Linear

/-! ### The bounds of the derivatives -/

private theorem pow_e_le (i : Setting C c K) {a b : ℕ} (h : a ≤ b) (x : ℝ≥0∞) : i.e ^ b * x ≤ i.e ^ a * x := mul_le_mul' (pow_le_pow_right_of_le_one' i.e_le h) le_rfl

/-- `Σ ≤ C (𝓘 + ‖base‖_w)`. -/
theorem total_dom (hC : C ≠ ⊤) (hc : 0 < c) (hK : 0 ≤ K) : Dom (total (C := C) (c := c) (K := K)) J := by
  have h1 : Dom (fun i : Setting C c K => ∑ l ∈ Icc 1 8, ENNReal.ofReal (i.w 1) * Duo.dt l i.D 1) J := Dom.sum _ fun l hl => Dom.of_le fun i => by
    refine le_trans ?_ i.init_le_J
    rcases le_or_gt l 4 with h4 | h4
    · exact i.init_low (mem_Icc.2 ⟨(mem_Icc.1 hl).1, h4⟩)
    · have h8 := (mem_Icc.1 hl).2
      rcases le_or_gt l 6 with h6 | h6
      · exact (i.init_mid (by omega)).trans ((i.pow_e_le (Nat.zero_le 1) _).trans_eq (by rw [pow_zero, one_mul]))
      · exact (i.init_high (by omega)).trans ((i.pow_e_le (Nat.zero_le 2) _).trans_eq (by rw [pow_zero, one_mul]))
  have h2 : Dom (nrm (C := C) (c := c) (K := K) fun D R => ∑ l ∈ Icc 1 4, formNormZero (D.form l R)) J := (nrm_dom (Duo.zero_bound hC)).trans (Dom.of_le fun i => le_add_of_nonneg_left zero_le)
  have h3 : Dom (fun i : Setting C c K => 8 * nrm lin i) J := Dom.const_mul (by norm_num) ⟨2, by norm_num, fun i =>
    i.lin_le.trans (mul_le_mul' le_rfl (((i.pow_e_le (Nat.zero_le 2) _).trans_eq (by rw [pow_zero, one_mul])).trans i.init_le_J))⟩
  exact (Dom.of_le fun i => i.all_le hc hK).trans ((h1.add (h2.add h3)).const_mul ENNReal.ofReal_ne_top)

/-- The terms of the bracket for one order. -/
private theorem gap_dom (hC : C ≠ ⊤) (hc : 0 < c) (hK : 0 ≤ K) {l q : ℕ} (h4 : 4 < l) (h8 : l ≤ 8) (hq : q ≤ 2) (h0 : ∀ i : Setting C c K, ENNReal.ofReal (i.w 1) * Duo.dt l i.D 1 ≤ i.e ^ q * i.init)
    (h : ∀ k ∈ Icc 2 l, Dom (fun i : Setting C c K => i.e ^ (k / 2) * nrm (Duo.dt (l + 1 - k)) i) fun i => i.e ^ q * i.J) : Dom (nrm (C := C) (c := c) (K := K) (Duo.dt l)) fun i => i.e ^ q * i.J := by
  obtain ⟨B, hB, hb⟩ := Duo.coupling_size hC
  have h1 : Dom (fun i : Setting C c K => ENNReal.ofReal (i.w 1) * Duo.dt l i.D 1) fun i => i.e ^ q * i.J := Dom.of_le fun i => (h0 i).trans (mul_le_mul' le_rfl i.init_le_J)
  have h2 : Dom (fun i : Setting C c K => ∑ k ∈ Icc 2 l, (B * i.e) ^ (k / 2) * nrm (Duo.dt (l + 1 - k)) i) fun i => i.e ^ q * i.J := Dom.sum _ fun k hk => by
    have h3 := (h k hk).const_mul (B := B ^ (k / 2)) (by finiteness)
    refine (Dom.of_le fun i => ?_).trans h3
    rw [mul_pow, mul_assoc]
  have h3 : Dom (nrm (C := C) (c := c) (K := K) lin) fun i => i.e ^ q * i.J :=
    ⟨2, by norm_num, fun i => i.lin_le.trans (mul_le_mul' le_rfl ((i.pow_e_le hq _).trans (mul_le_mul' le_rfl i.init_le_J)))⟩
  exact (Dom.of_le fun i => i.gap_le hc hK hb h4 h8).trans ((h1.add (h2.add h3)).const_mul ENNReal.ofReal_ne_top)

private theorem low_dom (hC : C ≠ ⊤) (hc : 0 < c) (hK : 0 ≤ K) {l k q : ℕ} (hl : l ∈ Icc 1 8) (hq : q ≤ k) : Dom (fun i : Setting C c K => i.e ^ k * nrm (Duo.dt l) i) fun i => i.e ^ q * i.J :=
  (Dom.of_le fun i => i.pow_e_le hq _).trans (((Dom.of_le fun i => i.dt_le_total hl).trans (total_dom hC hc hK)).mul fun i => i.e ^ q)

theorem mid_dom (hC : C ≠ ⊤) (hc : 0 < c) (hK : 0 ≤ K) {l : ℕ} (hl : l = 5 ∨ l = 6) : Dom (nrm (C := C) (c := c) (K := K) (Duo.dt l)) fun i => i.e ^ 1 * i.J :=
  gap_dom hC hc hK (by omega) (by omega) (by norm_num) (fun i => i.init_mid hl) fun k hk => by
    have := mem_Icc.1 hk
    exact low_dom hC hc hK (mem_Icc.2 (by omega)) (by omega)

private theorem step_dom {l k a q : ℕ} (hq : q ≤ k + a) (h : Dom (nrm (C := C) (c := c) (K := K) (Duo.dt l)) fun i => i.e ^ a * i.J) : Dom (fun i : Setting C c K => i.e ^ k * nrm (Duo.dt l) i) fun i => i.e ^ q * i.J :=
  (h.mul fun i => i.e ^ k).trans (Dom.of_le fun i => by rw [← mul_assoc, ← pow_add]; exact i.pow_e_le hq _)

theorem high_dom (hC : C ≠ ⊤) (hc : 0 < c) (hK : 0 ≤ K) {l : ℕ} (hl : l = 7 ∨ l = 8) : Dom (nrm (C := C) (c := c) (K := K) (Duo.dt l)) fun i => i.e ^ 2 * i.J := by
  have h7 : Dom (nrm (C := C) (c := c) (K := K) (Duo.dt 7)) fun i => i.e ^ 2 * i.J := gap_dom hC hc hK (by norm_num) (by norm_num) le_rfl (fun i => i.init_high (Or.inl rfl)) fun k hk => by
    have := mem_Icc.1 hk
    rcases le_or_gt k 3 with h | h
    · exact step_dom (a := 1) (by omega) (mid_dom hC hc hK (by omega))
    · exact low_dom hC hc hK (mem_Icc.2 (by omega)) (by omega)
  rcases hl with rfl | rfl
  · exact h7
  · refine gap_dom hC hc hK (by norm_num) (by norm_num) le_rfl (fun i => i.init_high (Or.inr rfl)) fun k hk => ?_
    have := mem_Icc.1 hk
    rcases Nat.lt_or_ge k 3 with h | h
    · obtain rfl : k = 2 := by omega
      exact step_dom (a := 2) (by omega) h7
    · rcases le_or_gt k 4 with h' | h'
      · exact step_dom (a := 1) (by omega) (mid_dom hC hc hK (by omega))
      · exact low_dom hC hc hK (mem_Icc.2 (by omega)) (by omega)

end Setting

end Phi44Eps.Proofs.Compare
