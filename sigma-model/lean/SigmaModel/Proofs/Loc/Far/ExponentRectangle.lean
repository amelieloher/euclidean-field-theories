module

public import SigmaModel.Proofs.Loc.Far.Anchored
public import SigmaModel.Proofs.Loc.Far.SmoothExponent
public import SigmaModel.Proofs.Loc.Far.Kinetic
public import SigmaModel.Proofs.Loc.Far.PolyExponent
public import SigmaModel.Statements.Loc.Derivatives
import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-! Uniform rectangular changes of the piecewise density exponent (L3012–L3015). -/

public section

namespace SigmaModel.LocFar

open Classical LocSiteSums

private theorem rateComparison {a c d b m : ℝ} (_ha : 0 ≤ a) (hd : 0 ≤ d)
    (hb : 0 < b) (hm : 0 < m) (h : a * m ≤ c * b) :
    Real.exp (-c * d / m) ≤ Real.exp (-a * d / b) := by
  apply Real.exp_le_exp.mpr
  apply (div_le_div_iff₀ hm hb).2
  nlinarith [mul_le_mul_of_nonneg_right h hd]

private theorem zpowBudget {p : ℕ × ℕ} {b : ℝ} (hb : 1 ≤ b) (hp : p ∈ polyOrders) :
    b ^ ((p.2 : ℤ) - p.1) ≤ b := by
  have hh : (p.2 : ℤ) - p.1 ≤ 1 := by
    simp [polyOrders] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  simpa using zpow_le_zpow_right₀ hb hh

/-- Localization of the recomputed exponent, with a fixed polynomial cost and a decay
length proportional to the strength. -/
theorem exponentRectangle {n L : ℕ} [NeZero L] (K : StepRules) (φ : ℝ → ℝ) (C : ℝ)
    (σ : ℕ → ℕ → ℝ) (hv : K.geom.IsValid φ L C) (hc : K.geom.c₀ ≤ 1)
    (hcoef : ∀ i, CoefBound (K.poly i) σ C) :
    ∃ c C' : ℝ, 0 < c ∧ 0 < C' ∧
      ∀ {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G)
        (i M : ℕ) (b u δ : ℝ), 1 ≤ b → (2 * b)⁻¹ ≤ u →
      1 ≤ M → (M : ℝ) ≤ 10 * b → δ ≤ 4 →
      ∀ (F : TermFamily ℝ n G), F.IsRegular T 8 M u 64 δ →
      ∀ (q : Config G n) (x y : G) (v z : Sph n), x ≠ y →
      |rectangle (fun p => locExponent T K i b u F false 0 p p) q x y v z| ≤
        C' * b ^ 5 * Real.exp (-c * T.graphDist x y / b) := by
  let a := 2 / K.geom.rStar
  have ha : 0 < a := by unfold a; have := hv.pos.2.2; positivity
  have hpoly : polyOrders.Nonempty := ⟨(1, 2), by decide⟩
  let amin := polyOrders.inf' hpoly (fun p => σ p.1 p.2 / 2)
  have hamp : 0 < amin :=
    (Finset.lt_inf'_iff hpoly).2 (fun p hp => by have := (hcoef 0 p hp).1; positivity)
  let η := min (1 / 10 : ℝ) (min a amin)
  have hη : 0 < η := lt_min (by norm_num) (lt_min ha hamp)
  have hηa : η ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have hηpoly (p) (hp : p ∈ polyOrders) : η ≤ σ p.1 p.2 / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (Finset.inf'_le _ hp))
  have hC : 0 ≤ C := by simpa using hv.bound 0 0 ∅
  let Dk := (8 + (2 * C) ^ 2 / 2) * Real.exp (a * (4 * K.geom.rStar + 3)) +
    8 * C ^ 2 * Real.exp a
  let Dp := ∑ p ∈ polyOrders, 4 * C * Real.exp (σ p.1 p.2)
  let A := 2 * Dk + Dp + 8
  have hA : 0 < A := by unfold A Dk Dp; positivity
  obtain ⟨C', hC', hsum⟩ := anchoredSumRectangle hη hA
  refine ⟨η / 4, C', by positivity, hC', ?_⟩
  intro G _ _ T i M b u δ hb hu hM hMb hδ F hF q x y v z hxy
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hu' : 0 < u := (show 0 < (2 * b)⁻¹ by positivity).trans_le hu
  let Y (q : Config G n) (e : EdgeOf G) :=
    surrogate K.geom.c₀ K.geom.dStar u ‖T.diff q e‖ +
      T.mask K.geom.rStar u q e *
        (‖K.geom.apply i (bondDiff (T.extend q)) (T.liftBond e)‖ ^ 2 / 2)
  let P (q : Config G n) (p : ℕ × ℕ) (o : G) :=
    ∑' r, K.poly i p.1 p.2 r * maskedPoly T K.sym u o r q
  let S (q : Config G n) (o : G) :=
    ∑ J, ∑ I, if T.Short u I q then F o J I q else 0
  let f (o : G) (q : Config G n) :=
    -b * (∑ j : Fin 2, Y q (o, j)) -
      (∑ p ∈ polyOrders, b ^ ((p.2 : ℤ) - p.1) * P q p o) - S q o
  have hf (o x : G) (p : Config G n) (v : Sph n) :
      |f o (Function.update p x v) - f o p| ≤
        A * b * Real.exp (-η * T.graphDist o x / b) := by
    let p' := Function.update p x v
    let d : ℝ := T.graphDist o x
    let E := Real.exp (-η * d / b)
    have hd : 0 ≤ d := Nat.cast_nonneg _
    have hkin : |(∑ j : Fin 2, Y p' (o, j)) - ∑ j : Fin 2, Y p (o, j)| ≤ 2 * Dk * E := by
      apply (abs_sum_sub_le _ _ _).trans
      calc
        _ ≤ ∑ j : Fin 2, Dk * E := by
          apply Finset.sum_le_sum
          intro j _
          have h := kineticBondChange T hv hc i hb hu (o,j) p x v
          change |Y p' (o,j) - Y p (o,j)| ≤ Dk * Real.exp (-a * d / b) at h
          exact h.trans (mul_le_mul_of_nonneg_left
            (rateComparison hη.le hd hb' hb' (mul_le_mul_of_nonneg_right hηa hb'.le))
            (by unfold Dk; positivity))
        _ = _ := by simp; ring
    have hpoly' :
        |(∑ j ∈ polyOrders, b ^ ((j.2 : ℤ) - j.1) * P p' j o) -
          ∑ j ∈ polyOrders, b ^ ((j.2 : ℤ) - j.1) * P p j o| ≤ Dp * b * E := by
      apply (abs_sum_sub_le _ _ _).trans
      calc
        _ ≤ ∑ j ∈ polyOrders, (4 * C * Real.exp (σ j.1 j.2)) * b * E := by
          apply Finset.sum_le_sum
          intro j hj
          rw [← mul_sub, abs_mul, abs_of_nonneg (zpow_nonneg hb'.le _)]
          have hj' := polynomialAnchorChange T K.sym (hcoef i) hj o x
            (q := p') (q' := p) (u := u) (fun y hy =>
              Function.update_of_ne (a := y) (a' := x) (by simpa using hy) _ _)
          have hσ := (hcoef i j hj).1
          have hjRate : η * 1 ≤ (σ j.1 j.2 / 2) * b := by
            rw [mul_one]
            exact (hηpoly j hj).trans
              (le_mul_of_one_le_right (by positivity : 0 ≤ σ j.1 j.2 / 2) hb)
          have hrate := rateComparison hη.le hd hb' one_pos hjRate
          have hpolyj : |P p' j o - P p j o| ≤ 4 * C * Real.exp (σ j.1 j.2) * E :=
            hj'.trans (mul_le_mul_of_nonneg_left (by simpa only [div_one] using hrate)
              (by positivity))
          exact (mul_le_mul (zpowBudget hb hj) hpolyj (abs_nonneg _) hb'.le).trans_eq (by ring)
        _ = _ := by unfold Dp; simp only [Finset.sum_mul]
    have hs : |S p' o - S p o| ≤ 8 * b * E := by
      have h := smoothAnchorChange T hu' hF o x p v
      change |S p' o - S p o| ≤ 2 * δ * Real.exp (-d / M) at h
      have hδ' := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) (by positivity)
      have hmb : η * M ≤ (1 : ℝ) * b := by
        have hη' : η ≤ 1 / 10 := min_le_left _ _
        nlinarith [mul_le_mul_of_nonneg_right hη' hM'.le]
      have hr := rateComparison hη.le hd hb' hM' hmb
      have hr' : Real.exp (-d / M) ≤ E := by simpa only [E, neg_mul, one_mul] using hr
      exact h.trans (mul_le_mul (by linarith) hr' (Real.exp_pos _).le (by positivity))
    have he : f o p' - f o p = (-b) * ((∑ j : Fin 2, Y p' (o,j)) - ∑ j, Y p (o,j)) -
        ((∑ j ∈ polyOrders, b ^ ((j.2 : ℤ) - j.1) * P p' j o) -
          ∑ j ∈ polyOrders, b ^ ((j.2 : ℤ) - j.1) * P p j o) - (S p' o - S p o) := by
      unfold f
      ring
    change |f o p' - f o p| ≤ A * b * E
    rw [he]
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    rw [abs_mul, abs_neg, abs_of_nonneg hb'.le]
    exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hkin hb'.le) hpoly') hs).trans_eq
      (by unfold A; ring)
  have he (p : Config G n) : locExponent T K i b u F false 0 p p = ∑ o, f o p := by
    have hfold :
        (∑ j ∈ polyOrders, b ^ ((j.2 : ℤ) - j.1) * ∑ o, P p j o) =
          ∑ o, ∑ j ∈ polyOrders, b ^ ((j.2 : ℤ) - j.1) * P p j o := by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    have hex : locExponent T K i b u F false 0 p p =
        -b * (∑ e, Y p e) - (∑ j ∈ polyOrders, b ^ ((j.2 : ℤ) - j.1) * ∑ o, P p j o) -
          ∑ o, S p o := by
      unfold locExponent Y P S surrogate maskedPoly
      simp only [Bool.false_or, decide_eq_true_eq, Bool.false_eq_true, false_implies, and_true,
        ite_false, mul_ite, mul_zero]
    rw [hex, hfold, Fintype.sum_prod_type]
    simp only [f, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp_rw [he]
  exact (hsum T b hb f hf q x y v z hxy).trans_eq (by congr 2; ring)

end SigmaModel.LocFar
