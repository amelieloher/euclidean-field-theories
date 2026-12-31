module

public import SigmaModel.Proofs.Moves.FlowTests.Path
public import SigmaModel.Proofs.Moves.FlowTests.Penalty

/-!
# The scaled energy along the flow of a mass square (CompactRegularFlowTests)

P2:L1622–1634. The sum of the chord powers along the flow, bounded by the mass of the square, and
the scaled spin energy, whose first two derivatives differ from those of the powers by a term of
order `δ ^ (1/4)`.
-/

public section

open SigmaModel.Compact SigmaModel.PairTrace Set
open scoped InnerProductSpace

namespace SigmaModel.CompactRegularFlowTests

variable {n R : ℕ} [NeZero R]

/-! ### The powers -/

/-- The sum of all chord powers. -/
@[expose] noncomputable def powerSum (q : Config (Site R R) n) : ℝ := ∑ e : Bond R, chord q e ^ p

/-- The constant of the mass square, P2:L1625. -/
@[expose] noncomputable def massConst (N : ℕ) : ℝ := bondConst * (6 * (4 * N + 1))

theorem massConst_pos (N : ℕ) : 0 < massConst N := by
  have := bondConst_pos
  unfold massConst
  positivity

theorem inv_rpow_five_halves {l : ℕ} (hl : 0 < l) :
    (l : ℝ) ^ 2 * (1 / (l : ℝ)) ^ (5 / 2 : ℝ) = (√(l : ℝ))⁻¹ := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  rw [rpow_five_halves (by positivity), one_div, Real.sqrt_inv]
  field_simp

/-- The bond sizes of the mass flow are bounded by the mass of the square. -/
theorem mass_size {N l : ℕ} (hl : 2 ≤ l) (hR : 100 * l ≤ R) (y : Site R R)
    (q : Config (Site R R) n)
    (h4 : squarePower q y (4 * l) ≤ 4 * N * squarePower q y l)
    (hbig : 72 ≤ squarePower q y l * √(l : ℝ)) :
    totalSize (massMoveCutoff y l) q ≤ 6 * (4 * N + 1) * squarePower q y l := by
  have hl0 : 0 < l := by omega
  have h0 : ∀ x ∉ ball y (2 * l), massMoveCutoff y l x = 0 := fun x hx => mass_zero hl0 hx
  have h := sum_size_le h0 q (s := 1 / (l : ℝ)) (by positivity) (mass_slope y hl0) (by omega)
  have hmono : squarePower q y (2 * l + 1) ≤ squarePower q y (4 * l) :=
    squarePower_mono q y (by omega)
  have hsq : (2 * (2 * ((2 * l : ℕ) + 1 : ℝ) + 1) ^ 2) ≤ 72 * (l : ℝ) ^ 2 := by
    have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl
    push_cast
    nlinarith
  have herr : 2 * (2 * ((2 * l : ℕ) + 1 : ℝ) + 1) ^ 2 * (1 / (l : ℝ)) ^ (5 / 2 : ℝ) ≤
      squarePower q y l := by
    refine (mul_le_mul_of_nonneg_right hsq (by positivity)).trans ?_
    rw [mul_assoc, inv_rpow_five_halves hl0, ← div_eq_mul_inv,
      div_le_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hl0))]
    exact hbig
  unfold totalSize
  push_cast at h herr
  linarith

/-- The powers and their derivatives along the flow. -/
@[expose] noncomputable def pathP (η : Site R R → ℝ) (z : Sph n) (q : Config (Site R R) n)
    (t : ℝ) : ℝ :=
  ∑ e : Bond R, bondP (η e.1) (η e.tip) z (q e.1) (q e.tip) t

/-- The first derivative of the sum of the powers. -/
@[expose] noncomputable def pathP1 (η : Site R R → ℝ) (z : Sph n) (q : Config (Site R R) n)
    (t : ℝ) : ℝ :=
  ∑ e : Bond R, bondP1 (η e.1) (η e.tip) z (q e.1) (q e.tip) t

/-- The second derivative of the sum of the powers. -/
@[expose] noncomputable def pathP2 (η : Site R R → ℝ) (z : Sph n) (q : Config (Site R R) n)
    (t : ℝ) : ℝ :=
  ∑ e : Bond R, bondP2 (η e.1) (η e.tip) z (q e.1) (q e.tip) t

variable (η : Site R R → ℝ) (z : Sph n) (q : Config (Site R R) n)

theorem powerSum_flow (t : ℝ) : powerSum (flowConfig η z q t) = pathP η z q t := rfl

theorem pathP_deriv (t : ℝ) : HasDerivAt (pathP η z q) (pathP1 η z q t) t := by
  unfold pathP pathP1
  exact HasDerivAt.fun_sum fun e _ => bondP_deriv _ _ z _ _ t

theorem pathP1_deriv (t : ℝ) : HasDerivAt (pathP1 η z q) (pathP2 η z q t) t := by
  unfold pathP1 pathP2
  exact HasDerivAt.fun_sum fun e _ => bondP1_deriv _ _ z _ _ t

theorem path_bounds (hη : ∀ x, η x ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 8)) :
    |pathP2 η z q t| ≤ bondConst * totalSize η q ∧
      |pathP2 η z q t - pathP2 η z q 0| ≤ bondConst * totalSize η q * √t := by
  unfold totalSize pathP2
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  have h (e : Bond R) := bond_estimates (η e.1) (η e.tip) z (q e.1) (q e.tip) (hη _) (hη _) ht
  exact ⟨(Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => (h e).2.1),
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => (h e).2.2.1)⟩

/-! ### The scaled energy -/

/-- The scale of the energy, `5 2^{5/4} δ^{1/4} / (4 c_w ζ)`, P2:L1634. -/
@[expose] noncomputable def energyScale (d : Tests) : ℝ := penScale d.penProfile d.δ / d.ζ

/-- The error of the scaled energy, up to the factor `(4δ)^{1/4}`. -/
@[expose] noncomputable def massError (l : ℕ) (ζ C : ℝ) : ℝ :=
  280 * (2 * (2 * (2 * l + 1) + 1) ^ 2) + 5 / 2 * jetBound ((2 * (2 * l) + 1) ^ 2) C / ζ

/-- The scaled energy follows the powers, P2:L1627–1634. -/
theorem mass_path {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) (d : Tests) (hτ : 0 < d.τ)
    (hζ : 0 < d.ζ) (hδ : 0 < d.δ) {U : Config (Site R R) n → ℝ}
    (hU : IsRegularEnergy d.τ C c U) {l : ℕ} (hl : 0 < l) (hR : 100 * l ≤ R) (y : Site R R)
    (hq : q ∈ chart d.τ)
    (hS : ∀ e : Bond R, e.1 ∈ ball y (2 * l) ∨ e.tip ∈ ball y (2 * l) →
      chord q e ≤ d.τ / 8) :
    let η := massMoveCutoff y l
    ∃ g1 g2 : ℝ → ℝ, ∀ t ∈ times d.τ,
      HasDerivAt (fun t => energyScale d * spinEnergy d U (flowConfig η z q t)) (g1 t) t ∧
      HasDerivAt g1 (g2 t) t ∧
      |g1 t - pathP1 η z q t| ≤ massError l d.ζ C * √(√(4 * d.δ)) ∧
      |g2 t - pathP2 η z q t| ≤ massError l d.ζ C * √(√(4 * d.δ)) := by
  intro η
  set S := energyScale d with hSd
  set lam := penScale d.penProfile d.δ with hlam
  set w := √(√(4 * d.δ)) with hw
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hlam0 : 0 < lam := penScale_pos _ _ hδ
  have hlamw : lam ≤ 5 / 2 * w := penScale_le _ _
  have hS0 : 0 < S := div_pos hlam0 hζ
  have hSζ : S * d.ζ = lam := div_mul_cancel₀ _ hζ.ne'
  have hη : ∀ x, η x ∈ Icc (0 : ℝ) 1 := mass_bounds y l
  have hη1 (x : Site R R) : |η x| ≤ 1 := by
    rw [abs_of_nonneg (hη x).1]
    exact (hη x).2
  have h0 : ∀ x ∉ ball y (2 * l), η x = 0 := fun x hx => mass_zero hl hx
  obtain ⟨u1, u2, u3, hu⟩ := energy_flow_jets hU hC hc hτ (ball y (2 * l)) η hη1 h0 z q hq hS
  set D := fun e : Bond R => bondDiff (η e.1) z (q e.1) (η e.tip) (q e.tip) with hD
  set D1 := fun e : Bond R => bondDiff1 (η e.1) z (q e.1) (η e.tip) (q e.tip) with hD1
  set D2 := fun e : Bond R => bondDiff2 (η e.1) z (q e.1) (η e.tip) (q e.tip) with hD2
  set g1 : ℝ → ℝ := fun t => S * u1 t + ∑ e : Bond R,
    (penK1 d.penProfile d.δ (D e t) (D1 e t) - lam * ⟪D e t, D1 e t⟫_ℝ) with hg1
  set g2 : ℝ → ℝ := fun t => S * u2 t + ∑ e : Bond R,
    (penK2 d.penProfile d.δ (D e t) (D1 e t) (D2 e t) -
      lam * (‖D1 e t‖ ^ 2 + ⟪D e t, D2 e t⟫_ℝ)) with hg2
  have hdecomp : (fun t => S * spinEnergy d U (flowConfig η z q t)) = fun t =>
      S * U (flowConfig η z q t) + ∑ e : Bond R,
        (lam * penBeta d.penProfile d.δ (‖D e t‖ ^ 2 / 2) - lam * (‖D e t‖ ^ 2 / 2)) := by
    funext t
    unfold spinEnergy Tests.V
    rw [mul_add, ← mul_assoc, hSζ, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
    rw [penalty_eq, mul_sub]
    rfl
  have hder (t : ℝ) (ht : t ∈ times d.τ) :
      HasDerivAt (fun t => S * spinEnergy d U (flowConfig η z q t)) (g1 t) t ∧
        HasDerivAt g1 (g2 t) t := by
    obtain ⟨a0, a1, -⟩ := hu t ht
    have dD (e : Bond R) (s : ℝ) : HasDerivAt (D e) (D1 e s) s := bondDiff_deriv _ z _ s _ _
    have dD1 (e : Bond R) : HasDerivAt (D1 e) (D2 e t) t := bondDiff1_deriv _ z _ t _ _
    rw [hdecomp]
    refine ⟨(a0.const_mul S).add (HasDerivAt.fun_sum fun e _ => ?_),
      (a1.const_mul S).add (HasDerivAt.fun_sum fun e _ => ?_)⟩
    · refine (penK_deriv d.penProfile d.δ (dD e t)).sub (HasDerivAt.const_mul lam ?_)
      exact ((dD e t).norm_sq.div_const 2).congr_deriv (by ring)
    · refine (penK1_deriv d.penProfile d.δ hδ.ne' (dD e t) (dD1 e)).sub
        (HasDerivAt.const_mul lam ?_)
      refine ((dD e t).inner ℝ (dD1 e)).congr_deriv ?_
      rw [real_inner_self_eq_norm_sq, add_comm]
  -- the errors
  set B := jetBound ((2 * (2 * l) + 1) ^ 2) C with hB
  have hcard : jetBound (ball y (2 * l)).card C ≤ B := by
    rw [hB]
    unfold jetBound
    have := card_ball_le_sq y (2 * l)
    gcongr
  have hB0 : 0 ≤ B := by
    rw [hB]
    unfold jetBound
    positivity
  have hU' (x : ℝ) (hx : |x| ≤ B) : |S * x| ≤ 5 / 2 * B / d.ζ * w := by
    rw [abs_mul, abs_of_pos hS0]
    refine (mul_le_mul_of_nonneg_left hx hS0.le).trans ?_
    have h : S ≤ 5 / 2 * w / d.ζ := div_le_div_of_nonneg_right hlamw hζ.le
    exact (mul_le_mul_of_nonneg_right h hB0).trans_eq (by ring)
  set E := Finset.univ.filter fun e : Bond R =>
    e.1 ∈ ball y (2 * l + 1) ∧ e.tip ∈ ball y (2 * l + 1) with hE
  have hEcard : (E.card : ℝ) ≤ 2 * (2 * (2 * l + 1) + 1) ^ 2 := by
    exact_mod_cast square_bonds_card (r := 2 * l + 1) y (by omega)
  have hsum (f : Bond R → ℝ) (hzero : ∀ e : Bond R, η e.1 = 0 → η e.tip = 0 → f e = 0)
      (hsmall : ∀ e, |f e| ≤ 280 * w) :
      |∑ e, f e| ≤ 280 * (2 * (2 * (2 * l + 1) + 1) ^ 2) * w := by
    have he : ∑ e ∈ E, f e = ∑ e, f e := by
      refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_
      by_cases h : η e.1 = 0 ∧ η e.tip = 0
      · exact hzero e h.1 h.2
      · have hb := bond_in_square h0 e h
        exact absurd (show e ∈ E by rw [hE, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hb⟩) he
    rw [← he]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (280 * w) fun e _ => hsmall e).trans ?_
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hEcard (by positivity)).trans_eq (by ring)
  have hzero1 (e : Bond R) (ha : η e.1 = 0) (hb : η e.tip = 0) (t : ℝ) :
      D1 e t = 0 ∧ D2 e t = 0 := by
    simp [hD1, hD2, bondDiff1, bondDiff2, ha, hb]
  have herr : massError l d.ζ C * w =
      5 / 2 * B / d.ζ * w + 280 * (2 * (2 * (2 * l + 1) + 1) ^ 2) * w := by
    rw [massError, hB]
    ring
  refine ⟨g1, g2, fun t ht => ⟨(hder t ht).1, (hder t ht).2, ?_, ?_⟩⟩
  · obtain ⟨-, -, -, a4, -, -⟩ := hu t ht
    have e : g1 t - pathP1 η z q t = S * u1 t + ∑ e : Bond R,
        (penK1 d.penProfile d.δ (D e t) (D1 e t) - normPow1 (D e t) (D1 e t) -
          lam * ⟪D e t, D1 e t⟫_ℝ) := by
      simp only [hg1, pathP1, bondP1, hD, hD1, Finset.sum_sub_distrib]
      ring
    rw [e, herr]
    refine (abs_add_le _ _).trans (add_le_add (hU' _ (a4.trans hcard)) (hsum _ ?_ ?_))
    · intro e ha hb
      simp [(hzero1 e ha hb t).1, penK1, normPow1]
    · intro e
      obtain ⟨b0, b1, b2⟩ := bondDiff_abs (η e.1) z (q e.1) t (η e.tip) (q e.tip) (hη _) (hη _)
      have h1 := (pen_error d.penProfile d.δ hδ b0 b1 b2).1
      have h2 : |lam * ⟪D e t, D1 e t⟫_ℝ| ≤ 20 * w := by
        have hin : |⟪D e t, D1 e t⟫_ℝ| ≤ 8 := (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul b0 b1 (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
        rw [abs_mul, abs_of_pos hlam0]
        exact (mul_le_mul hlamw hin (abs_nonneg _) (by positivity)).trans_eq (by ring)
      exact (abs_sub _ _).trans ((add_le_add h1 h2).trans (by linarith))
  · obtain ⟨-, -, -, -, a5, -⟩ := hu t ht
    have e : g2 t - pathP2 η z q t = S * u2 t + ∑ e : Bond R,
        (penK2 d.penProfile d.δ (D e t) (D1 e t) (D2 e t) - normPow2 (D e t) (D1 e t) (D2 e t) -
          lam * (‖D1 e t‖ ^ 2 + ⟪D e t, D2 e t⟫_ℝ)) := by
      simp only [hg2, pathP2, bondP2, hD, hD1, hD2, Finset.sum_sub_distrib]
      ring
    rw [e, herr]
    refine (abs_add_le _ _).trans (add_le_add (hU' _ (a5.trans hcard)) (hsum _ ?_ ?_))
    · intro e ha hb
      simp [(hzero1 e ha hb t).1, (hzero1 e ha hb t).2, penK2, normPow2]
    · intro e
      obtain ⟨b0, b1, b2⟩ := bondDiff_abs (η e.1) z (q e.1) t (η e.tip) (q e.tip) (hη _) (hη _)
      have h1 := (pen_error d.penProfile d.δ hδ b0 b1 b2).2
      have h2 : |lam * (‖D1 e t‖ ^ 2 + ⟪D e t, D2 e t⟫_ℝ)| ≤ 80 * w := by
        have hin : |⟪D e t, D2 e t⟫_ℝ| ≤ 16 := (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul b0 b2 (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
        have h11 : ‖D1 e t‖ ^ 2 ≤ 16 :=
          (pow_le_pow_left₀ (norm_nonneg _) b1 2).trans_eq (by norm_num)
        have hs : |‖D1 e t‖ ^ 2 + ⟪D e t, D2 e t⟫_ℝ| ≤ 32 := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_of_nonneg (sq_nonneg _)]
          linarith
        rw [abs_mul, abs_of_pos hlam0]
        exact (mul_le_mul hlamw hs (abs_nonneg _) (by positivity)).trans_eq (by ring)
      exact (abs_sub _ _).trans ((add_le_add h1 h2).trans (by linarith))

end SigmaModel.CompactRegularFlowTests
