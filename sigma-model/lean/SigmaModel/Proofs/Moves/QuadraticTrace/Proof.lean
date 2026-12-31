module

public import SigmaModel.Proofs.Moves.QuadraticTrace.Energy
public import SigmaModel.Proofs.Moves.QuadraticTrace.Expansion
public import SigmaModel.Proofs.Moves.PairTrace.Pair

/-! CompactQuadraticTrace, P2:L1548–1561. The energy of the cutoff field provides
the negative term; the zeroth and second moments of the path sum control the errors. -/

public section

namespace SigmaModel

open Compact

namespace QuadraticTrace

variable {R n : ℕ} [NeZero R]

private theorem kernel_dirichlet {C rate A : ℝ} (hr : 0 < rate) (hC : 0 ≤ C)
    {K : Matrix (Site R R) (Site R R) ℝ}
    (hdec : ∀ x y, |K x y| ≤ C * Real.exp (-2 * rate * siteDist x y))
    (η : Site R R → ℝ)
    (hpath : ∑ x, ∑ y, Real.exp (-rate * siteDist x y) * ‖η y - η x‖ ^ 2 ≤
      A * dirichlet η) :
    ∑ x, ∑ y, |K x y| * (η x - η y)^2 ≤ C * A * dirichlet η := by
  calc
    _ ≤ ∑ x, ∑ y, C * (Real.exp (-rate * siteDist x y) * ‖η y - η x‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      have hd : (0 : ℝ) ≤ siteDist x y := by positivity
      have h := (hdec x y).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith : -2 * rate * siteDist x y ≤
          -rate * siteDist x y)) hC)
      rw [Real.norm_eq_abs, sq_abs, ← mul_assoc, ← neg_sub (η x) (η y), neg_sq]
      exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = C * ∑ x, ∑ y, Real.exp (-rate * siteDist x y) * ‖η y - η x‖ ^ 2 := by
      simp only [Finset.mul_sum]
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpath hC

private theorem scalar_quadratic_upper {C rate A c : ℝ}
    {K : Matrix (Site R R) (Site R R) ℝ} (hK : IsQuadratic c C rate K)
    (η : Site R R → ℝ)
    (hD : ∑ x, ∑ y, |K x y| * (η x - η y)^2 ≤ C * A * dirichlet η) :
    quadratic K η ≤ (C * A * dirichlet η) / 2 := by
  rw [quadratic_differences hK.1 hK.2.1]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine le_trans ?_ hD
  simp only [← Finset.sum_neg_distrib, ← neg_mul]
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro y _
  exact mul_le_mul_of_nonneg_right (neg_le_abs _) (sq_nonneg _)

private theorem weighted_s_upper {C rate A c : ℝ} (hc : 0 < c)
    {K : Matrix (Site R R) (Site R R) ℝ} (hK : IsQuadratic c C rate K)
    (q : Config (Site R R) n) (η : Site R R → ℝ)
    (hD : ∑ x, ∑ y, |K x y| * (η x - η y)^2 ≤ C * A * dirichlet η) :
    ∑ x, ∑ y, K x y * η x * η y *
        (1 - inner ℝ (q x : Amb n) (q y : Amb n)) ≤
      -2*c * cutoffPower η q + C*A*dirichlet η / 2 := by
  have hq := vector_coercivity hK (fun x => η x • (q x : Amb n))
  rw [cutoff_dirichlet] at hq
  have hs := scalar_quadratic_upper hK η hD
  have he : (∑ x, ∑ y, K x y * η x * η y *
      (1 - inner ℝ (q x : Amb n) (q y : Amb n))) =
      quadratic K η -
        ∑ x, ∑ y, K x y * inner ℝ (η x • (q x : Amb n)) (η y • (q y : Amb n)) := by
    unfold quadratic
    simp only [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [real_inner_smul_left, inner_smul_right]
    ring
  rw [he]
  have hd := dirichlet_nonneg η
  nlinarith [mul_nonneg hc.le hd]

private theorem quartic_pair_bound {τ : ℝ}
    (q : Config (Site R R) n) (hq : q ∈ chart τ) (η : Site R R → ℝ)
    (hη : ∀ x, 0 ≤ η x) (x y : Site R R) :
    η x * η y * (1 - inner ℝ (q x : Amb n) (q y : Amb n))^2 ≤
      τ^2 * (siteDist x y : ℝ)^2 *
        ‖η x • (q x : Amb n) - η y • (q y : Amb n)‖ ^ 2 := by
  rw [pair_s_eq]
  have hprod := mul_nonneg (hη x) (hη y)
  have hdist := chord_chart_bound q hq x y
  have hs : ‖(q x : Amb n) - q y‖ ^ 2 ≤ τ^2 * (siteDist x y : ℝ)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hdist 2
  have hv : η x * η y * ‖(q x : Amb n) - q y‖ ^ 2 ≤
      ‖η x • (q x : Amb n) - η y • (q y : Amb n)‖ ^ 2 := by
    rw [cutoff_sq_identity]
    linarith [sq_nonneg (η x - η y)]
  calc
    _ ≤ η x * η y * (‖(q x : Amb n) - q y‖ ^ 2)^2 := by
      apply mul_le_mul_of_nonneg_left _ hprod
      exact pow_le_pow_left₀ (by positivity)
        (by linarith [sq_nonneg ‖(q x : Amb n) - q y‖]) 2
    _ = ‖(q x : Amb n) - q y‖ ^ 2 *
        (η x * η y * ‖(q x : Amb n) - q y‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul hs hv (by positivity) (by positivity)

private theorem weighted_quartic_upper {C rate A P τ : ℝ}
    (hC : 0 ≤ C) (hP : 0 ≤ P)
    {K : Matrix (Site R R) (Site R R) ℝ}
    (hdec : ∀ x y, |K x y| ≤ C * Real.exp (-2 * rate * siteDist x y))
    (hpoly : ∀ r : ℝ, 0 ≤ r → r^2 ≤ P * Real.exp (rate*r))
    (q : Config (Site R R) n) (hq : q ∈ chart τ)
    (η : Site R R → ℝ) (hη : ∀ x, 0 ≤ η x)
    (hpath : ∑ x, ∑ y, Real.exp (-rate * siteDist x y) *
        ‖η y • (q y : Amb n) - η x • (q x : Amb n)‖ ^ 2 ≤
        A * (cutoffPower η q + dirichlet η)) :
    ∑ x, ∑ y, K x y * η x * η y *
      (1 - inner ℝ (q x : Amb n) (q y : Amb n))^2 ≤
        C * P * A * τ^2 * (cutoffPower η q + dirichlet η) := by
  let v (x : Site R R) := η x • (q x : Amb n)
  have hb (x y : Site R R) : K x y * η x * η y *
      (1 - inner ℝ (q x : Amb n) (q y : Amb n))^2 ≤
      C * P * τ^2 * (Real.exp (-rate * siteDist x y) * ‖v y - v x‖ ^ 2) := by
    let r : ℝ := siteDist x y
    let s := 1 - inner ℝ (q x : Amb n) (q y : Amb n)
    have hpos : 0 ≤ η x * η y * s^2 :=
      mul_nonneg (mul_nonneg (hη x) (hη y)) (sq_nonneg _)
    have hk := (le_abs_self (K x y)).trans (hdec x y)
    change K x y * η x * η y * s^2 ≤ _
    calc
      _ = K x y * (η x * η y * s^2) := by ring
      _ ≤ (C * Real.exp (-2*rate*r)) * (η x * η y * s^2) :=
        mul_le_mul_of_nonneg_right hk hpos
      _ ≤ (C * Real.exp (-2*rate*r)) * (τ^2*r^2 * ‖v x - v y‖^2) :=
        mul_le_mul_of_nonneg_left (quartic_pair_bound q hq η hη x y) (by positivity)
      _ ≤ (C * Real.exp (-2*rate*r)) * (τ^2*(P * Real.exp (rate*r)) *
          ‖v x - v y‖^2) := by
        gcongr
        exact hpoly r (by positivity)
      _ = _ := by
        rw [norm_sub_rev (v x) (v y)]
        change _ = C * P * τ^2 * (Real.exp (-rate*r) * ‖v y - v x‖^2)
        rw [show -rate*r = -2*rate*r + rate*r by ring, Real.exp_add]
        ring
  calc
    _ ≤ ∑ x, ∑ y, C * P * τ^2 * (Real.exp (-rate * siteDist x y) * ‖v y - v x‖ ^ 2) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hb x y
    _ = (C * P * τ^2) * ∑ x, ∑ y, Real.exp (-rate * siteDist x y) * ‖v y - v x‖ ^ 2 := by
      simp only [Finset.mul_sum]
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left hpath (by positivity : 0 ≤ C*P*τ^2) using 1
      ring

private theorem trace_gradient_upper {K : Matrix (Site R R) (Site R R) ℝ}
    (q : Config (Site R R) n) (η : Site R R → ℝ) :
    ∑ x, ∑ y, -K x y * inner ℝ (q x : Amb n) (q y : Amb n) * (η x - η y)^2 ≤
      ∑ x, ∑ y, |K x y| * (η x - η y)^2 := by
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro y _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ |-K x y * inner ℝ (q x : Amb n) (q y : Amb n)| := le_abs_self _
    _ = |K x y| * |inner ℝ (q x : Amb n) (q y : Amb n)| := by rw [abs_mul, abs_neg]
    _ ≤ _ := by
      simpa using mul_le_mul_of_nonneg_left (spin_inner_abs (q x) (q y))
        (abs_nonneg (K x y))

private theorem trace_split {K : Matrix (Site R R) (Site R R) ℝ}
    (hzero : ∀ x, ∑ y, K x y = 0) (hn : 3 ≤ n)
    (q : Config (Site R R) n) (η : Site R R → ℝ) :
    flowTrace η (spinQuadratic K) q =
      (n-1 : ℝ)/2 * (∑ x, ∑ y, -K x y *
        inner ℝ (q x : Amb n) (q y : Amb n) * (η x - η y)^2) +
      (n-3 : ℝ) * (∑ x, ∑ y, K x y * η x * η y *
        (1 - inner ℝ (q x : Amb n) (q y : Amb n))) +
      ∑ x, ∑ y, K x y * η x * η y * (1 - inner ℝ (q x : Amb n) (q y : Amb n))^2 := by
  rw [quadratic_trace_expansion CompactPairTrace.proof hn hzero]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

end QuadraticTrace

open QuadraticTrace

theorem CompactQuadraticTrace.proof : CompactQuadraticTrace.Stmt := by
  intro n hn c C rate hc hC hr
  obtain ⟨A, hA, hpath⟩ := exp_squared_path_sum hr
  let P := (Nat.factorial 2 : ℝ) / rate^2 * Real.exp rate
  have hP : 0 < P := by dsimp [P]; positivity
  have hp (r : ℝ) (hr' : 0 ≤ r) : r^2 ≤ P * Real.exp (rate*r) :=
    (pow_le_pow_left₀ hr' (by linarith : r ≤ 1+r) 2).trans
      (LiftEdge.pow_le_exp hr 2 r hr')
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  let D := (n-1 : ℝ) * C*A + C*P*A + 1
  have hn1 : 0 ≤ (n-1 : ℝ) := by linarith
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨2*c, D, by positivity, hD, ?_⟩
  intro R _ _ K hK τ _ _ q hq η hη
  have hη' (x : Site R R) := (hη x).1
  have hd := dirichlet_nonneg η
  have he := cutoffPower_nonneg q η hη'
  have hscalar := hpath R ℝ η
  have hscalar' : ∑ x, ∑ y, Real.exp (-rate * siteDist x y) * ‖η y - η x‖ ^ 2 ≤
      A * dirichlet η := by
    simpa only [Real.norm_eq_abs, sq_abs, dirichlet, Bond.tip] using hscalar
  have hgrad := kernel_dirichlet hr hC.le hK.2.2.2 η hscalar'
  have hv := hpath R (Amb n) (fun x => η x • (q x : Amb n))
  have hv' : ∑ x, ∑ y, Real.exp (-rate * siteDist x y) *
      ‖η y • (q y : Amb n) - η x • (q x : Amb n)‖ ^ 2 ≤
      A * (cutoffPower η q + dirichlet η) := by
    change _ ≤ A * (∑ e : Bond R, ‖η e.tip • (q e.tip : Amb n) -
      η e.1 • (q e.1 : Amb n)‖^2) at hv
    rw [cutoff_dirichlet] at hv
    exact hv
  have hlin := weighted_s_upper hc hK q η hgrad
  have hquart := weighted_quartic_upper hC.le hP.le hK.2.2.2 hp q hq η hη' hv'
  have hfirst := (trace_gradient_upper (K := K) q η).trans hgrad
  rw [trace_split hK.2.1 (by omega)]
  have h1 := mul_le_mul_of_nonneg_left hfirst (by linarith : 0 ≤ (n-1 : ℝ)/2)
  have h2 := mul_le_mul_of_nonneg_left hlin (by linarith : 0 ≤ (n-3 : ℝ))
  have hbound := add_le_add (add_le_add h1 h2) hquart
  have hD1 : (n-2 : ℝ) * C*A ≤ D := by
    dsimp [D]
    nlinarith [mul_pos hC hA, mul_pos (mul_pos hC hP) hA]
  have hD2 : C*P*A ≤ D := by
    dsimp [D]
    nlinarith [mul_nonneg hn1 (mul_nonneg hC.le hA.le)]
  have h3 := mul_le_mul_of_nonneg_right hD1 hd
  have h4 := mul_le_mul_of_nonneg_right hD2
    (mul_nonneg (sq_nonneg τ) (add_nonneg he hd))
  change _ ≤ -(2*c) * (n-3 : ℝ) * cutoffPower η q + D * dirichlet η +
    D * τ^2 * (cutoffPower η q + dirichlet η)
  linarith only [hbound, h3, h4]

end SigmaModel
