module

public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.M2.Proofs.OnEvent.ExactS
public import YMFlow.M2.Proofs.OnEvent.Hermite

/-!
# OnEvent: from the moments to the derivatives of the Gaussian step (09:336-356)

* `assemble`: the moments are replaced by the truncated series of the formal averages minus the covariances with
  `𝓡`;
* `dS`: the combination `kapL` of the formal averages is the derivative of `½⟨B,K'B⟩ + Σ_j s^j P_j`;
* `neg_linK_cov`: the part linear in `𝓡` is the derivative of `E[𝓡(JB+Z)]`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MeasureTheory ProbabilityTheory Finset YMFlow YMFlow.Lib.Series YMFlow.Lib.Poly

/-! ## The errors -/

/-- **The combination of the errors**, at one coarse field. -/
theorem assemble {ι : Type*} (L : List ι) {Mt a G C G0 C0 : List ι → ℝ} {P E M x η δ ρ σ : ℝ} (hP : 1 ≤ P)
    (hE : 0 ≤ E) (hE1 : E ≤ 1) (hM : 1 ≤ M) (hx : 0 ≤ x) (hx1 : x ≤ 1) (hδ1 : δ ≤ 1)
    (h1 : ∀ L', L'.Sublist L → |Mt L' - a L'| ≤ E + M * x) (h2 : ∀ L', L'.Sublist L → |a L'| ≤ P)
    (h3 : ∀ L', L'.Sublist L → |a L' - (G L' - C L')| ≤ η) (h4 : ∀ L', L'.Sublist L → |G L'| ≤ P)
    (h5 : ∀ L', L'.Sublist L → |G0 L'| ≤ P) (h6 : ∀ L', L'.Sublist L → |G L' - G0 L'| ≤ ρ)
    (h7 : ∀ L', L'.Sublist L → |C L'| ≤ δ) (h8 : ∀ L', L'.Sublist L → |C L' - C0 L'| ≤ σ) :
    |kapL L Mt - (kapL L G - linK L G0 C0)| ≤
      100 * (P + 1) ^ 2 * (E + M ^ 3 * x + η + δ ^ 2 + ρ * δ + σ) := by
  have r := List.Sublist.refl L
  have hη : 0 ≤ η := (abs_nonneg _).trans (h3 L r)
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (h7 L r)
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans (h6 L r)
  have hσ : 0 ≤ σ := (abs_nonneg _).trans (h8 L r)
  have hMx : 0 ≤ M * x := by positivity
  set Q := P + 1
  have hQ1 : 1 ≤ Q := by simp only [Q]; linarith
  have hPQ : P ≤ Q := by simp only [Q]; linarith
  -- the moments and the averages
  have e1 : |kapL L Mt - kapL L a| ≤ 13 * (Q + M * x) ^ 2 * (E + M * x) :=
    abs_kapL_sub_le L (by linarith) (fun L' hL' => by
      have h := (abs_sub_abs_le_abs_sub (Mt L') (a L')).trans (h1 L' hL')
      have := h2 L' hL'
      simp only [Q]; linarith) (fun L' hL' => (h2 L' hL').trans (by linarith)) h1
  have e2 : |kapL L a - kapL L fun L' => G L' - C L'| ≤ 13 * Q ^ 2 * η :=
    abs_kapL_sub_le L hQ1 (fun L' hL' => (h2 L' hL').trans hPQ) (fun L' hL' =>
      (abs_sub _ _).trans (add_le_add (h4 L' hL') ((h7 L' hL').trans hδ1))) h3
  have e3 := abs_kapL_lin_le L hP hδ1 h4 h7
  have e4 := abs_linK_sub_le L hP h4 h5 h7 h6 h8
  have hx2 : x ^ 2 ≤ x := by nlinarith
  have hx3 : x ^ 3 ≤ x := by nlinarith [pow_nonneg hx 2]
  have hQ2 : 1 ≤ Q ^ 2 := one_le_pow₀ hQ1
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hM3 : M ≤ M ^ 3 := by nlinarith
  have hM23 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM (by norm_num)
  have f1 : (Q + M * x) ^ 2 * (E + M * x) ≤ 2 * Q ^ 2 * E + 6 * (Q ^ 2 * (M ^ 3 * x)) := by
    have g1 : (Q + M * x) ^ 2 ≤ 2 * Q ^ 2 + 2 * (M * x) ^ 2 := by nlinarith [sq_nonneg (Q - M * x)]
    have g2 : (Q + M * x) ^ 2 * (E + M * x) ≤ (2 * Q ^ 2 + 2 * (M * x) ^ 2) * (E + M * x) :=
      mul_le_mul_of_nonneg_right g1 (by positivity)
    have g3 : (M * x) ^ 2 * E ≤ M ^ 3 * x := by
      calc (M * x) ^ 2 * E ≤ (M * x) ^ 2 * 1 := mul_le_mul_of_nonneg_left hE1 (by positivity)
        _ = M ^ 2 * x ^ 2 := by ring
        _ ≤ M ^ 3 * x := mul_le_mul hM23 hx2 (by positivity) (by positivity)
    have g4 : (M * x) ^ 2 * (M * x) ≤ M ^ 3 * x := by
      calc (M * x) ^ 2 * (M * x) = M ^ 3 * x ^ 3 := by ring
        _ ≤ M ^ 3 * x := mul_le_mul_of_nonneg_left hx3 (by positivity)
    have g5 : Q ^ 2 * (M * x) ≤ Q ^ 2 * (M ^ 3 * x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM3 hx) (by positivity)
    have g6 : M ^ 3 * x ≤ Q ^ 2 * (M ^ 3 * x) := le_mul_of_one_le_left (by positivity) hQ2
    nlinarith
  have hP2 : P ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (by linarith) hPQ 2
  have hPQ2 : P ≤ Q ^ 2 := by nlinarith
  have f3 : 13 * P * δ ^ 2 ≤ 13 * Q ^ 2 * δ ^ 2 := by gcongr
  have f4 : 25 * P ^ 2 * (ρ * δ + σ) ≤ 25 * Q ^ 2 * (ρ * δ + σ) := by gcongr
  have tot : |kapL L Mt - (kapL L G - linK L G0 C0)| ≤ 13 * (Q + M * x) ^ 2 * (E + M * x) + 13 * Q ^ 2 * η +
      13 * P * δ ^ 2 + 25 * P ^ 2 * (ρ * δ + σ) := by
    have : kapL L Mt - (kapL L G - linK L G0 C0) = (kapL L Mt - kapL L a) +
        (kapL L a - kapL L fun L' => G L' - C L') + ((kapL L fun L' => G L' - C L') - (kapL L G - linK L G C)) -
        (linK L G C - linK L G0 C0) := by ring
    rw [this]
    exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add e1 e2)) e3)) e4)
  refine tot.trans ?_
  have z1 : 0 ≤ Q ^ 2 * E := by positivity
  have z2 : 0 ≤ Q ^ 2 * (M ^ 3 * x) := by positivity
  have z3 : 0 ≤ Q ^ 2 * η := by positivity
  have z4 : 0 ≤ Q ^ 2 * δ ^ 2 := by positivity
  have z5 : 0 ≤ Q ^ 2 * (ρ * δ) := by positivity
  have z6 : 0 ≤ Q ^ 2 * σ := by positivity
  nlinarith

/-! ## The derivative of the formal series -/

section Formal

variable {A R ι : Type*} [CommRing A] [Algebra ℝ A] [CommRing R] [Algebra ℝ R]

/-- The iterated derivative of `κ + P`, the first derivative being `∂_aP + κ_a`. -/
def dS (F : FormalData A R ι) : List ι → PowerSeries R
  | [] => 0
  | [a] => liftS (F.dR a) F.Pser + PowerSeries.C (F.kap a)
  | b :: L => liftS (F.dR b) (dS F L)

theorem kapL_avg (F : FormalData A R ι) (L : List ι) (hL : L ≠ []) (hL3 : L.length ≤ 3) :
    kapL L (fun L' => F.avg (F.Dl L')) = dS F L := by
  rcases L with _ | ⟨c, _ | ⟨b, _ | ⟨a, _ | ⟨_, L⟩⟩⟩⟩
  · exact absurd rfl hL
  · rw [kapL, dS, F.deriv_one]
  · rw [kapL, dS, dS, F.deriv_two]
    all_goals (intro h; cases h)
  · rw [kapL, dS, dS, dS, F.deriv_three]
    all_goals (intro h; cases h)
  · simp only [List.length_cons] at hL3; omega

end Formal

variable {N : ℕ} {Lc Lf : ℕ+}

/-- The iterated derivatives of a polynomial of the coarse field. -/
def itC : List (Cs Lc N) → MvPolynomial (Cs Lc N) ℝ → MvPolynomial (Cs Lc N) ℝ
  | [], p => p
  | b :: L, p => MvPolynomial.pderiv b (itC L p)

variable {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ} {J : Link (Torus Lf) → Link (Torus Lc) → ℝ}
  {T : Link (Torus Lc) → Link (Torus Lf) → ℝ} {K' : Link (Torus Lc) → Link (Torus Lc) → ℝ}

/-- The derivatives of `½⟨B,K'B⟩`. -/
def kdv (K' : Link (Torus Lc) → Link (Torus Lc) → ℝ) : List (Cs Lc N) → MvPolynomial (Cs Lc N) ℝ
  | [] => 0
  | [a] => kapT K' a
  | b :: L => MvPolynomial.pderiv b (kdv K' L)

theorem coeff_dS (R : StepRel Γ J T K') (y : ℕ → MvPolynomial (Sl Lc Lf N) ℝ) (L : List (Cs Lc N)) (hL : L ≠ [])
    (k : ℕ) : PowerSeries.coeff k (dS (fdT R y) L) =
      itC L (PowerSeries.coeff k (fdT R y).Pser) + if k = 0 then kdv K' L else 0 := by
  induction L with
  | nil => exact absurd rfl hL
  | cons b L ih =>
    rcases L with _ | ⟨a, L⟩
    · rw [dS, map_add, coeff_liftS, PowerSeries.coeff_C]
      rfl
    · have h1 : dS (fdT R y) (b :: a :: L) = liftS ((fdT R y).dR b) (dS (fdT R y) (a :: L)) := by
        rw [dS]; intro h; cases h
      have h2 : kdv (N := N) K' (b :: a :: L) = MvPolynomial.pderiv b (kdv K' (a :: L)) := by
        rw [kdv]; intro h; cases h
      rw [h1, coeff_liftS, ih (by simp), map_add, h2, itC]
      congr 1
      split_ifs
      · rfl
      · exact map_zero _

theorem coeff_zero_Pser (R : StepRel Γ J T K') (y : ℕ → MvPolynomial (Sl Lc Lf N) ℝ) :
    PowerSeries.coeff 0 (fdT R y).Pser = 0 := by
  rw [FormalData.Pser, logN, PowerSeries.coeff_mk]; simp

/-- The derivative of `½⟨B,K'B⟩ + Σ_{1≤j≤n} s^jP_j` at `B`. -/
def Tform (R : StepRel Γ J T K') (y : ℕ → MvPolynomial (Sl Lc Lf N) ℝ) (s : ℝ) (n : ℕ) (L : List (Cs Lc N))
    (B : Field (Torus Lc) (Lie N)) : ℝ :=
  MvPolynomial.eval (coordC B) (kdv K' L) +
    ∑ j ∈ Icc 1 n, s ^ j * MvPolynomial.eval (coordC B) (itC L (PowerSeries.coeff j (fdT R y).Pser))

theorem itC_zero (L : List (Cs Lc N)) : itC L (0 : MvPolynomial (Cs Lc N) ℝ) = 0 := by
  induction L with
  | nil => rfl
  | cons b L ih => rw [itC, ih, map_zero]

theorem evn_dS (R : StepRel Γ J T K') (y : ℕ → MvPolynomial (Sl Lc Lf N) ℝ) (s : ℝ) (n : ℕ) (L : List (Cs Lc N))
    (hL : L ≠ []) (B : Field (Torus Lc) (Lie N)) :
    evn s n (PowerSeries.map (MvPolynomial.eval (coordC B)) (dS (fdT R y) L)) = Tform R y s n L B := by
  have hr : range (n + 1) = insert 0 (Icc 1 n) := by ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [evn, hr, Finset.sum_insert (by simp), Tform]
  congr 1
  · rw [PowerSeries.coeff_map, coeff_dS R y L hL, coeff_zero_Pser, itC_zero, if_pos rfl, zero_add, pow_zero, one_mul]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have := (mem_Icc.1 hk).1
    rw [PowerSeries.coeff_map, coeff_dS R y L hL, if_neg (by omega), add_zero]

/-- **`kapL` of the truncated formal averages is the derivative of the polynomial part.** -/
theorem abs_kapL_sub_Tform_le (R : StepRel Γ J T K') (y : ℕ → MvPolynomial (Sl Lc Lf N) ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hs1 : s ≤ 1) (n : ℕ) (L : List (Cs Lc N)) (hL : L ≠ []) (hL3 : L.length ≤ 3) (B : Field (Torus Lc) (Lie N))
    {P : ℝ} (hP : 1 ≤ P) (h : ∀ L', L'.Sublist L → ∀ k ≤ n,
      |MvPolynomial.eval (coordC B) (PowerSeries.coeff k ((fdT R y).avg ((fdT R y).Dl L')))| ≤ P) :
    |(kapL L fun L' => evn s n (PowerSeries.map (MvPolynomial.eval (coordC B)) ((fdT R y).avg ((fdT R y).Dl L')))) -
      Tform R y s n L B| ≤ s ^ (n + 1) * (7 * (((n : ℝ) + 1) ^ 3 * P ^ 3)) := by
  have h1 := abs_evn_kapL_le hs hs1 n L (A := fun L' => PowerSeries.map (MvPolynomial.eval (coordC B))
    ((fdT R y).avg ((fdT R y).Dl L'))) hP fun L' hL' k hk => by rw [PowerSeries.coeff_map]; exact h L' hL' k hk
  rw [← map_kapL, kapL_avg _ L hL hL3, evn_dS R y s n L hL B] at h1
  rwa [abs_sub_comm]

/-! ## The order zero -/

/-- The linear form `(T̄Z)_b` in the coordinates. -/
def tauT (T : Link (Torus Lc) → Link (Torus Lf) → ℝ) (b : Cs Lc N) : Link (Torus Lf) × LieIdx N → ℝ :=
  fun p => if p.2 = b.2 then T b.1 p.1 else 0

theorem zf_tauT (T : Link (Torus Lc) → Link (Torus Lf) → ℝ) (b : Cs Lc N)
    (x : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N)) : zf (tauT T b) x = ∑ e, T b.1 e * x (e, b.2) := by
  rw [zf_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [tauT, ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ, if_true]

/-- `B - T̄(JB+Z) = K'B - T̄Z`. -/
theorem eval_lamT (R : StepRel Γ J T K') (b : Cs Lc N) (B : Field (Torus Lc) (Lie N))
    (x : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N)) :
    MvPolynomial.eval (cW (applyJT J B + fieldOfCoord x) B) (lamT T b) =
      MvPolynomial.eval (coordC B) (kapT K' b) - zf (tauT T b) x := by
  have h1 := congrArg (MvPolynomial.eval (coordC B)) (sum_T_phiJ (N := N) R b)
  rw [map_sub, map_sum, MvPolynomial.eval_X] at h1
  simp only [map_mul, MvPolynomial.eval_C, eval_phiJ, cW_apply_inl] at h1
  rw [lamT, map_sub, map_sum, MvPolynomial.eval_X, zf_tauT, cW_apply_inr]
  simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, cW_apply_inl, Pi.add_apply, inner_add_right,
    YMFlow.Lib.SUChart.inner_fieldOfCoord, mul_add, Finset.sum_add_distrib]
  rw [h1]
  simp only [coordC]
  ring

open Classical in
/-- The identity matrix of the coarse coordinates. -/
def dlt (b a : Cs Lc N) : ℝ := if b = a then 1 else 0

/-- **The operators of order zero are the Hermite polynomials.** -/
theorem eval_coeff_zero_dop (R : StepRel Γ J T K') (y : ℕ → MvPolynomial (Sl Lc Lf N) ℝ) (L : List (Cs Lc N))
    (hL : L ≠ []) (hL3 : L.length ≤ 3) (B : Field (Torus Lc) (Lie N))
    (x : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N)) :
    fP (PowerSeries.coeff 0 (dop (Lam T y) L)) (applyJT J B + fieldOfCoord x) B =
      Wp (tauT T) (fun b => MvPolynomial.eval (coordC B) (kapT K' b)) dlt L x := by
  classical
  set w := cW (applyJT J B + fieldOfCoord x) B
  have e0 : ∀ L', MvPolynomial.eval w (PowerSeries.coeff 0 (Lam T y L')) = MvPolynomial.eval w (itP L' (y0q T)) := by
    intro L'; rw [Lam, PowerSeries.coeff_mk, yt, if_pos rfl]
  have e1 : ∀ a, MvPolynomial.eval w (itP [a] (y0q T)) =
      MvPolynomial.eval (coordC B) (kapT K' a) - zf (tauT T a) x := fun a => by
    rw [itP, itP, pderiv_y0q]; exact eval_lamT R a B x
  have e2' : ∀ b a : Cs Lc N, itP [b, a] (y0q (Lf := Lf) T) =
      if a = b then (1 : MvPolynomial (Sl Lc Lf N) ℝ) else 0 := fun b a => by
    rw [itP, itP, itP, pderiv_y0q, pderiv_lamT]
  have e2 : ∀ b a, MvPolynomial.eval w (itP [b, a] (y0q T)) = dlt b a := fun b a => by
    rw [e2', dlt]
    by_cases h : a = b
    · rw [if_pos h, if_pos h.symm, map_one]
    · rw [if_neg h, if_neg (Ne.symm h), map_zero]
  have e3 : ∀ c b a, MvPolynomial.eval w (itP [c, b, a] (y0q T)) = 0 := fun c b a => by
    rw [show itP [c, b, a] (y0q (Lf := Lf) T) = MvPolynomial.pderiv (Sum.inr c.1, c.2) (itP [b, a] (y0q T)) from rfl, e2']
    split_ifs <;> simp
  have hc : fP (PowerSeries.coeff 0 (dop (Lam T y) L)) (applyJT J B + fieldOfCoord x) B =
      dop (fun L' => MvPolynomial.eval w (itP L' (y0q T))) L := by
    have h := map_dop ((MvPolynomial.eval w).comp PowerSeries.constantCoeff) (Lam T y) L
    rw [RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
    refine h.trans (dop_congr L fun L' _ _ _ => ?_)
    rw [RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, e0]
  rw [hc]
  rcases L with _ | ⟨c, _ | ⟨b, _ | ⟨a, _ | ⟨_, L⟩⟩⟩⟩
  · exact absurd rfl hL
  · simp only [dop, Wp, e1]; ring
  · simp only [dop, Wp, e1, e2]; ring
  · simp only [dop, Wp, e1, e2, e3]; ring
  · simp only [List.length_cons] at hL3; omega

/-- **The part linear in `𝓡`** is the Gaussian average of the derivatives of `𝓡`. -/
theorem neg_linK_cov (hΓ : CovPSDT N Γ) (R : StepRel Γ J T K') (y : ℕ → MvPolynomial (Sl Lc Lf N) ℝ)
    (L : List (Cs Lc N)) (hL : L ≠ []) (hL3 : L.length ≤ 3) (B : Field (Torus Lc) (Lie N))
    {g : Field (Torus Lf) (Lie N) → ℝ} (hg : BD 3 fun x => g (applyJT J B + fieldOfCoord x)) :
    -linK L (fun L' => gaussExpT (N := N) Γ fun Z => fP (PowerSeries.coeff 0 (dop (Lam T y) L')) (applyJT J B + Z) B)
      (fun L' => M2.gaussCovT (N := N) Γ
        (fun Z => fP (PowerSeries.coeff 0 (dop (Lam T y) L')) (applyJT J B + Z) B) fun Z => g (applyJT J B + Z)) =
      ∫ x, ddL (covMatT (N := N) Γ) (tauT T) (fun x => g (applyJT J B + fieldOfCoord x)) L x
        ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) := by
  rw [← neg_linK_eq (τ := tauT T) (k := fun b => MvPolynomial.eval (coordC B) (kapT K' b)) (δ := dlt) hΓ hg L hL hL3]
  congr 1
  have e : ∀ L', L' ≠ [] → L'.length ≤ 3 → ∀ x : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N),
      fP (PowerSeries.coeff 0 (dop (Lam T y) L')) (applyJT J B + fieldOfCoord x) B =
        Wp (tauT T) (fun b => MvPolynomial.eval (coordC B) (kapT K' b)) dlt L' x := fun L' h1 h2 x =>
    eval_coeff_zero_dop R y L' h1 h2 B x
  have e1 : ∀ L', L' ≠ [] → L'.length ≤ 3 →
      (gaussExpT (N := N) Γ fun Z => fP (PowerSeries.coeff 0 (dop (Lam T y) L')) (applyJT J B + Z) B) =
        ∫ x, Wp (tauT T) (fun b => MvPolynomial.eval (coordC B) (kapT K' b)) dlt L' x
          ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) := fun L' h1 h2 => by
    rw [gaussExpT]; simp only [e L' h1 h2]
  have e2 : ∀ L', L' ≠ [] → L'.length ≤ 3 → M2.gaussCovT (N := N) Γ
      (fun Z => fP (PowerSeries.coeff 0 (dop (Lam T y) L')) (applyJT J B + Z) B) (fun Z => g (applyJT J B + Z)) =
      ∫ x, Wp (tauT T) (fun b => MvPolynomial.eval (coordC B) (kapT K' b)) dlt L' x *
          g (applyJT J B + fieldOfCoord x) ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) -
        (∫ x, Wp (tauT T) (fun b => MvPolynomial.eval (coordC B) (kapT K' b)) dlt L' x
          ∂(multivariateGaussian 0 (covMatT (N := N) Γ))) *
          ∫ x, g (applyJT J B + fieldOfCoord x) ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) := fun L' h1 h2 => by
    rw [M2.gaussCovT, e1 L' h1 h2]
    simp only [gaussExpT, e L' h1 h2]
  rcases L with _ | ⟨c, _ | ⟨b, _ | ⟨a, _ | ⟨_, L⟩⟩⟩⟩
  · exact absurd rfl hL
  · simp only [linK]
    rw [e2 [c] (by simp) (by simp)]
  · simp only [linK]
    rw [e2 [c, b] (by simp) (by simp), e2 [c] (by simp) (by simp), e2 [b] (by simp) (by simp),
      e1 [c] (by simp) (by simp), e1 [b] (by simp) (by simp)]
  · simp only [linK]
    rw [e2 [c, b, a] (by simp) (by simp), e2 [c, b] (by simp) (by simp), e2 [c, a] (by simp) (by simp),
      e2 [b, a] (by simp) (by simp), e2 [c] (by simp) (by simp), e2 [b] (by simp) (by simp),
      e2 [a] (by simp) (by simp), e1 [c, b] (by simp) (by simp), e1 [c, a] (by simp) (by simp),
      e1 [b, a] (by simp) (by simp), e1 [c] (by simp) (by simp), e1 [b] (by simp) (by simp),
      e1 [a] (by simp) (by simp)]
  · simp only [List.length_cons] at hL3; omega

end YMFlow.M2.Proofs.OnEvent
