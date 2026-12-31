module

public import YMFlow.M2.Proofs.OnEvent.GaussSum
public import YMFlow.Lib.Misc.Misc01

/-!
# OnEvent: `E[𝓡(JB+Z)]` on the torus against `ℤ⁴`, the comparison (09:322-334)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MeasureTheory Finset YMFlow YMFlow.M2 ProbabilityTheory Matrix YMFlow.Lib.Haar
open scoped ENNReal

variable {N : ℕ} {Lc Lf : ℕ+} {ι : Type} [Countable ι] {r : ι → Field ℤ (Lie N) → ℝ} {c₀ C₀ β : ℝ}
  {b : ℕ} {G J : Kern} {GT : Link (Torus Lf) → Link (Torus Lf) → ℝ} {JT : Link (Torus Lf) → Link (Torus Lc) → ℝ}
  {a C : ℝ}

theorem pd_tri (x y z : Pt ℤ) : (pdist x z : ℝ) ≤ pdist x y + pdist y z := by
  exact_mod_cast YMFlow.Lib.LatticeSym.pdist_triangle_HeatOps x y z

theorem pd_comm (x y : Pt ℤ) : (pdist x y : ℝ) = pdist y x := by rw [YMFlow.Lib.LatticeSym.pdist_comm']

/-- The geometry: `T` is a set of fine links around the first coarse link, `B'` is the periodic field near it. -/
structure Geo (b : ℕ) (Lf : ℕ+) {j : ℕ} (es : Fin (j + 1) → Link ℤ) (B : Field (Torus Lc) (Lie N))
    (B' : Field ℤ (Lie N)) (T : Finset (Link ℤ)) (R ρ ρ₀ ρ₁ σ P₀ : ℝ) : Prop where
  R_nonneg : 0 ≤ R
  ρ_nonneg : 0 ≤ ρ
  P_nonneg : 0 ≤ P₀
  hB : ∀ f, ‖B f‖ ≤ P₀
  hB' : ∀ f, ‖B' f‖ ≤ P₀
  T_le : ∀ f ∈ T, (pdist f.1 (coarseZ b (es 0).1) : ℝ) ≤ ρ₀
  T_mem : ∀ f : Link ℤ, (pdist f.1 (coarseZ b (es 0).1) : ℝ) < R + ρ → f ∈ T
  agree : ∀ f ∈ T, ∀ g : Link ℤ, (pdist f.1 (coarseZ b g.1) : ℝ) < ρ₁ → periodic Lc B g = B' g
  near : ∀ i, (pdist (coarseZ b (es 0).1) (coarseZ b (es i).1) : ℝ) ≤ σ
  side₁ : ρ₁ + (R + ρ + σ) ≤ ((Lf : ℕ) : ℝ)
  side₂ : ρ₁ + 2 * ρ₀ ≤ ((Lf : ℕ) : ℝ)

/-- The error of the kernels of the torus. -/
def dK (a C ρ₁ : ℝ) : ℝ := C * Real.exp (-(a * ρ₁)) * Lib.Misc.S a

/-- The error of the expectations at one fine link. -/
def eT (c₀ C₀ β a C R ρ₁ P₀ n : ℝ) : ℝ :=
  4 * efb c₀ C₀ β R + efb c₀ C₀ β 0 * (dK a C ρ₁ * (2 * P₀)) +
    2 * (efb c₀ C₀ β 0 * (n * (Real.sqrt ((n + 1) * dK a C ρ₁) * gm)))

/-- The error of the sums at one fine link. -/
def eL (c₀ C₀ β a C R ρ₁ P₀ n : ℝ) (j : ℕ) : ℝ :=
  mJ a C ^ j * eT c₀ C₀ β a C R ρ₁ P₀ n + j * mJ a C ^ j * dK a C ρ₁ * efb c₀ C₀ β 0 +
    2 * mJ a C ^ j * efb c₀ C₀ β R

section

variable (H : KerDec b Lc Lf G J GT JT a C) (hG : (covMatT (N := N) GT).PosSemidef) (hr : EveryFieldFam c₀ C₀ β r)
  (hM : 0 ≤ C₀ * β ^ C₀) (hfin : ∀ t, ∃ X : Finset (Link ℤ), DependsOn (r t) (X : Set (Link ℤ)))
  {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} {Z : Ω₀ → Field ℤ (Lie N)} [hP : IsProbabilityMeasure P]
  (hZ : IsCentredGaussianField P Z (scalarCov G)) {j : ℕ} (hj : j + 1 < 6) {es : Fin (j + 1) → Link ℤ}
  {Xs : Fin (j + 1) → Lie N} (hX : ∀ i, ‖Xs i‖ ≤ 1) {B : Field (Torus Lc) (Lie N)} {B' : Field ℤ (Lie N)}
  {T : Finset (Link ℤ)} {R ρ ρ₀ ρ₁ σ P₀ : ℝ} (D : Geo (Lc := Lc) b Lf es B B' T R ρ ρ₀ ρ₁ σ P₀)

/-- The sum at the fine link `e` for the torus. -/
def XT (r : ι → Field ℤ (Lie N) → ℝ) (GT : Link (Torus Lf) → Link (Torus Lf) → ℝ)
    (JT : Link (Torus Lf) → Link (Torus Lc) → ℝ) {j : ℕ} (es : Fin (j + 1) → Link ℤ) (Xs : Fin (j + 1) → Lie N)
    (B : Field (Torus Lc) (Lie N)) (e : Link ℤ) : ℝ :=
  ∑' p : ι × (Fin j → Link ℤ), (∏ i, JT (prT Lf p i) (projLink Lc (es i.succ))) *
    ∫ x, DD r e Xs p (periodic Lf (applyJT JT B + fieldOfCoord x)) ∂(multivariateGaussian 0 (covMatT (N := N) GT))

/-- The sum at the fine link `e` on `ℤ⁴`. -/
def YZ (r : ι → Field ℤ (Lie N) → ℝ) (P : Measure Ω₀) (Z : Ω₀ → Field ℤ (Lie N)) (J : Kern) {j : ℕ}
    (es : Fin (j + 1) → Link ℤ) (Xs : Fin (j + 1) → Lie N) (B' : Field ℤ (Lie N)) (e : Link ℤ) : ℝ :=
  ∑' p : ι × (Fin j → Link ℤ), (∏ i, J (p.2 i) (es i.succ)) * ∫ ω, DD r e Xs p (J.act B' + Z ω) ∂P

include H hr hM hfin hX in
omit hP in
theorem int_sum_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → Field ℤ (Lie N)}
    (hA : Measurable A) (hj : j < 6) (e : Link ℤ) {ca : ι × (Fin j → Link ℤ) → ℝ}
    (hc : ∀ p, |ca p| ≤ mJ a C ^ j) :
    |∑' p, ca p * ∫ ω, DD r e Xs p (A ω) ∂μ| ≤ mJ a C ^ j * efb c₀ C₀ β 0 := by
  have hM0 : 0 ≤ efb c₀ C₀ β 0 := mul_nonneg hM (Real.exp_pos _).le
  have hm : 0 ≤ mJ a C ^ j := pow_nonneg (by linarith [mJ_one (a := a) H.C_nonneg]) _
  refine (tsum_bound (mul_nonneg hm hM0) ?_).2
  rw [ENNReal.ofReal_mul hm]
  refine le_trans (ENNReal.tsum_le_tsum fun p => ?_) ((ENNReal.tsum_mul_left).le.trans
    (mul_le_mul_right (tsum_int_all hr hM0 hfin hA (μ := μ) e hj Xs hX) _))
  rw [enorm_mul]
  refine mul_le_mul' ?_ (enorm_integral_le_lintegral_enorm _)
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (hc p)

include H hG hr hM hfin hP hZ hj hX D in
/-- **The sums at one fine link near the centre.** -/
theorem XY_near (e : Link ℤ) (he : (pdist e.1 (coarseZ b (es 0).1) : ℝ) < ρ) :
    |XT r GT JT es Xs B e - YZ r P Z J es Xs B' e| ≤
      eL c₀ C₀ β a C R ρ₁ P₀ (Fintype.card (T × LieIdx N)) j := by
  classical
  have hM0 : ∀ R, 0 ≤ efb c₀ C₀ β R := fun R => mul_nonneg hM (Real.exp_pos _).le
  have hδ : 0 ≤ dK a C ρ₁ := mul_nonneg (mul_nonneg H.C_nonneg (Real.exp_pos _).le) (Lib.Misc.S_nonneg a)
  have hm1 := mJ_one (a := a) H.C_nonneg
  have hm : 0 ≤ mJ a C ^ j := pow_nonneg (by linarith) _
  have hgm := gm_nonneg
  have hP0 := D.P_nonneg
  have hA := near_torus hG (applyJT JT B) T
  have hA' := near_cover hP hZ (J.act B') T
  have hη : 0 ≤ eT c₀ C₀ β a C R ρ₁ P₀ (Fintype.card (T × LieIdx N)) := by
    have := hM0 0; have := hM0 R
    unfold eT; positivity
  have hcmp := near_cmp hr hM hfin D.R_nonneg (e := e) (T := T) (fun f hf => D.T_mem f (by
      have h1 : (ldist e f : ℝ) = pdist f.1 e.1 := pd_comm _ _
      have := pd_tri f.1 e.1 (coarseZ b (es 0).1)
      linarith)) hj Xs hX hA hA' hδ (fun p q => ?_)
      (mul_nonneg hδ (by linarith : 0 ≤ 2 * P₀)) fun f hf => ?_
  rotate_left
  · simp only [covTor, Matrix.submatrix_apply, covMatT, covMatOn]
    split_ifs with h
    · refine H.gT_sub p.1.1 q.1.1 (ρ := ρ₁) ?_
      have h1 := pd_tri p.1.1.1 (coarseZ b (es 0).1) q.1.1.1
      have h2 : (ldist p.1.1 q.1.1 : ℝ) = pdist p.1.1.1 q.1.1.1 := rfl
      rw [pd_comm (coarseZ b (es 0).1)] at h1
      linarith [D.T_le _ p.1.2, D.T_le _ q.1.2, D.side₂]
    · simpa using hδ
  · rw [show periodic Lf (applyJT JT B) f = applyJT JT B (projLink Lf f) from rfl, H.applyJT_eq]
    exact H.act_sub f hP0 (fun g => D.hB _) D.hB' (D.agree f hf)
  have hJn : ∀ p : ι × (Fin j → Link ℤ), (∀ i, (ldist e (p.2 i) : ℝ) < R) → ∀ i,
      |JT (prT Lf p i) (projLink Lc (es i.succ)) - J (p.2 i) (es i.succ)| ≤ dK a C ρ₁ := fun p hp i => by
    refine H.jT_sub _ _ ?_
    have h1 : (ldist e (p.2 i) : ℝ) = pdist (p.2 i).1 e.1 := pd_comm _ _
    have := pd_tri (p.2 i).1 e.1 (coarseZ b (es i.succ).1)
    have := pd_tri e.1 (coarseZ b (es 0).1) (coarseZ b (es i.succ).1)
    linarith [hp i, D.near i.succ, D.side₁]
  have hjd : (0 : ℝ) ≤ j * mJ a C ^ j * dK a C ρ₁ := by positivity
  have hfar := tsum_int_far hr (hM0 0) hfin hA'.meas (μ := P) e D.R_nonneg (by omega) Xs hX
  have hall := (ENNReal.tsum_le_tsum fun p => enorm_integral_le_lintegral_enorm _).trans
    (tsum_int_all hr (hM0 0) hfin hA'.meas (μ := P) e (by omega) Xs hX)
  exact (coef_cmp (near := fun p : ι × (Fin j → Link ℤ) => ∀ i, (ldist e (p.2 i) : ℝ) < R) hm hjd hη (hM0 0)
    (hM0 R) (fun p => abs_prod_le fun i => H.JT_le _ _) (fun p => abs_prod_le fun i => H.J_le _ _)
    (fun p hp => prod_sub_le hm1 hδ _ _ (fun i => H.JT_le _ _) (fun i => H.J_le _ _) (hJn p hp)) hcmp hall hfar).2.2

include H hG hr hM hfin hP hZ hj hX D in
/-- **The derivatives of `E[𝓡(JB+Z)]` on the torus and on `ℤ⁴`.** -/
theorem gauss_sum {RT : Field (Torus Lf) (Lie N) → ℝ}
    (hper : ∀ (A : Field (Torus Lf) (Lie N)) (e : Link ℤ) (e'' : Fin j → Link (Torus Lf)),
      dirDeriv RT A (Fin.cons (projLink Lf e) e'') Xs =
        ∑' fs : (i : Fin j) → {f : Link ℤ // projLink Lf f = e'' i},
          ∑' t, dirDeriv (r t) (periodic Lf A) (Fin.cons e fun i => (fs i).1) Xs)
    (hint : ∀ e' : Fin (j + 1) → Link (Torus Lf), Integrable
      (fun x => dirDeriv RT (applyJT JT B + fieldOfCoord x) e' Xs) (multivariateGaussian 0 (covMatT (N := N) GT)))
    (hsum : Summable fun p : ι × (Fin (j + 1) → Link ℤ) =>
      (∏ i, J (p.2 i) (es i)) * ∫ ω, dirDeriv (r p.1) (J.act B' + Z ω) p.2 Xs ∂P) :
    |∫ x, ∑ e' : Fin (j + 1) → Link (Torus Lf), (∏ i, JT (e' i) (projLink Lc (es i))) *
          dirDeriv RT (applyJT JT B + fieldOfCoord x) e' Xs ∂(multivariateGaussian 0 (covMatT (N := N) GT)) -
        ∑' p : ι × (Fin (j + 1) → Link ℤ),
          (∏ i, J (p.2 i) (es i)) * ∫ ω, dirDeriv (r p.1) (J.act B' + Z ω) p.2 Xs ∂P| ≤
      C * Lib.Misc.S a * eL c₀ C₀ β a C R ρ₁ P₀ (Fintype.card (T × LieIdx N)) j +
        C * Real.exp (-(a * ρ)) * Lib.Misc.S a * (2 * (mJ a C ^ j * efb c₀ C₀ β 0)) := by
  have hM0 : ∀ R, 0 ≤ efb c₀ C₀ β R := fun R => mul_nonneg hM (Real.exp_pos _).le
  have hδ : 0 ≤ dK a C ρ₁ := mul_nonneg (mul_nonneg H.C_nonneg (Real.exp_pos _).le) (Lib.Misc.S_nonneg a)
  have hm : 0 ≤ mJ a C ^ j := pow_nonneg (by linarith [mJ_one (a := a) H.C_nonneg]) _
  have hgm := gm_nonneg
  have hP0 := D.P_nonneg
  have hA := near_torus hG (applyJT JT B) T
  have hA' := near_cover hP hZ (J.act B') T
  set μ := multivariateGaussian 0 (covMatT (N := N) GT)
  set w : (Fin j → Link (Torus Lf)) → ℝ := fun e'' => ∏ i, JT (e'' i) (projLink Lc (es i.succ))
  have hcons : ∀ e' : Fin (j + 1) → Link (Torus Lf), ∏ i, JT (e' i) (projLink Lc (es i)) =
      JT (e' 0) (projLink Lc (es 0)) * w (Fin.tail e') := fun e' => Fin.prod_univ_succ _
  have hw : ∀ p : ι × (Fin j → Link ℤ), |w (prT Lf p)| ≤ mJ a C ^ j := fun p => abs_prod_le fun i => H.JT_le _ _
  have e1 : ∫ x, ∑ e' : Fin (j + 1) → Link (Torus Lf), (∏ i, JT (e' i) (projLink Lc (es i))) *
      dirDeriv RT (applyJT JT B + fieldOfCoord x) e' Xs ∂μ =
      ∑ e0, JT e0 (projLink Lc (es 0)) * ∫ x, ∑ e'', w e'' *
        dirDeriv RT (applyJT JT B + fieldOfCoord x) (Fin.cons e0 e'') Xs ∂μ := by
    have hi : ∀ e0 : Link (Torus Lf), Integrable (fun x => ∑ e'', w e'' *
        dirDeriv RT (applyJT JT B + fieldOfCoord x) (Fin.cons e0 e'') Xs) μ := fun e0 =>
      integrable_finsetSum _ fun e'' _ => (hint _).const_mul _
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun e0 _ => (hi e0).const_mul _]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    beta_reduce
    rw [← (Fin.consEquiv fun _ => Link (Torus Lf)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e0 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e'' _ => ?_
    rw [hcons, mul_assoc]
    rfl
  have e2 : ∀ e : Link ℤ, ∫ x, ∑ e'', w e'' *
      dirDeriv RT (applyJT JT B + fieldOfCoord x) (Fin.cons (projLink Lf e) e'') Xs ∂μ = XT r GT JT es Xs B e :=
    fun e => by
      rw [XT, ← int_coef_sum hr (hM0 0) hfin hA.meas e (by omega) Xs hX hw]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      exact periodic_sum hr (hM0 0) (by omega) Xs hX _ e (hper _ e) w
  have e3 : ∑' p : ι × (Fin (j + 1) → Link ℤ),
      (∏ i, J (p.2 i) (es i)) * ∫ ω, dirDeriv (r p.1) (J.act B' + Z ω) p.2 Xs ∂P =
      ∑' e, J e (es 0) * YZ r P Z J es Xs B' e := by
    set Eq : Link ℤ × (ι × (Fin j → Link ℤ)) ≃ ι × (Fin (j + 1) → Link ℤ) :=
      { toFun := fun q => (q.2.1, Fin.cons q.1 q.2.2)
        invFun := fun p => (p.2 0, (p.1, Fin.tail p.2))
        left_inv := fun q => by simp
        right_inv := fun p => by simp }
    rw [← Eq.tsum_eq]
    refine (Summable.tsum_prod ((Eq.summable_iff).2 hsum)).trans ?_
    refine tsum_congr fun e => ?_
    rw [YZ, ← tsum_mul_left]
    refine tsum_congr fun p => ?_
    show (∏ i, J ((Fin.cons e p.2 : Fin (j + 1) → Link ℤ) i) (es i)) * _ = _
    rw [Fin.prod_univ_succ, mul_assoc]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rfl
  rw [e1, H.sum_col (es 0) (fun e0 => ∫ x, ∑ e'', w e'' *
    dirDeriv RT (applyJT JT B + fieldOfCoord x) (Fin.cons e0 e'') Xs ∂μ), e3]
  simp only [e2]
  refine col_cmp H (es 0) ?_ (mul_nonneg hm (hM0 0))
    (fun e => int_sum_le H hr hM hfin hX hA.meas (by omega) e hw)
    (fun e => int_sum_le H hr hM hfin hX hA'.meas (by omega) e fun p => abs_prod_le fun i => H.J_le _ _)
    fun e he => XY_near H hG hr hM hfin hZ hj hX D e he
  have := hM0 0; have := hM0 R
  unfold eL eT; positivity

end

end YMFlow.M2.Proofs.OnEvent
