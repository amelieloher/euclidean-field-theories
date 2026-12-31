module

public import YMFlow.M2.Proofs.OnEvent.Formal
import YMFlow.Lib.Series.Series06

/-!
# OnEvent: the formal averages on the torus

The instance of `FormalData` for the Gaussian step: `A = ℝ[fine and coarse coordinates]`, `R = ℝ[coarse
coordinates]`, `E p (B) = E[p(JB + Z, B)]`, `λ_b = B_b - (T̄A)_b = ∂_bY_0`, `κ_b = (K'B)_b`. The rule is Gaussian
integration by parts with `T̄Γ = Jᵀ` and `K' = 1 - T̄J`. The values of the averages are `formalAvgT`,
those of `-log E(e)` the cumulant sums of (e.cumulants).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MvPolynomial Finset YMFlow YMFlow.Lib.Series YMFlow.Lib.Poly YMFlow.Lib.Gaussian

variable {N : ℕ} {Lc Lf : ℕ+}

/-- The coordinates of a coarse field. -/
abbrev Cs (Lc : ℕ+) (N : ℕ) : Type := Link (Torus Lc) × LieIdx N

/-- The substitution `A = JB`. -/
def phiJ (J : Link (Torus Lf) → Link (Torus Lc) → ℝ) : Sl Lc Lf N → MvPolynomial (Cs Lc N) ℝ
  | (Sum.inl x, α) => ∑ f, C (J x f) * X (f, α)
  | (Sum.inr f, α) => X (f, α)

theorem heatT_add (G : Sl Lc Lf N → Sl Lc Lf N → ℝ) (p q : MvPolynomial (Sl Lc Lf N) ℝ) :
    heatT G (p + q) = heatT G p + heatT G q := by
  set M := max (p + q).totalDegree (max p.totalDegree q.totalDegree) + 1
  rw [← heatN_eq_heatT G (N := M) (by omega), ← heatN_eq_heatT G (N := M) (p := p) (by omega),
    ← heatN_eq_heatT G (N := M) (p := q) (by omega), heatN_add]

theorem heatT_C_mul (G : Sl Lc Lf N → Sl Lc Lf N → ℝ) (c : ℝ) (p : MvPolynomial (Sl Lc Lf N) ℝ) :
    heatT G (C c * p) = C c * heatT G p := by
  set M := max (C c * p).totalDegree p.totalDegree + 1
  rw [← heatN_eq_heatT G (N := M) (by omega), ← heatN_eq_heatT G (N := M) (p := p) (by omega), heatN_C_mul]

theorem pderiv_heatT (G : Sl Lc Lf N → Sl Lc Lf N → ℝ) (b : Sl Lc Lf N) (p : MvPolynomial (Sl Lc Lf N) ℝ) :
    pderiv b (heatT G p) = heatT G (pderiv b p) := by
  set M := max p.totalDegree (pderiv b p).totalDegree + 1
  rw [← heatN_eq_heatT G (N := M) (by omega), ← heatN_eq_heatT G (N := M) (p := pderiv b p) (by omega),
    pderiv_heatN]

/-- `E[p(JB + Z, B)]` as a polynomial of `B`. -/
def EJ (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ) :
    MvPolynomial (Sl Lc Lf N) ℝ →ₗ[ℝ] MvPolynomial (Cs Lc N) ℝ where
  toFun p := aeval (phiJ J) (heatT (ghat Γ) p)
  map_add' p q := by rw [heatT_add, map_add]
  map_smul' c p := by rw [smul_eq_C_mul, heatT_C_mul, map_mul, RingHom.id_apply, smul_eq_C_mul, algHom_C]; rfl

theorem EJ_apply (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (p : MvPolynomial (Sl Lc Lf N) ℝ) : EJ Γ J p = aeval (phiJ J) (heatT (ghat Γ) p) := rfl

/-- `λ_b = B_b - (T̄A)_b`. -/
def lamT (T : Link (Torus Lc) → Link (Torus Lf) → ℝ) (b : Cs Lc N) : MvPolynomial (Sl Lc Lf N) ℝ :=
  X (Sum.inr b.1, b.2) - ∑ x, C (T b.1 x) * X (Sum.inl x, b.2)

/-- `κ_b = (K'B)_b`. -/
def kapT (K' : Link (Torus Lc) → Link (Torus Lc) → ℝ) (b : Cs Lc N) : MvPolynomial (Cs Lc N) ℝ :=
  ∑ f, C (K' b.1 f) * X (f, b.2)

/-- The relations of the Gaussian step between `Γ`, `J`, `T̄`, `K'`. -/
structure StepRel (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (T : Link (Torus Lc) → Link (Torus Lf) → ℝ) (K' : Link (Torus Lc) → Link (Torus Lc) → ℝ) : Prop where
  symm : ∀ e e', Γ e e' = Γ e' e
  hJ : ∀ e f, J e f = ∑ e', Γ e e' * T f e'
  hK : ∀ f f', K' f f' = (if f = f' then 1 else 0) - ∑ e, T f e * J e f'

variable {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ} {J : Link (Torus Lf) → Link (Torus Lc) → ℝ}
  {T : Link (Torus Lc) → Link (Torus Lf) → ℝ} {K' : Link (Torus Lc) → Link (Torus Lc) → ℝ}

/-- The chain rule of a substitution. -/
theorem pderiv_aeval {σ τ : Type*} [Fintype σ] [DecidableEq σ] (φ : σ → MvPolynomial τ ℝ) (b : τ)
    (q : MvPolynomial σ ℝ) :
    pderiv b (aeval φ q) = ∑ i, aeval φ (pderiv i q) * pderiv b (φ i) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p a hp =>
    have h : ∀ i, aeval φ (pderiv i (p * X a)) * pderiv b (φ i) =
        aeval φ (pderiv i p) * pderiv b (φ i) * φ a + if i = a then aeval φ p * pderiv b (φ a) else 0 := by
      intro i
      rw [pderiv_mul, map_add, map_mul, map_mul, aeval_X]
      split_ifs with hi
      · subst hi; rw [pderiv_X_self, map_one]; ring
      · rw [pderiv_X_of_ne (Ne.symm hi), map_zero]; ring
    rw [map_mul, aeval_X, pderiv_mul, hp, Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib,
      Finset.sum_ite_eq' univ a, if_pos (mem_univ _), Finset.sum_mul]

/-- The chain rule of the substitution `A = JB`. -/
theorem pderiv_aeval_phiJ (b : Cs Lc N) (q : MvPolynomial (Sl Lc Lf N) ℝ) :
    pderiv b (aeval (phiJ J) q) = aeval (phiJ J) (pderiv (Sum.inr b.1, b.2) q) +
      ∑ x, C (J x b.1) * aeval (phiJ J) (pderiv (Sum.inl x, b.2) q) := by
  obtain ⟨b, β⟩ := b
  have h1 : ∀ x α, pderiv (b, β) (phiJ (N := N) J (Sum.inl x, α)) = if α = β then C (J x b) else 0 := by
    intro x α
    simp only [phiJ, map_sum, pderiv_C_mul]
    split_ifs with h
    · subst h
      rw [Finset.sum_eq_single b (fun f _ hf => by rw [pderiv_X_of_ne (by simp [hf]), mul_zero]) (by simp),
        pderiv_X_self, mul_one]
    · exact Finset.sum_eq_zero fun f _ => by rw [pderiv_X_of_ne (by simp [h]), mul_zero]
  have h2 : ∀ f α, pderiv (b, β) (phiJ (N := N) J (Sum.inr f, α)) =
      if α = β then (if f = b then 1 else 0) else 0 := by
    intro f α
    simp only [phiJ]
    split_ifs with h h'
    · rw [h, h', pderiv_X_self]
    · rw [pderiv_X_of_ne (by simp [h'])]
    · rw [pderiv_X_of_ne (by simp [h])]
  rw [pderiv_aeval, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [h1, h2, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', mem_univ, if_true]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- `T̄J = 1 - K'` on the coordinates. -/
theorem sum_T_phiJ (R : StepRel Γ J T K') (b : Cs Lc N) :
    ∑ x, C (T b.1 x) * phiJ (N := N) J (Sum.inl x, b.2) = X b - kapT K' b := by
  have h : ∀ f, ∑ x, T b.1 x * J x f = (if b.1 = f then 1 else 0) - K' b.1 f := fun f => by
    rw [R.hK]; ring
  simp only [phiJ, Finset.mul_sum, ← mul_assoc, ← C_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← map_sum, h, map_sub, sub_mul, Finset.sum_sub_distrib, kapT]
  congr 1
  rw [Finset.sum_eq_single b.1 (fun f _ hf => by simp [Ne.symm hf]) (by simp)]
  simp

/-- `Σ_x T̄(b,x) Γ(x,y) = J(y,b)`. -/
theorem sum_T_gamma (R : StepRel Γ J T K') (b : Link (Torus Lc)) (y : Link (Torus Lf)) :
    ∑ x, T b x * Γ x y = J y b := by
  rw [R.hJ]
  exact Finset.sum_congr rfl fun x _ => by rw [R.symm x y]; ring

/-- Gaussian integration by parts for `λ_b`. -/
theorem EJ_lam (R : StepRel Γ J T K') (b : Cs Lc N) (p : MvPolynomial (Sl Lc Lf N) ℝ) :
    EJ Γ J (lamT T b * p) = kapT K' b * EJ Γ J p -
      ∑ y, C (J y b.1) * EJ Γ J (pderiv (Sum.inl y, b.2) p) := by
  have hg : ∀ a c : Sl Lc Lf N, ghat Γ a c = ghat Γ c a := ghat_symm Γ R.symm
  have hX : ∀ x, EJ Γ J (X (Sum.inl x, b.2) * p) = phiJ J (Sum.inl x, b.2) * EJ Γ J p +
      ∑ y, C (Γ x y) * EJ Γ J (pderiv (Sum.inl y, b.2) p) := by
    intro x
    rw [EJ_apply, heatT_X_mul _ hg, map_add, map_mul, aeval_X, map_sum]
    congr 1
    simp only [map_mul, algHom_C, EJ_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    simp only [ghat, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single b.2 (fun β _ hβ => by simp [Ne.symm hβ]) (by simp)]
    simp [algebraMap_eq]
  have hB : EJ Γ J (X (Sum.inr b.1, b.2) * p) = X b * EJ Γ J p := by
    rw [EJ_apply, heatT_X_mul _ hg, map_add, map_mul, aeval_X]
    simp [ghat, EJ_apply, phiJ]
  have hT : ∀ x, C (T b.1 x) * X (Sum.inl x, b.2) * p = T b.1 x • (X (Sum.inl x, b.2) * p) := fun x => by
    rw [smul_eq_C_mul, mul_assoc]
  rw [lamT, sub_mul, map_sub, hB, Finset.sum_mul, map_sum]
  have h1 : ∀ x, EJ Γ J (C (T b.1 x) * X (Sum.inl x, b.2) * p) =
      C (T b.1 x) * phiJ J (Sum.inl x, b.2) * EJ Γ J p +
        ∑ y, C (T b.1 x) * (C (Γ x y) * EJ Γ J (pderiv (Sum.inl y, b.2) p)) := fun x => by
    rw [hT, map_smul, hX, smul_eq_C_mul, mul_add, mul_assoc, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_add_distrib, ← Finset.sum_mul, sum_T_phiJ R]
  have h2 : ∑ x, ∑ y, C (T b.1 x) * (C (Γ x y) * EJ Γ J (pderiv (Sum.inl y, b.2) p)) =
      ∑ y, C (J y b.1) * EJ Γ J (pderiv (Sum.inl y, b.2) p) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← sum_T_gamma R b.1 y, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by rw [C_mul]; ring
  rw [h2]
  ring

/-- The formal averages of the Gaussian step. -/
def fdT (R : StepRel Γ J T K') (y : ℕ → MvPolynomial (Sl Lc Lf N) ℝ) :
    FormalData (MvPolynomial (Sl Lc Lf N) ℝ) (MvPolynomial (Cs Lc N) ℝ) (Cs Lc N) where
  E := EJ Γ J
  E_one := by rw [EJ_apply, ← C_1, heatT_C]; simp
  dA b := pderiv (Sum.inr b.1, b.2)
  dR b := pderiv b
  lam b := lamT T b
  kap b := kapT K' b
  rule b p := by
    rw [EJ_lam R, EJ_apply, pderiv_aeval_phiJ, pderiv_heatT]
    simp only [pderiv_heatT, ← EJ_apply]
    ring
  y := y

/-! ## Values -/

/-- The coordinates of a coarse field. -/
def coordC (B : Field (Torus Lc) (Lie N)) : Cs Lc N → ℝ := fun a => inner ℝ (lieBasis N a.2) (B a.1)

theorem eval_phiJ (B : Field (Torus Lc) (Lie N)) (a : Sl Lc Lf N) :
    eval (coordC B) (phiJ J a) = cW (applyJT J B) B a := by
  obtain ⟨x | f, α⟩ := a
  · simp only [phiJ, map_sum, map_mul, eval_C, eval_X, cW_apply_inl, applyJT, inner_sum, inner_smul_right,
      coordC]
  · simp only [phiJ, eval_X, cW_apply_inr, coordC]

/-- `EJ` evaluates to the Gaussian expectation. -/
theorem eval_EJ (hΓ : CovPSDT N Γ) (hs : ∀ e e', Γ e e' = Γ e' e) (B : Field (Torus Lc) (Lie N))
    (p : MvPolynomial (Sl Lc Lf N) ℝ) : eval (coordC B) (EJ Γ J p) = gE Γ (applyJT J B) B p := by
  rw [gE_eq_heat Γ hΓ hs, EJ_apply, ← funext (eval_phiJ (N := N) (J := J) B)]
  generalize heatT (ghat Γ) p = q
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p a hp => simp only [map_mul, aeval_X, eval_X, hp]

/-- The numerators of the formal averages. -/
theorem eval_num (hΓ : CovPSDT N Γ) (R : StepRel Γ J T K') (y : ℕ → MvPolynomial (Sl Lc Lf N) ℝ)
    (p : MvPolynomial (Sl Lc Lf N) ℝ) (B : Field (Torus Lc) (Lie N)) :
    PowerSeries.map (eval (coordC B)) ((fdT R y).num (PowerSeries.C p)) =
      nS Γ J (fun i => fP (y i)) B (fP p) := by
  ext k
  rw [PowerSeries.coeff_map, FormalData.num, FormalData.coeff_Es, PowerSeries.coeff_C_mul, nS,
    PowerSeries.coeff_mk, formalNum_poly, FormalData.ex, PowerSeries.coeff_mk]
  exact eval_EJ (J := J) hΓ R.symm B (p * ek y k)

/-- **The formal averages are `formalAvgT`.** -/
theorem eval_avg (hΓ : CovPSDT N Γ) (R : StepRel Γ J T K') (y : ℕ → MvPolynomial (Sl Lc Lf N) ℝ)
    (p : MvPolynomial (Sl Lc Lf N) ℝ) (B : Field (Torus Lc) (Lie N)) (j : ℕ) :
    eval (coordC B) (PowerSeries.coeff j ((fdT R y).avg (PowerSeries.C p))) =
      formalAvgT Γ J (fun i => fP (y i)) (fP p) j B := by
  have h1 := congrArg (PowerSeries.map (eval (coordC B))) ((fdT R y).avg_mul (PowerSeries.C p))
  have h0 : PowerSeries.map (eval (coordC B)) ((fdT R y).num 1) =
      nS Γ J (fun i => fP (y i)) B (fun _ _ => 1) := by
    rw [fP_one, ← eval_num hΓ R, map_one]
  rw [map_mul, eval_num hΓ R, h0, ← aS_mul Γ J _ B (fP p)] at h1
  have hu : IsUnit (nS Γ J (fun i => fP (y i)) B (fun _ _ => 1)) := by
    rw [← h0]; exact (fdT R y).isUnit_num_one.map _
  have h2 := congrArg (PowerSeries.coeff j) (hu.mul_right_cancel h1)
  rwa [PowerSeries.coeff_map, aS, PowerSeries.coeff_mk] at h2

/-- **`-log E(e)` is the cumulant sum of (e.cumulants).** -/
theorem eval_Pser (hΓ : CovPSDT N Γ) (R : StepRel Γ J T K') (y : ℕ → MvPolynomial (Sl Lc Lf N) ℝ)
    (B : Field (Torus Lc) (Lie N)) (j : ℕ) :
    eval (coordC B) (PowerSeries.coeff j (fdT R y).Pser) =
      ∑ v ∈ Finset.Icc 1 j, ((-1 : ℝ) ^ (v - 1) / v.factorial) *
        sumCompositions v j fun js => jointCum (gaussExpT (N := N) Γ)
          (fun i Z => fP (y (js i)) (applyJT J B + Z) B) := by
  have h := cum_identity (gaussExpT (N := N) Γ) (fun i Z => fP (y i) (applyJT J B + Z) B) j
  rw [h, FormalData.Pser, logN, PowerSeries.coeff_mk, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [smul_eq_C_mul, map_mul, eval_C, Lib.Series.sumCompositions_eq_sumCompR]
  congr 1
  unfold sumCompR
  rw [map_sum]
  refine Finset.sum_congr rfl fun ks _ => ?_
  split_ifs
  · rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h0 := congrArg (PowerSeries.coeff (ks i : ℕ)) (eval_num hΓ R y 1 B)
    rw [map_one, PowerSeries.coeff_map, nS, PowerSeries.coeff_mk] at h0
    rw [h0, formalNum, muC]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [fP, map_one, one_mul]
  · simp

end YMFlow.M2.Proofs.OnEvent
