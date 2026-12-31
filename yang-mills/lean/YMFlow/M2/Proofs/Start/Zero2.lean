module

public import YMFlow.M2.Proofs.Start.KTilde
public import YMFlow.Lib.Resolvent.Resolvent06
public import YMFlow.Lib.Resolvent.Resolvent10
public import YMFlow.Lib.SUChart.XM1

/-!
# l.start, Step 3: the second derivatives of `𝓡_m` at `A = 0`

The terms of `𝓡_m` are the block `β_m W̃_m(exp(sA))` (`s = β_m^{-1/2}`), the `E`-block and the blocks
`-β_m^{1-h} W_{m,h}(exp(sA))`. At `A = 0` the first block gives `β_m s² K̃_m ⊗ ⟨,⟩ = K̃_m ⊗ ⟨,⟩`
(Lib `tsum_wterm`), the block `h = 0` gives `-K_m ⊗ ⟨,⟩` (p.perturbative (ii)), the blocks `h ≥ 1` give
`-β_m^{-h} K_{m,h} ⊗ ⟨,⟩` with `‖K_{m,h}‖_{c/2} ≤ C` (Lib `kernel_wnorm_le`); the `E`-block is given.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Start

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- `W''(e,e')[X,X'] = K_W(e,e') ⟨X,X'⟩` for every family of local terms. -/
theorem hessian_eq_kernel {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (e e' : Link ℤ) (X X' : Lie N) :
    W.hessian e e' X X' = W.kernel e e' * inner ℝ X X' := by
  rw [← YMFlow.Lib.OneStep.coverForm_eq_hessian']
  exact YMFlow.Lib.Resolvent.coverForm_scalar W (YMFlow.Lib.OneStep.coverForm_eq_hessian' W)
    (YMFlow.Lib.OneStep.coverForm_summable W) e e' X X'

/-- A weighted row of a kernel with a finite exponential norm. -/
theorem rowD_le {ν M D : ℝ} (hν : 0 < ν) (hD : 0 ≤ D) {Kr : Kern} (hw : Kr.wnorm ν ≤ ENNReal.ofReal M)
    (e : Link ℤ) :
    ∑' e' : Link ℤ, ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ D) * ENNReal.ofReal |Kr e e'| ≤
      ENNReal.ofReal (YMFlow.Lib.Series.polyA ν D * M) := by
  have hA := YMFlow.Lib.Series.polyA_pos ν D
  have h1 : ∀ e' : Link ℤ, ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ D) * ENNReal.ofReal |Kr e e'| ≤
      ENNReal.ofReal (YMFlow.Lib.Series.polyA ν D) *
        (ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖Kr e e'‖₊ : ℝ≥0∞)) := by
    intro e'
    have hd : (0 : ℝ) ≤ ldist e e' := Nat.cast_nonneg _
    have hp := YMFlow.Lib.Series.polyexp (D := D) hν hd
    have h4 : (1 + (ldist e e' : ℝ)) ^ D ≤ YMFlow.Lib.Series.polyA ν D * Real.exp (ν * ldist e e') := by
      have ha : (1 + (ldist e e' : ℝ)) ^ D ≤ (1 + 2 * (ldist e e' : ℝ)) ^ D :=
        Real.rpow_le_rpow (by positivity) (by linarith) hD
      have hb : (1 + 2 * (ldist e e' : ℝ)) ^ D ≤
          YMFlow.Lib.Series.polyA ν D * Real.exp (-((ν / 2) * ldist e e')) * Real.exp (ν * ldist e e') := by
        have := mul_le_mul_of_nonneg_right hp (Real.exp_pos (ν * ldist e e')).le
        rwa [mul_assoc, ← Real.exp_add, show -(ν * (ldist e e' : ℝ)) + ν * ldist e e' = 0 by ring,
          Real.exp_zero, mul_one] at this
      refine ha.trans (hb.trans ?_)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hA.le
      calc Real.exp (-((ν / 2) * ldist e e')) * Real.exp (ν * ldist e e') ≤ 1 * Real.exp (ν * ldist e e') :=
            mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.2 (by nlinarith)) (Real.exp_pos _).le
        _ = _ := one_mul _
    have hk : (‖Kr e e'‖₊ : ℝ≥0∞) = ENNReal.ofReal |Kr e e'| := by
      rw [← YMFlow.Lib.OneStep.ofReal_norm_eq_coe, Real.norm_eq_abs]
    rw [hk, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hA.le,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
  calc _ ≤ ∑' e' : Link ℤ, ENNReal.ofReal (YMFlow.Lib.Series.polyA ν D) *
        (ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖Kr e e'‖₊ : ℝ≥0∞)) := ENNReal.tsum_le_tsum h1
    _ = ENNReal.ofReal (YMFlow.Lib.Series.polyA ν D) *
        ∑' e' : Link ℤ, ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖Kr e e'‖₊ : ℝ≥0∞) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (YMFlow.Lib.Series.polyA ν D) * ENNReal.ofReal M := by
        refine mul_le_mul' le_rfl (le_trans ?_ hw)
        unfold Kern.wnorm
        exact (le_max_left _ _).trans (le_iSup (fun e : Link ℤ => max
          (∑' e' : Link ℤ, ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖Kr e e'‖₊ : ℝ≥0∞))
          (∑' e' : Link ℤ, ENNReal.ofReal (Real.exp (ν * ldist e' e)) * (‖Kr e' e‖₊ : ℝ≥0∞))) e)
    _ = _ := (ENNReal.ofReal_mul hA.le).symm

/-- The block of `β_m W̃_m`. -/
theorem remTerm_inl (hNo : Normal.Stmt N ε K) (F : Flow K) (m : ℕ) (hm : F.Def m) {q : ℕ} {c : ℝ}
    {Cj : ℕ → ℝ} (W : Fin (q + 1) → LocalAction N c Cj) (t : Pt ℤ × Finset (Link ℤ)) :
    F.remTerm m hm q W (Sum.inl t) = fun A => F.βs m * (nD hNo F m hm).W.a t.2
      (translate t.1 (expField (F.βs m ^ (-(1 : ℝ) / 2) • A))) := by
  funext A; rw [nD_a]; rfl

/-- The blocks of `-β_m^{1-h} W_{m,h}`. -/
theorem remTerm_inrr (F : Flow K) (m : ℕ) (hm : F.Def m) {q : ℕ} {c : ℝ}
    {Cj : ℕ → ℝ} (W : Fin (q + 1) → LocalAction N c Cj) (p : Fin (q + 1) × (Pt ℤ × Finset (Link ℤ))) :
    F.remTerm m hm q W (Sum.inr (Sum.inr p)) = fun A => -F.βs m ^ ((1 : ℝ) - p.1) * (W p.1).a p.2.2
      (translate p.2.1 (expField (F.βs m ^ (-(1 : ℝ) / 2) • A))) := by
  funext A; show -(_ * _) = _; ring

theorem rpow_half_sq {β : ℝ} (hβ : 0 < β) : (β ^ (-(1 : ℝ) / 2)) ^ 2 = β ^ (-(1 : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hβ.le]; norm_num

theorem rpow_one_sub_sq {β : ℝ} (hβ : 0 < β) (h : ℝ) :
    β ^ ((1 : ℝ) - h) * (β ^ (-(1 : ℝ) / 2)) ^ 2 = β ^ (-h) := by
  rw [rpow_half_sq hβ, ← Real.rpow_add hβ]; ring_nf

/-- **The second derivative at `0`, pointwise**: for actions `W` with `W_0'' = K_m ⊗ ⟨,⟩`,
`Σ_i D²𝓡_i(0)(e,e')[X,X'] = (K̃_m - K_m)(e,e')⟨X,X'⟩ + (E-block) - Σ_{h ≥ 1} β_m^{-h} K_{W_h}(e,e')⟨X,X'⟩`. -/
theorem zb_point (hNo : Normal.Stmt N ε K) (F : Flow K) (m : ℕ) (hm : F.Def m) {q : ℕ} {c : ℝ}
    {Cj : ℕ → ℝ} (W : Fin (q + 1) → LocalAction N c Cj)
    (h0 : ∀ e e' X Y, (W 0).hessian e e' X Y = Kseq K.params m e e' * inner ℝ X Y)
    (e e' : Link ℤ) (X X' : Lie N)
    (hE : Summable fun i => dirDeriv (F.remTerm m hm q W (Sum.inr (Sum.inl i))) 0 ![e, e'] ![X, X']) :
    ∑' i, dirDeriv (F.remTerm m hm q W i) 0 ![e, e'] ![X, X'] =
      (F.Kt m hm e e' - Kseq K.params m e e') * inner ℝ X X' +
        ∑' i, dirDeriv (F.remTerm m hm q W (Sum.inr (Sum.inl i))) 0 ![e, e'] ![X, X'] -
        ∑ j : Fin q, F.βs m ^ (-((j : ℝ) + 1)) * (W j.succ).kernel e e' * inner ℝ X X' := by
  have hβ : 0 < F.βs m := by have := (F.adm m hm).three_le; linarith
  have hL : Summable fun t => dirDeriv (F.remTerm m hm q W (Sum.inl t)) 0 ![e, e'] ![X, X'] := by
    simp only [remTerm_inl hNo]
    exact summable_dirDeriv_loc_zero _ _ _ e e' X X'
  have hH1 : ∀ h : Fin (q + 1), Summable fun t : Pt ℤ × Finset (Link ℤ) =>
      dirDeriv (F.remTerm m hm q W (Sum.inr (Sum.inr (h, t)))) 0 ![e, e'] ![X, X'] := fun h => by
    simp only [remTerm_inrr]
    exact summable_dirDeriv_loc_zero (W h).toLocalTerms _ _ e e' X X'
  have hH : Summable fun p : Fin (q + 1) × (Pt ℤ × Finset (Link ℤ)) =>
      dirDeriv (F.remTerm m hm q W (Sum.inr (Sum.inr p))) 0 ![e, e'] ![X, X'] := by
    set g : Fin (q + 1) × (Pt ℤ × Finset (Link ℤ)) → ℝ := fun p =>
      dirDeriv (F.remTerm m hm q W (Sum.inr (Sum.inr p))) 0 ![e, e'] ![X, X'] with hg
    have h1 : ∀ h, Summable fun t => |g (h, t)| := fun h => (hH1 h).abs
    have h2 : Summable fun h : Fin (q + 1) => ∑' t, |g (h, t)| := Summable.of_finite
    exact Summable.of_abs ((summable_prod_of_nonneg (f := fun p => |g p|) fun p => abs_nonneg (g p)).2 ⟨h1, h2⟩)
  have hR : Summable fun j => dirDeriv (F.remTerm m hm q W (Sum.inr j)) 0 ![e, e'] ![X, X'] := by
    have := Summable.sum (f := fun j => dirDeriv (F.remTerm m hm q W (Sum.inr j)) 0 ![e, e'] ![X, X']) hE hH
    exact this
  rw [Summable.tsum_sum (f := fun i => dirDeriv (F.remTerm m hm q W i) 0 ![e, e'] ![X, X']) hL hR,
    Summable.tsum_sum (f := fun j => dirDeriv (F.remTerm m hm q W (Sum.inr j)) 0 ![e, e'] ![X, X']) hE hH,
    Summable.tsum_prod' (f := fun p => dirDeriv (F.remTerm m hm q W (Sum.inr (Sum.inr p))) 0 ![e, e'] ![X, X'])
      hH hH1, tsum_fintype (f := fun b : Fin (q + 1) => ∑' t : Pt ℤ × Finset (Link ℤ),
        dirDeriv (F.remTerm m hm q W (Sum.inr (Sum.inr (b, t)))) 0 ![e, e'] ![X, X']), Fin.sum_univ_succ]
  simp only [remTerm_inl hNo, remTerm_inrr, tsum_dirDeriv_loc_zero]
  have e1 : F.βs m * (F.βs m ^ (-(1 : ℝ) / 2)) ^ 2 = 1 := by
    rw [rpow_half_sq hβ, Real.rpow_neg_one, mul_inv_cancel₀ hβ.ne']
  have e2 : ∀ x : Fin q, -F.βs m ^ ((1 : ℝ) - ((x.succ : ℕ) : ℝ)) * (F.βs m ^ (-(1 : ℝ) / 2)) ^ 2 =
      -F.βs m ^ (-((x : ℝ) + 1)) := fun x => by
    rw [neg_mul, rpow_one_sub_sq hβ, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  rw [h0]
  simp only [e2, hessian_eq_kernel, Fin.val_zero, Nat.cast_zero, sub_zero, Real.rpow_one, neg_mul, e1,
    Finset.sum_neg_distrib, ← nD_kernel]
  ring_nf

/-- The pointwise bound behind `zb_bound`. -/
theorem zb_real {q : ℕ} (a E ip β : ℝ) (k : Fin q → ℝ) (hip : |ip| ≤ 1) (hβ : 1 ≤ β) :
    ‖a * ip + E - ∑ j : Fin q, β ^ (-((j : ℝ) + 1)) * k j * ip‖ₑ ≤
      ENNReal.ofReal |a| + ‖E‖ₑ + ∑ j : Fin q, ENNReal.ofReal (β ^ (-(1 : ℝ))) * ENNReal.ofReal |k j| := by
  have hβ0 : 0 < β := by linarith
  refine (enorm_sub_le).trans (add_le_add ((enorm_add_le _ _).trans (add_le_add ?_ le_rfl))
    ((enorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)))
  · rw [Real.enorm_eq_ofReal_abs, abs_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (abs_nonneg _) hip)
  · rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hβ0 _)]
    have hb : β ^ (-((j : ℝ) + 1)) ≤ β ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hβ (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg _; linarith)
    calc β ^ (-((j : ℝ) + 1)) * |k j| * |ip| ≤ β ^ (-((j : ℝ) + 1)) * |k j| * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; gcongr

/-- **ZB**: the weighted sums of the second derivatives at `0` of the terms of `𝓡_m`, given the bound of
`K̃_m - K_m` (`hkd`) and of the `E`-block (`hE`). -/
theorem zb_bound (hNo : Normal.Stmt N ε K) (F : Flow K) (m : ℕ) (hm : F.Def m) {q : ℕ} {c : ℝ}
    {Cj : ℕ → ℝ} (W : Fin (q + 1) → LocalAction N c Cj)
    (h0 : ∀ e e' X Y, (W 0).hessian e e' X Y = Kseq K.params m e e' * inner ℝ X Y) {D : ℝ} (hD : 0 ≤ D)
    {Ckd CE : ℝ}
    (hkd : ∀ e, ∑' e' : Link ℤ, ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ D) *
      ENNReal.ofReal |F.Kt m hm e e' - Kseq K.params m e e'| ≤ ENNReal.ofReal Ckd)
    (hEs : ∀ e e' X X', Summable fun i =>
      dirDeriv (F.remTerm m hm q W (Sum.inr (Sum.inl i))) 0 ![e, e'] ![X, X'])
    (hE : ∀ e₁, ∑' fs : Fin 1 → Link ℤ,
      ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ fs : Fin 2 → Link ℤ) : ℝ)) ^ D) *
        coordDerivMax (fun Xs => ∑' i, dirDeriv (F.remTerm m hm q W (Sum.inr (Sum.inl i))) 0
          (Fin.cons e₁ fs : Fin 2 → Link ℤ) Xs) ≤ ENNReal.ofReal CE)
    (e₁ : Link ℤ) :
    ∑' fs : Fin 1 → Link ℤ, ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ fs : Fin 2 → Link ℤ) : ℝ)) ^ D) *
        coordDerivMax (fun Xs => ∑' i, dirDeriv (F.remTerm m hm q W i) 0 (Fin.cons e₁ fs : Fin 2 → Link ℤ) Xs) ≤
      ENNReal.ofReal Ckd + ENNReal.ofReal CE + q * (ENNReal.ofReal (F.βs m ^ (-(1 : ℝ))) *
        ENNReal.ofReal (YMFlow.Lib.Series.polyA (c / 2) D *
          (Module.finrank ℝ (Lie N) * (16 * (1 + 32 / c) ^ 8) * Cj 2))) := by
  have hβ1 : 1 ≤ F.βs m := by have := (F.adm m hm).three_le; linarith
  have hc : 0 < c := (W 0).c_pos
  set w : (Fin 1 → Link ℤ) → ℝ≥0∞ := fun fs =>
    ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ fs : Fin 2 → Link ℤ) : ℝ)) ^ D) with hw
  set cE : (Fin 1 → Link ℤ) → ℝ≥0∞ := fun fs =>
    coordDerivMax (fun Xs => ∑' i, dirDeriv (F.remTerm m hm q W (Sum.inr (Sum.inl i))) 0
      (Fin.cons e₁ fs : Fin 2 → Link ℤ) Xs) with hcE
  have hpt : ∀ fs : Fin 1 → Link ℤ,
      coordDerivMax (fun Xs => ∑' i, dirDeriv (F.remTerm m hm q W i) 0 (Fin.cons e₁ fs : Fin 2 → Link ℤ) Xs) ≤
        ENNReal.ofReal |F.Kt m hm e₁ (fs 0) - Kseq K.params m e₁ (fs 0)| + cE fs +
          ∑ j : Fin q, ENNReal.ofReal (F.βs m ^ (-(1 : ℝ))) * ENNReal.ofReal |(W j.succ).kernel e₁ (fs 0)| := by
    intro fs
    refine coordDerivMax_le fun as => ?_
    have hX : (fun i => lieBasis N (as i)) = ![lieBasis N (as 0), lieBasis N (as 1)] := by
      funext i; fin_cases i <;> rfl
    have hEle : ‖∑' i, dirDeriv (F.remTerm m hm q W (Sum.inr (Sum.inl i))) 0 (Fin.cons e₁ fs : Fin 2 → Link ℤ)
        (fun i => lieBasis N (as i))‖ₑ ≤ coordDerivMax (fun Xs => ∑' i, dirDeriv
          (F.remTerm m hm q W (Sum.inr (Sum.inl i))) 0 (Fin.cons e₁ fs : Fin 2 → Link ℤ) Xs) :=
      YMFlow.Lib.Gaussian.le_coordDerivMax _ as
    rw [hX] at hEle ⊢
    rw [hcE]
    simp only [cons_two] at hEle ⊢
    rw [zb_point hNo F m hm W h0 e₁ (fs 0) _ _ (hEs _ _ _ _)]
    exact (zb_real _ _ _ _ _ (YMFlow.Lib.SUChart.abs_inner_lieBasis_le _ _) hβ1).trans (by gcongr)
  have hrow : ∀ g : Link ℤ → ℝ, ∑' fs : Fin 1 → Link ℤ, w fs * ENNReal.ofReal |g (fs 0)| =
      ∑' e' : Link ℤ, ENNReal.ofReal ((1 + (ldist e₁ e' : ℝ)) ^ D) * ENNReal.ofReal |g e'| := fun g => by
    simp only [hw, tupleDiam_cons_one]
    exact (tsum_fin_one (fun e' => ENNReal.ofReal ((1 + (ldist e₁ e' : ℝ)) ^ D) * ENNReal.ofReal |g e'|)).symm
  calc _ ≤ ∑' fs : Fin 1 → Link ℤ, (w fs * ENNReal.ofReal |F.Kt m hm e₁ (fs 0) - Kseq K.params m e₁ (fs 0)| +
          w fs * cE fs + ∑ j : Fin q, ENNReal.ofReal (F.βs m ^ (-(1 : ℝ))) *
            (w fs * ENNReal.ofReal |(W j.succ).kernel e₁ (fs 0)|)) := by
        refine ENNReal.tsum_le_tsum fun fs => (mul_le_mul' le_rfl (hpt fs)).trans (le_of_eq ?_)
        rw [mul_add, mul_add, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑' fs : Fin 1 → Link ℤ, w fs * ENNReal.ofReal |F.Kt m hm e₁ (fs 0) - Kseq K.params m e₁ (fs 0)| +
          ∑' fs : Fin 1 → Link ℤ, w fs * cE fs + ∑ j : Fin q, ENNReal.ofReal (F.βs m ^ (-(1 : ℝ))) *
            ∑' fs : Fin 1 → Link ℤ, w fs * ENNReal.ofReal |(W j.succ).kernel e₁ (fs 0)| := by
        rw [ENNReal.tsum_add, ENNReal.tsum_add, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        simp only [ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal Ckd + ENNReal.ofReal CE + ∑ j : Fin q, ENNReal.ofReal (F.βs m ^ (-(1 : ℝ))) *
          ENNReal.ofReal (YMFlow.Lib.Series.polyA (c / 2) D *
            (Module.finrank ℝ (Lie N) * (16 * (1 + 32 / c) ^ 8) * Cj 2)) := by
        gcongr with j
        · rw [hrow (fun e' => F.Kt m hm e₁ e' - Kseq K.params m e₁ e')]; exact hkd e₁
        · exact hE e₁
        · rw [hrow (fun e' => (W j.succ).kernel e₁ e')]
          exact rowD_le (half_pos hc) hD (YMFlow.Lib.Resolvent.kernel_wnorm_le (W j.succ).toLocalTerms) e₁
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end YMFlow.M2.Proofs.Start
