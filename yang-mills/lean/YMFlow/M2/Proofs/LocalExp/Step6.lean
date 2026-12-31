module

public import YMFlow.Lib.Taylor.PJ2
public import YMFlow.Lib.Gaussian.PK1
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Poly.PJ4
public import YMFlow.M2.Statements.Main
public import YMFlow.M2.Proofs.LocalExp.Large
public import YMFlow.M2.Proofs.LocalExp.Remark

/-!
# p.local, Step 6 (12:364-377): the coefficients `f_{m,0}`, `f_{m,1}`, `f_{m,2}`

* `P_{i,0} = F(1)` for all `i` (`Ploc_const`), so `f_{m,0} = F(1)`.
* If the derivatives of `F` at `1` of the orders `1, …, l-1` vanish, then `P_{i,j} = 0` for `0 < j < l`, and
  `P_{i,l}` is the image of `P_{0,l}` under the `i` linear steps (`Ploc_lead`), so that
  `P_{i,l}(0) = 𝒥_{m,i}P_{0,l}(0)` for `i ≥ 1` (`chain_const`), the expectation of `D^lF(1)[A^l]/l!` for the
  Gaussian field with covariance `covMulti m i`; the limit `i → ∞` is `gaussLeading` (`Llim_lead`).
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal

namespace YMFlow.M2.Proofs.LocalExp

open YMFlow M2 YMFlow.Lib.Poly

variable {N : ℕ} {ε : ℝ}

/-- The constant term after `k ≥ 1` linear steps is the Gaussian expectation (12:366-369). -/
theorem chain_const (K : Construction N ε) (H : HaarChart N) {n : ℕ} (Fd : PertFlow K n) (hT : TPF N)
    (hA : M2.FormalZ.PartAlg K) (hW : M2.FormalZ.PartWick K) (hMS : ManySteps.Stmt N ε K) {G : ZPoly N}
    {D : ℕ} (hG : Good G D) (hv : ∀ l, (CKern.toForm (G l)).VanishesOnGrad) (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    constTerm (chainT K H Fd m k G) = Jexp K.params m k (YMFlow.Lib.Taylor.toPoly G hG.1 hG.2.1) 0 := by
  obtain ⟨hD, hS, ν, hν, hn⟩ := id hG
  obtain ⟨c, -, ⟨ν', C, hν', hMSC⟩, -⟩ := hMS ν hν D
  set lam := (ZPoly.wnorm ν G).toReal + 1 with hlam
  have hl0 : 0 < lam := by positivity
  have hG' : Good (lam⁻¹ • G) D := hG.smul _
  set P₀ := YMFlow.Lib.Taylor.toPoly (lam⁻¹ • G) hG'.1 hG'.2.1 with hP₀
  have hco : ∀ l, P₀.coef l = lam⁻¹ • CKern.toForm (G l) := fun l => toForm_smul _ _
  have hP₀n : P₀.wnorm ν ≤ 1 := by
    refine (YMFlow.Lib.Taylor.wnorm_toPoly _ hG'.1 hG'.2.1 ν).trans ((wnorm_smul_le ν _ _).trans ?_)
    rw [← ENNReal.ofReal_toReal hn, YMFlow.Lib.Misc.enorm_eq, abs_of_pos (inv_pos.2 hl0),
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one, inv_mul_le_iff₀ hl0]
    linarith
  choose Q hQ using fun k => hMSC m k P₀ hP₀n fun l => by rw [hco]; exact vanish_smul (hv l) _
  have hQn : ∀ k, (Q k).wnorm ν' ≠ ⊤ := fun k => by
    rw [← wnorm_toZ]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (wnorm_toZ_le (Q k) ν' (hQ k).2.2.1
      ((hQ k).2.2.2.1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ 0))) (le_max_right _ 0))
  have hG0 : lam • P₀.toZ = G := by rw [hP₀, toZ_toPoly, smul_smul, mul_inv_cancel₀ hl0.ne', one_smul]
  have main : ∀ k, chainT K H Fd m (k + 1) G = lam • (Q (k + 1)).toZ := by
    intro k
    induction k with
    | zero =>
      have n0 : P₀.wnorm (min ν ν') ≠ ⊤ := by
        rw [← wnorm_toZ]
        refine ne_top_of_le_ne_top ENNReal.one_ne_top ((wnorm_mono (min_le_left ν ν') _).trans ?_)
        rwa [wnorm_toZ]
      have n1 : (Q 1).wnorm (min ν ν') ≠ ⊤ := by
        rw [← wnorm_toZ]
        refine ne_top_of_le_ne_top (hQn 1) ((wnorm_mono (min_le_right ν ν') _).trans ?_)
        rw [wnorm_toZ]
      have e := Tm_smul_rep K H Fd hT hA hW (lt_min hν hν') n0 n1
        (fun l => by rw [hco]; exact vanish_smul (hv l) _) lam m
        fun A hA => (hQ 1).2.1 A (growsPoly_of_fin hA)
      rw [hG0] at e
      exact e
    | succ k ih =>
      rw [chainT_succ, ih]
      exact Tm_smul_rep K H Fd hT hA hW hν' (hQn (k + 1)) (hQn (k + 2)) (hQ (k + 1)).1 lam _ fun A hA =>
        ((hQ (k + 1)).2.2.2.2 1 A (growsPoly_of_fin hA)).trans ((hQ (k + 2)).2.1 A (growsPoly_of_fin hA))
  have h0 : GrowsPoly (0 : Field ℤ (Lie N)) := growsPoly_of_fin (by simp)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [main k, constTerm_smul, constTerm_toZ, ← Poly.eval_zero, ← (hQ (k + 1)).2.1 0 h0]
  refine (Jexp_smul _ _ _ lam (fun l => ?_) 0).symm
  rw [hco, smul_smul, mul_inv_cancel₀ hl0.ne', one_smul]
  rfl

/-- `𝒥_{m,k}P_{0,l}(0) = E[D^lF(1)[A^l]]/l!`. -/
theorem Jexp_P0 (K : Construction N ε) {F : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)}
    (hDep : DependsOn F (X : Set (Link ℤ))) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X) (l m k : ℕ)
    (hD : (P0 F l).DegLE l) (hS : (P0 F l).IsSymm) :
    Jexp K.params m k (YMFlow.Lib.Taylor.toPoly (P0 F l) hD hS) 0 =
      formGaussExp (derivForm F X l) 0 (covMulti K.params m k) / (l.factorial : ℝ) := by
  have hact : (Jmulti K.params m k).act (0 : Field ℤ (Lie N)) = 0 := by
    funext e; simp [Kern.act]
  unfold Jexp gaussPolyExp formGaussExp
  rw [hact, Finset.sum_eq_single l]
  · rw [div_eq_inv_mul, ← tsum_mul_left]
    refine tsum_congr fun es => ?_
    have e : (YMFlow.Lib.Taylor.toPoly (P0 F l) hD hS).coef l es =
        (l.factorial : ℝ)⁻¹ • derivForm F X l es := by
      change CKern.toForm (P0 F l l) es = _
      rw [toForm_P0 hDep hCk, if_pos rfl]; rfl
    rw [e]
    unfold gaussTerm
    rw [← integral_const_mul]
    rfl
  · intro l' _ hl'
    have e : ∀ es, (YMFlow.Lib.Taylor.toPoly (P0 F l) hD hS).coef l' es = 0 := fun es => by
      change CKern.toForm (P0 F l l') es = _
      rw [toForm_P0 hDep hCk, if_neg hl']; rfl
    simp only [e, YMFlow.Lib.Taylor.gaussTerm_zero_form, tsum_zero]
  · intro h; exact absurd (mem_range.2 (Nat.lt_succ_self l)) h

section Lead

variable (K : Construction N ε) (H : HaarChart N) {n : ℕ} (Fd : PertFlow K n) (hT : TPF N)
  (hA : M2.FormalZ.PartAlg K) (hL : M2.FormalZ.PartLin K) (hW : M2.FormalZ.PartWick K)
  {F : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)} (hDep : DependsOn F (X : Set (Link ℤ)))
  (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X)

include hT hA hW hDep hCk

/-- `P_{i,0} = P_{0,0}`. -/
theorem Ploc_const (m i : ℕ) : Ploc K H n Fd.W Fd.a m F i 0 = P0 F 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Ploc_succ K H n Fd.W Fd.a m F i 0, ih, range_zero, sum_empty, add_zero]
    exact Tm_const K H Fd hT hA hW (P0_good F X hDep hCk 0) _

include hL

/-- If `D^iF(1) = 0` for `1 ≤ i < l`: `P_{i,j} = 0` for `0 < j < l`. -/
theorem Ploc_low {l : ℕ} (hd : ∀ i, 1 ≤ i → i < l → derivForm F X i = 0) (m i : ℕ) :
    ∀ j, 0 < j → j < l → Ploc K H n Fd.W Fd.a m F i j = 0 := by
  induction i with
  | zero =>
    intro j hj hjl
    have hg := P0_good F X hDep hCk j
    refine eq_of_eval_fin hg.1 hg.2.1 (Good.zero j).1 (Good.zero j).2.1 fun A hA => ?_
    rw [Ploc_zero_eq, P0_eval hDep hCk j hA, YMFlow.Lib.Taylor.iteratedFDeriv_chart_eq, hd j hj hjl,
      eval_zero_poly]
    simp
  | succ i ih =>
    intro j hj hjl
    rw [Ploc_succ_sum]
    refine Finset.sum_eq_zero fun j' hj' => ?_
    rw [mem_range] at hj'
    rcases Nat.eq_zero_or_pos j' with rfl | h0
    · rw [Ploc_const K H Fd hT hA hW hDep hCk]
      exact stepCoeff_const K H Fd hT hA hL (P0_good F X hDep hCk 0) m i _ (by omega)
    · rw [ih j' h0 (by omega)]
      exact stepCoeff_zero' K H Fd hT hL m i _

/-- If `D^iF(1) = 0` for `1 ≤ i < l`: `P_{i,l}` is the image of `P_{0,l}` under the linear steps. -/
theorem Ploc_lead {l : ℕ} (hl : 0 < l) (hd : ∀ i, 1 ≤ i → i < l → derivForm F X i = 0) (m i : ℕ) :
    Ploc K H n Fd.W Fd.a m F i l = chainT K H Fd m i (P0 F l) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Ploc_succ', ih, chainT_succ]
    refine add_eq_left.2 (Finset.sum_eq_zero fun j' hj' => ?_)
    rw [mem_range] at hj'
    rcases Nat.eq_zero_or_pos j' with rfl | h0
    · rw [Ploc_const K H Fd hT hA hW hDep hCk]
      exact stepCoeff_const K H Fd hT hA hL (P0_good F X hDep hCk 0) m i _ (by omega)
    · rw [Ploc_low K H Fd hT hA hL hW hDep hCk hd m i j' h0 hj']
      exact stepCoeff_zero' K H Fd hT hL m i _

end Lead

/-- `f_{m,0} = F(1)` (12:364). -/
theorem Llim_zero (K : Construction N ε) (H : HaarChart N) {n : ℕ} (Fd : PertFlow K n) (hT : TPF N)
    (hA : M2.FormalZ.PartAlg K) (hW : M2.FormalZ.PartWick K) {F : Field ℤ (SU N) → ℝ}
    {X : Finset (Link ℤ)} (hDep : DependsOn F (X : Set (Link ℤ)))
    (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X) (m : ℕ) : Llim K H Fd F m 0 = F 1 := by
  have h1 : constTerm (P0 F 0) = F 1 := by
    rw [← eval_of_deg0 (P0_good F X hDep hCk 0).1 0, P0_eval hDep hCk 0 (by simp)]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedFDeriv_zero_apply, chart]
    refine hDep _ _ fun e _ => ?_
    simp [expMul, extendZero, YMFlow.Lib.SUChart.expSU_zero']
  unfold Llim
  simp only [Ploc_const K H Fd hT hA hW hDep hCk, h1]
  exact tendsto_const_nhds.limUnder_eq

/-- The rate of l.scaling (iii) for one-forms, in the form of M1 `ScalingConst`. -/
theorem scalingConst (K : Construction N ε) (hSc : M2.ScalingAll.PartIII N K.params) :
    ∃ c' : ℝ, 0 < c' ∧ ScalingConst N K.params 1 1 c' := by
  obtain ⟨c', ν', C, hc', hν', -, h⟩ := hSc 1 le_rfl 1 one_pos
  exact ⟨c', hc', ν', C, hν', fun m j F => h j _ (Or.inl ⟨m, rfl⟩) F⟩

/-- **(e.localleading)** (12:366-377): for `l ∈ {2, 4}`, if `D^iF(1) = 0` for `1 ≤ i < l`, the limit of
`P_{i,l}(0)` is `E[D^lF(1)[A^l]]/l!` for the Gaussian field with covariance `C_{K_m}`. -/
theorem Llim_lead (K : Construction N ε) (H : HaarChart N) {n : ℕ} (Fd : PertFlow K n) (hT : TPF N)
    (hA : M2.FormalZ.PartAlg K) (hL : M2.FormalZ.PartLin K) (hW : M2.FormalZ.PartWick K)
    (hMS : ManySteps.Stmt N ε K) (hCov : Covariance.Stmt N ε K) (hKm : M2.KmAll.Stmt N ε K)
    (hSc : M2.ScalingAll.PartIII N K.params) {F : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)}
    (hDep : DependsOn F (X : Set (Link ℤ))) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X) (hinv : GaugeInv F)
    {l : ℕ} (hl : l = 2 ∨ l = 4) (hd : ∀ i, 1 ≤ i → i < l → derivForm F X i = 0) (m : ℕ) :
    Llim K H Fd F m l = gaussLeading K.params m l F X := by
  obtain ⟨X₀, hX₀⟩ := YMFlow.Lib.SUChart.lie_unit K.two_le_N
  obtain ⟨a0⟩ := YMFlow.Lib.Misc.exists_idx K.two_le_N
  obtain ⟨c', hc', hS⟩ := scalingConst K hSc
  obtain ⟨-, -, c, ν, Cq, hc, -, -, hCq, hB, -⟩ := hKm
  have hgrad : (derivForm F X l).VanishesOnGrad :=
    (remark (YMFlow.Lib.Misc.commutant N) F X hDep hCk hinv).2 l hd
  obtain ⟨C, hC, hlim⟩ := YMFlow.Lib.Taylor.step4_form YMFlow.Lib.Misc.momentStmt hCov hCq
    (fun m => YMFlow.Lib.Gaussian.goodSym_transInv hc hCq (hB m 0).1)
    YMFlow.Lib.Misc.integrableOn_hsq_inv hc' hS hX₀ a0 X hl (derivForm F X l) hgrad
    (fun es ⟨i, hi⟩ => by unfold derivForm; rw [dif_neg fun h => hi (h i)])
  have hg := P0_good F X hDep hCk l
  have hv : ∀ j, (CKern.toForm (P0 F l j)).VanishesOnGrad := fun j => by
    rw [toForm_P0 hDep hCk]
    split_ifs with h
    · subst h; exact vanish_smul hgrad _
    · have := vanish_smul (l := j) (F := CKern.toForm ((0 : ZPoly N) j))
        (vanish_deg0 (Good.zero 0).1 j) 0
      rwa [zero_smul] at this
  have hcst : ∀ i, 1 ≤ i → constTerm (Ploc K H n Fd.W Fd.a m F i l) =
      formGaussExp (derivForm F X l) 0 (covMulti K.params m i) / (l.factorial : ℝ) := fun i hi => by
    rw [Ploc_lead K H Fd hT hA hL hW hDep hCk (by omega) hd m i,
      chain_const K H Fd hT hA hW hMS hg hv m hi, Jexp_P0 K hDep hCk]
  unfold Llim
  refine Tendsto.limUnder_eq (Tendsto.congr' ((eventually_ge_atTop 1).mono fun i hi => (hcst i hi).symm)
    (Tendsto.div_const ?_ _))
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_)
    (g := fun i : ℕ => C * Real.exp (-(c' * i))) ?_)
  · rw [Real.norm_eq_abs, abs_sub_comm]; exact hlim m i
  · have h1 : Tendsto (fun i : ℕ => -(c' * (i : ℝ))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc')
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C

end YMFlow.M2.Proofs.LocalExp
