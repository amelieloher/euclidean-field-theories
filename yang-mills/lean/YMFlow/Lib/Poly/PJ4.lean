module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.ENNReal.BigOperators
public import Mathlib.Data.Set.Finite.List
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Topology.Algebra.Module.Multilinear.Topology
public import Mathlib.Topology.MetricSpace.Thickening
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.Poly.PJ2
public import YMFlow.Lib.Poly.PJ3
public import YMFlow.Lib.Series.Series05
public import YMFlow.Lib.Taylor.Taylor23
public import YMFlow.Defs.Deriv
public import YMFlow.Defs.Group
public import YMFlow.M1.Defs.Gauge
public import YMFlow.M2.Statements.Flow
public import YMFlow.M2.Statements.Main
public import YMFlow.Paper.Defs.S12

/-!
# YMFlow.Lib.Poly.PJ4

Shared by several M1/M2 lemmas, moved unchanged except for the namespace, `private` and the names of
library lemmas, from:
- `YMFlow.M2.Proofs.LocalCoeff.BdA`: `cpart`, `Tm_sum`, `Ploc_zero_eq`, `Ploc_succ_sum`, `Ploc_good`, `Dl`, `Ploc_succ'`, `Dl_good`, `unroll`
- `YMFlow.M2.Proofs.LocalCoeff.ChainB`: `good_toZ`, `avg_rep`, `Tm_smul_rep`, `chain_rep`, `smul_toZ_bounds`, `chain_bound`
-/

@[expose] public section

section

noncomputable section

namespace YMFlow.Lib.Poly

open YMFlow Finset M2
open scoped ENNReal

variable {N : ℕ} {ε : ℝ}

/-! ## Constant parts -/

/-- `P(0)` as a polynomial. -/
def cpart (P : ZPoly N) : ZPoly N := P - YMFlow.M2.nonConst P

variable (K : Construction N ε) (H : HaarChart N) {n : ℕ} (Fd : YMFlow.M2.PertFlow K n) (F : Field ℤ (SU N) → ℝ)

theorem Tm_sum (hT : TPF N) (hL : YMFlow.M2.FormalZ.PartLin K) {ι : Type} (s : Finset ι) {f : ι → ZPoly N}
    {D : ℕ} (h : ∀ x ∈ s, Good (f x) D) (m' : ℕ) :
    Tm K H n Fd.W m' (∑ x ∈ s, f x) = ∑ x ∈ s, Tm K H n Fd.W m' (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Tm_zero K H Fd hT hL m'
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, Tm_add K H Fd hT hL (h a (mem_insert_self a s))
      (Good.sum s fun x hx => h x (mem_insert_of_mem hx)), ih fun x hx => h x (mem_insert_of_mem hx)]

/-! ## Goodness of `P_{i,j}` -/

theorem Ploc_zero_eq (m j : ℕ) : Ploc K H n Fd.W Fd.a m F 0 j = P0 F j := rfl

theorem Ploc_succ_sum (m i j : ℕ) : Ploc K H n Fd.W Fd.a m F (i + 1) j =
    ∑ j' ∈ range (j + 1), stepCoeff K H n Fd.W Fd.a m i (j - j') (Ploc K H n Fd.W Fd.a m F i j') := by
  funext d x; simp only [Finset.sum_apply]; rfl

theorem Ploc_good (hT : TPF N) (hB : YMFlow.M2.FormalZ.PartBound K) (hA : YMFlow.M2.FormalZ.PartAlg K) (X : Finset (Link ℤ))
    (hDep : DependsOn F (X : Set (Link ℤ))) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X) (m : ℕ) :
    ∀ i j, Good (Ploc K H n Fd.W Fd.a m F i j) j ∧ YMFlow.M2.ZPolyParity (Ploc K H n Fd.W Fd.a m F i j) j := by
  intro i
  induction i with
  | zero => exact fun j => ⟨P0_good F X hDep hCk j, P0_parity F j⟩
  | succ i ih =>
    intro j
    rw [Ploc_succ_sum]
    refine ⟨Good.sum _ fun j' hj' => ?_, parity_sum _ fun j' hj' => ?_⟩
    · rw [mem_range] at hj'
      exact (stepCoeff_good K H Fd hT hB hA (ih j').1 m i (j - j')).mono (by omega)
    · rw [mem_range] at hj'
      refine parity_congr (stepCoeff_parity K H Fd hT hA (ih j').1 (ih j').2 m i (j - j')) ?_
      rw [Nat.even_iff]; omega

/-! ## The remainder `Δ_i` -/

/-- `Δ_i = Σ_{j'<j} 𝒮_{i,j-j'}P_{i,j'}`. -/
def Dl (m i j : ℕ) : ZPoly N :=
  ∑ j' ∈ range j, stepCoeff K H n Fd.W Fd.a m i (j - j') (Ploc K H n Fd.W Fd.a m F i j')

theorem Ploc_succ' (m i j : ℕ) : Ploc K H n Fd.W Fd.a m F (i + 1) j =
    Tm K H n Fd.W (m + i) (Ploc K H n Fd.W Fd.a m F i j) + Dl K H Fd F m i j :=
  Ploc_succ K H n Fd.W Fd.a m F i j

theorem Dl_good (hT : TPF N) (hB : YMFlow.M2.FormalZ.PartBound K) (hA : YMFlow.M2.FormalZ.PartAlg K) (X : Finset (Link ℤ))
    (hDep : DependsOn F (X : Set (Link ℤ))) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X) (m i j : ℕ) :
    Good (Dl K H Fd F m i j) j :=
  Good.sum _ fun j' hj' => (stepCoeff_good K H Fd hT hB hA
    (Ploc_good K H Fd F hT hB hA X hDep hCk m i j').1 m i (j - j')).mono (by rw [mem_range] at hj'; omega)

theorem unroll (hT : TPF N) (hB : YMFlow.M2.FormalZ.PartBound K) (hA : YMFlow.M2.FormalZ.PartAlg K) (hL : YMFlow.M2.FormalZ.PartLin K)
    (X : Finset (Link ℤ)) (hDep : DependsOn F (X : Set (Link ℤ)))
    (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X) (m j : ℕ) : ∀ i : ℕ, Ploc K H n Fd.W Fd.a m F i j =
      chainT K H Fd m i (P0 F j) + ∑ i' ∈ range i, chainT K H Fd (m + i' + 1) (i - 1 - i') (Dl K H Fd F m i' j) := by
  have gP := P0_good F X hDep hCk j
  have gD := fun i' => Dl_good K H Fd F hT hB hA X hDep hCk m i' j
  intro i
  induction i with
  | zero => simp [Ploc_zero_eq, chainT_zero_steps]
  | succ i ih =>
    rw [Ploc_succ', ih, Tm_add K H Fd hT hL (chainT_good K H Fd hT hB hA gP m i)
      (Good.sum _ fun i' _ => chainT_good K H Fd hT hB hA (gD i') _ _),
      Tm_sum K H Fd hT hL _ (fun i' _ => chainT_good K H Fd hT hB hA (gD i') _ _), sum_range_succ,
      chainT_succ, add_assoc]
    congr 1
    have hlast : i + 1 - 1 - i = 0 := by omega
    rw [hlast, chainT_zero_steps]
    congr 1
    refine sum_congr rfl fun i' hi' => ?_
    rw [mem_range] at hi'
    rw [show i + 1 - 1 - i' = (i - 1 - i') + 1 by omega, chainT_succ,
      show m + i' + 1 + (i - 1 - i') = m + i by omega]

end YMFlow.Lib.Poly
end
end

section

noncomputable section

namespace YMFlow.Lib.Poly

open YMFlow Finset M2
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} (K : Construction N ε) (H : HaarChart N) {n : ℕ} (Fd : YMFlow.M2.PertFlow K n)

theorem good_toZ {D : ℕ} (Q : Poly N D) {ν : ℝ} (hν : 0 < ν) (hQ : Q.wnorm ν ≠ ⊤) : Good Q.toZ D :=
  ⟨YMFlow.Lib.OneStep.toZ_degLE Q, toZ_symm Q, ν, hν, by rwa [wnorm_toZ]⟩

/-- The identity theorem with x.formalz `PartWick`: `⟨R⟩_0 = λ·Q` once `𝒥_{m'',1}R = λ·Q` on the
finitely supported fields. -/
theorem avg_rep (hA : YMFlow.M2.FormalZ.PartAlg K) (hW : YMFlow.M2.FormalZ.PartWick K) {R : ZPoly N} {D : ℕ}
    (hD : R.DegLE D) (hS : R.IsSymm) {ν : ℝ} (hν : 0 < ν) (hn : ZPoly.wnorm ν R ≠ ⊤) {Q : Poly N D}
    {ν'' : ℝ} (hν'' : 0 ≤ ν'') (hQn : Q.wnorm ν'' ≠ ⊤) (lam : ℝ) (m'' : ℕ)
    (hJ : ∀ A : Field ℤ (Lie N), {e | A e ≠ 0}.Finite →
      Jexp K.params m'' 1 (YMFlow.Lib.Taylor.toPoly R hD hS) A = lam * Q.eval A) :
    avgLevel K H n Fd.W m'' R 0 = lam • Q.toZ := by
  have hPn : (YMFlow.Lib.Taylor.toPoly R hD hS).wnorm ν ≠ ⊤ := ne_top_of_le_ne_top hn (YMFlow.Lib.Taylor.wnorm_toPoly R hD hS ν)
  have hAl := hA Fd.c Fd.Cj n Fd.W H m'' R D 0
  refine eq_of_eval_fin (hAl.1 hD) hAl.2.2.2 (fun d hd => by simp [YMFlow.Lib.OneStep.toZ_degLE Q d hd])
    (fun d s σ => by simp [toZ_symm Q d s σ]) fun A hA => ?_
  have e := (hW Fd.c Fd.Cj n Fd.W H m'' D (YMFlow.Lib.Taylor.toPoly R hD hS) ν hν hPn A (growsPoly_of_fin hA)).2
  rw [toZ_toPoly] at e
  rw [e, hJ A hA, YMFlow.Lib.Poly.eval_smul_LocalCoeff, eval_toZ Q hν'' hQn hA]

/-- One step of the chain: `T_{m''}(λQ) = λQ'` once `𝒥_{m'',1}Q = Q'` on the finitely supported fields. -/
theorem Tm_smul_rep (hT : TPF N) (hA : YMFlow.M2.FormalZ.PartAlg K) (hW : YMFlow.M2.FormalZ.PartWick K) {D : ℕ}
    {Q Q' : Poly N D} {ν' : ℝ} (hν' : 0 < ν') (hQn : Q.wnorm ν' ≠ ⊤) (hQ'n : Q'.wnorm ν' ≠ ⊤)
    (hQv : Q.VanishesOnGrad) (lam : ℝ) (m'' : ℕ)
    (hJ : ∀ A : Field ℤ (Lie N), {e | A e ≠ 0}.Finite → Jexp K.params m'' 1 Q A = Q'.eval A) :
    Tm K H n Fd.W m'' (lam • Q.toZ) = lam • Q'.toZ := by
  have hgQ := good_toZ Q hν' hQn
  have hvQ : ∀ l, (CKern.toForm (Q.toZ l)).VanishesOnGrad := fun l => by
    change (CKern.toForm (Form.coordZ (Q.coef l))).VanishesOnGrad
    rw [toForm_coordZ]; exact hQv l
  obtain ⟨C1, -, hC1⟩ := hT ν' hν' D 0
  have tQ := hC1 _ hgQ.1 hgQ.2.1 (by rw [wnorm_toZ]; exact hQn)
  unfold Tm
  rw [compWPoly_smul hT hgQ, tQ.2.2.2.2.2.2.1 hvQ]
  have hsQD : (lam • Q.toZ).DegLE D := fun d hd => by simp [YMFlow.Lib.OneStep.toZ_degLE _ d hd]
  have hsQS : (lam • Q.toZ).IsSymm := fun d s σ => by simp [toZ_symm _ d s σ]
  refine avg_rep K H Fd hA hW hsQD hsQS hν' (ne_top_of_le_ne_top (ENNReal.mul_ne_top
    ENNReal.coe_ne_top (by rw [wnorm_toZ]; exact hQn)) (wnorm_smul_le _ _ _)) hν'.le hQ'n lam _
    fun A hA => ?_
  rw [← hJ A hA]
  refine Jexp_smul _ _ _ lam (fun l => ?_) A
  change CKern.toForm (lam • Form.coordZ (Q.coef l)) = _
  rw [toForm_smul, toForm_coordZ]

theorem chain_rep (hT : TPF N) (hA : YMFlow.M2.FormalZ.PartAlg K) (hW : YMFlow.M2.FormalZ.PartWick K)
    (hMS : ManySteps.Stmt N ε K) {ν : ℝ} (hν : 0 < ν) (D : ℕ) :
    ∃ ν' C c : ℝ, 0 < ν' ∧ 0 < c ∧ 0 ≤ C ∧ ∀ (m' : ℕ) (G : ZPoly N), Good G D → ∀ lam : ℝ, 0 < lam →
      ZPoly.wnorm ν (compWPoly G 0) ≤ ENNReal.ofReal lam → ∀ k : ℕ, 1 ≤ k →
      ∃ Q : Poly N D, chainT K H Fd m' k G = lam • Q.toZ ∧ |Q.const| ≤ C ∧
        Q.wnormNC ν' ≤ ENNReal.ofReal (C * Real.exp (-(c * k))) := by
  obtain ⟨c, hc, ⟨ν', C, hν', hMSC⟩, -⟩ := hMS ν hν D
  refine ⟨ν', max C 0, c, hν', hc, le_max_right _ _, ?_⟩
  intro m' G hG lam hlam hcw
  obtain ⟨ν0, hν0, hn0⟩ := hG.2.2
  obtain ⟨C0, -, hC0⟩ := hT ν0 hν0 D 0
  have tk := hC0 G hG.1 hG.2.1 hn0
  have hcD : (compWPoly G 0).DegLE D := tk.2.1
  have hcS := tk.2.2.1
  have hsD : (lam⁻¹ • compWPoly G 0).DegLE D := fun d hd => by simp [hcD d hd]
  have hsS : (lam⁻¹ • compWPoly G 0).IsSymm := fun d s σ => by simp [hcS d s σ]
  have hP₀n : (YMFlow.Lib.Taylor.toPoly _ hsD hsS).wnorm ν ≤ 1 := by
    refine (YMFlow.Lib.Taylor.wnorm_toPoly _ hsD hsS ν).trans ((wnorm_smul_le ν _ _).trans ?_)
    rw [YMFlow.Lib.Misc.enorm_eq, abs_inv, abs_of_pos hlam]
    calc ENNReal.ofReal lam⁻¹ * ZPoly.wnorm ν (compWPoly G 0) ≤ ENNReal.ofReal lam⁻¹ * ENNReal.ofReal lam := by
          gcongr
      _ = 1 := by rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hlam.ne', ENNReal.ofReal_one]
  have hP₀v : (YMFlow.Lib.Taylor.toPoly _ hsD hsS).VanishesOnGrad := fun l => by
    change (CKern.toForm (lam⁻¹ • compWPoly G 0 l)).VanishesOnGrad
    rw [toForm_smul]
    exact vanish_smul (tk.2.2.2.2.2.1 l) _
  choose Q hQ using fun k => hMSC m' k _ hP₀n hP₀v
  have hQnc : ∀ k : ℕ, (Q k).wnormNC ν' ≤ ENNReal.ofReal (max C 0 * Real.exp (-(c * k))) := fun k =>
    (hQ k).2.2.2.1.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  have hQn : ∀ k, (Q k).wnorm ν' ≠ ⊤ := fun k => by
    rw [← wnorm_toZ]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (wnorm_toZ_le (Q k) ν' (hQ k).2.2.1 (hQnc k) (by positivity))
  have main : ∀ k, chainT K H Fd m' (k + 1) G = lam • (Q (k + 1)).toZ := by
    intro k
    induction k with
    | zero =>
      rw [chainT_succ, chainT_zero_steps, Nat.add_zero]
      refine avg_rep K H Fd hA hW hcD hcS (half_pos hν0) (ne_top_of_le_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn0) tk.2.2.2.1) hν'.le (hQn 1) lam m' fun A hA => ?_
      rw [← (hQ 1).2.1 A (growsPoly_of_fin hA)]
      refine Jexp_smul _ _ _ lam (fun l => ?_) A
      change CKern.toForm (compWPoly G 0 l) = lam • CKern.toForm (lam⁻¹ • compWPoly G 0 l)
      rw [toForm_smul, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
    | succ k ih =>
      rw [chainT_succ, ih]
      exact Tm_smul_rep K H Fd hT hA hW hν' (hQn (k + 1)) (hQn (k + 2)) (hQ (k + 1)).1 lam _
        fun A hA => ((hQ (k + 1)).2.2.2.2 1 A (growsPoly_of_fin hA)).trans
          ((hQ (k + 2)).2.1 A (growsPoly_of_fin hA))
  intro k hk
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact ⟨Q (k + 1), main k, (hQ (k + 1)).2.2.1.trans (le_max_left _ _), hQnc (k + 1)⟩

theorem smul_toZ_bounds {D : ℕ} (Q : Poly N D) {ν₁ ν' C₁ c lam : ℝ} (hν' : ν' ≤ ν₁) (hlam : 0 < lam)
    (hC₁ : 0 ≤ C₁) (hc : 0 ≤ c) (k : ℕ) (hQc : |Q.const| ≤ C₁)
    (hQnc : Q.wnormNC ν₁ ≤ ENNReal.ofReal (C₁ * Real.exp (-(c * k)))) :
    ZPoly.wnorm ν' (lam • Q.toZ) ≤ ENNReal.ofReal (2 * C₁ * lam) ∧
      ZPoly.wnorm ν' (YMFlow.M2.nonConst (lam • Q.toZ)) ≤ ENNReal.ofReal (C₁ * Real.exp (-(c * k)) * lam) := by
  have he := YMFlow.Lib.Series.exp_neg_le_one hc k
  constructor
  · refine (wnorm_mono hν' _).trans ((wnorm_smul_le _ _ _).trans ?_)
    rw [YMFlow.Lib.Misc.enorm_eq, abs_of_pos hlam]
    calc ENNReal.ofReal lam * ZPoly.wnorm ν₁ Q.toZ
        ≤ ENNReal.ofReal lam * ENNReal.ofReal (C₁ + C₁ * Real.exp (-(c * k))) := by
          gcongr
          exact wnorm_toZ_le Q ν₁ hQc hQnc (by positivity)
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul hlam.le]
          refine ENNReal.ofReal_le_ofReal ?_
          nlinarith [mul_nonneg hlam.le (mul_nonneg hC₁ (sub_nonneg.2 he))]
  · rw [nonConst_smul]
    refine (wnorm_mono hν' _).trans ((wnorm_smul_le _ _ _).trans ?_)
    rw [YMFlow.Lib.Misc.enorm_eq, abs_of_pos hlam, wnorm_nonConst_toZ]
    calc ENNReal.ofReal lam * Q.wnormNC ν₁
        ≤ ENNReal.ofReal lam * ENNReal.ofReal (C₁ * Real.exp (-(c * k))) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul hlam.le]; congr 1; ring

theorem chain_bound (hT : TPF N) (hA : YMFlow.M2.FormalZ.PartAlg K) (hW : YMFlow.M2.FormalZ.PartWick K)
    (hMS : ManySteps.Stmt N ε K) {ν : ℝ} (hν : 0 < ν) (D : ℕ) :
    ∃ ν' C c : ℝ, 0 < ν' ∧ ν' ≤ ν ∧ 0 < c ∧ 0 ≤ C ∧ ∀ (m' k : ℕ) (G : ZPoly N), G.DegLE D → G.IsSymm →
      ZPoly.wnorm ν G ≠ ⊤ →
      ZPoly.wnorm ν' (chainT K H Fd m' k G) ≤ ENNReal.ofReal C * ZPoly.wnorm ν G ∧
      ZPoly.wnorm ν' (YMFlow.M2.nonConst (chainT K H Fd m' k G)) ≤
        ENNReal.ofReal (C * Real.exp (-(c * k))) * ZPoly.wnorm ν G := by
  obtain ⟨CT, hCT, hTk⟩ := hT ν hν D 0
  obtain ⟨ν₁, C₁, c, hν₁, hc, hC₁, hrep⟩ := chain_rep K H Fd hT hA hW hMS (half_pos hν) D
  set M := max 1 (2 * C₁ * CT)
  refine ⟨min ν₁ ν, M, c, lt_min hν₁ hν, min_le_right _ _, hc, by positivity, ?_⟩
  intro m' k G hD hS hn
  have hG : Good G D := ⟨hD, hS, ν, hν, hn⟩
  set w := (ZPoly.wnorm ν G).toReal
  have hw : ZPoly.wnorm ν G = ENNReal.ofReal w := (ENNReal.ofReal_toReal hn).symm
  have hw0 : 0 ≤ w := ENNReal.toReal_nonneg
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2 : 2 * C₁ * CT ≤ M := le_max_right _ _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [chainT_zero_steps]
    have h1 : ZPoly.wnorm (min ν₁ ν) G ≤ ZPoly.wnorm ν G := wnorm_mono (min_le_right _ _) G
    have h2 : ∀ x : ℝ, 1 ≤ x → ZPoly.wnorm ν G ≤ ENNReal.ofReal x * ZPoly.wnorm ν G := fun x hx =>
      le_mul_of_one_le_left zero_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hx)
    refine ⟨h1.trans (h2 M hM1), (wnorm_nonConst_le _ _).trans (h1.trans (h2 _ ?_))⟩
    simpa using hM1
  have hcw : ∀ δ : ℝ, 0 < δ → ZPoly.wnorm (ν / 2) (compWPoly G 0) ≤ ENNReal.ofReal (CT * w + δ) := by
    intro δ hδ
    refine (hTk G hD hS hn).2.2.2.1.trans ?_
    rw [hw, ← ENNReal.ofReal_mul hCT]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have key : ∀ δ : ℝ, 0 < δ →
      ZPoly.wnorm (min ν₁ ν) (chainT K H Fd m' k G) ≤
        ENNReal.ofReal (2 * C₁ * CT * w + 2 * C₁ * δ) ∧
      ZPoly.wnorm (min ν₁ ν) (YMFlow.M2.nonConst (chainT K H Fd m' k G)) ≤
        ENNReal.ofReal (C₁ * CT * Real.exp (-(c * k)) * w + C₁ * Real.exp (-(c * k)) * δ) := by
    intro δ hδ
    have hlam : 0 < CT * w + δ := by positivity
    obtain ⟨Q, hQe, hQc, hQnc⟩ := hrep m' G hG _ hlam (hcw δ hδ) k hk
    rw [hQe]
    obtain ⟨b1, b2⟩ := smul_toZ_bounds Q (min_le_left ν₁ ν) hlam hC₁ hc.le k hQc hQnc
    exact ⟨b1.trans_eq (by congr 1; ring), b2.trans_eq (by congr 1; ring)⟩
  constructor
  · refine (le_of_forall_delta (by positivity) fun δ hδ => (key δ hδ).1).trans ?_
    rw [hw, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hM2 hw0)
  · refine (le_of_forall_delta (by positivity) fun δ hδ => (key δ hδ).2).trans ?_
    rw [hw, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hw0)
    have : C₁ * CT ≤ M := by nlinarith [mul_nonneg hC₁ hCT]
    nlinarith [(Real.exp_pos (-(c * k))).le]

end YMFlow.Lib.Poly
end
end
