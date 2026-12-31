module

public import YMFlow.M2.Proofs.HeatGauss.Torus
public import YMFlow.Paper.Defs.Formal
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import YMFlow.Lib.Gaussian.Gaussian02
public import YMFlow.Lib.Gaussian.Gaussian03
import YMFlow.Lib.Gaussian.Gaussian06
import YMFlow.Lib.Poly.Poly01
import YMFlow.Lib.Resolvent.Resolvent03
import YMFlow.Lib.SUChart.SUChart04
import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Series.Series02
import YMFlow.Lib.Series.Series06

/-!
# x.heatgauss, helper: `PT = torusPj` (`PartP`)

The cumulant sum is `[s^j] -log μ(s)` (`cum_identity`), `μ_k = E[k-th coefficient of exp(-Σ s^j Y_j)]` is
`(T E_k)(JB, B)` (Gaussian moments, `gauss_moment`), so `torusCumSum j B = Σ_k Λ_{j,k}(JB, B)`. `Λ_{j,k}` and `u_{j,k}`
differ by constants (`lam_peq_uK`), which the subtraction at `B = 0` removes, and `heatP j B = Σ_k u_{j,k}(JB, B)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory MvPolynomial Finset
open scoped Nat

namespace YMFlow.M2.Proofs.HeatGauss

open YMFlow YMFlow.M2

section Lin

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem heatT_add (Γ : σ → σ → ℝ) (p q : MvPolynomial σ ℝ) : Lib.Gaussian.heatT Γ (p + q) = Lib.Gaussian.heatT Γ p + Lib.Gaussian.heatT Γ q := by
  rw [← Lib.Gaussian.heatN_eq_heatT Γ (N := p.totalDegree + q.totalDegree + (p + q).totalDegree + 1) (by omega),
    ← Lib.Gaussian.heatN_eq_heatT Γ (N := p.totalDegree + q.totalDegree + (p + q).totalDegree + 1) (p := p) (by omega),
    ← Lib.Gaussian.heatN_eq_heatT Γ (N := p.totalDegree + q.totalDegree + (p + q).totalDegree + 1) (p := q) (by omega),
    Lib.Gaussian.heatN_add]

theorem heatT_C_mul (Γ : σ → σ → ℝ) (c : ℝ) (p : MvPolynomial σ ℝ) : Lib.Gaussian.heatT Γ (C c * p) = C c * Lib.Gaussian.heatT Γ p := by
  rw [← Lib.Gaussian.heatN_eq_heatT Γ (N := p.totalDegree + (C c * p).totalDegree + 1) (by omega),
    ← Lib.Gaussian.heatN_eq_heatT Γ (N := p.totalDegree + (C c * p).totalDegree + 1) (p := p) (by omega), Lib.Gaussian.heatN_C_mul]

/-- `p ↦ (T p)(V)`, a linear map. -/
@[expose] def evHeat (Γ : σ → σ → ℝ) (V : σ → ℝ) : MvPolynomial σ ℝ →ₗ[ℝ] ℝ where
  toFun p := eval V (Lib.Gaussian.heatT Γ p)
  map_add' p q := by rw [heatT_add, map_add]
  map_smul' c p := by rw [smul_eq_C_mul, heatT_C_mul, map_mul, eval_C, RingHom.id_apply, smul_eq_mul]

theorem evHeat_apply (Γ : σ → σ → ℝ) (V : σ → ℝ) (p : MvPolynomial σ ℝ) :
    evHeat Γ V p = eval V (Lib.Gaussian.heatT Γ p) := rfl

end Lin

section Torus

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The instance search does not find it through `MSlot` by itself. -/
local instance instDecFreeT (b : ℕ) (L : ℕ+) : DecidableEq (FreeT b L) := inferInstance

/-- The moments: `μ_k = (T E_k)(JB, B)`. -/
theorem muC_gauss (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N)
    (Lc Lf : ℕ+) (hL : (Lf : ℕ) = K.b * Lc) (hTor : Vertices.PartTorus K)
    (hΓ : CovPSDT N (gammaT K.params Lc Lf (W 0).kernel)) (B : Field (Torus Lc) (Lie N)) (n k : ℕ)
    (hkn : k ≤ n) :
    Lib.Series.muC (gaussExpT (N := N) (torusGamma K (W 0) Lc Lf))
                   (fun m Z => torusYj K W H m (torusJB K (W 0) Lf B + Z) B) k =
      evHeat (Lib.Gaussian.ghat (gammaTor K (W 0).kernel Lc Lf))
                   (Lib.Gaussian.coordV (Sum.elim (fun x : FreeT K.b Lf => torusJB K (W 0) Lf B x.1) B))
                   (PowerSeries.coeff k (expS (seedSeries (seedT K H q (actionForms W) Lc Lf)) n)) := by
  have hy0 := constantCoeff_seedSeries (seedT K H q (actionForms W) Lc Lf)
  have hmom : ∀ (v : ℕ) (js : Fin v → ℕ), (∀ i, 1 ≤ js i) →
      gaussExpT (N := N) (torusGamma K (W 0) Lc Lf)
          (fun Z => ∏ i, torusYj K W H (js i) (torusJB K (W 0) Lf B + Z) B) =
        evHeat (Lib.Gaussian.ghat (gammaTor K (W 0).kernel Lc Lf))
          (Lib.Gaussian.coordV (Sum.elim (fun x : FreeT K.b Lf => torusJB K (W 0) Lf B x.1) B))
          (∏ i, PowerSeries.coeff (js i) (seedSeries (seedT K H q (actionForms W) Lc Lf))) := by
    intro v js hjs
    rw [evHeat_apply]
    have hc : ∏ i, PowerSeries.coeff (js i) (seedSeries (seedT K H q (actionForms W) Lc Lf)) =
        ∏ i, Lib.Gaussian.polyF (seedT K H q (actionForms W) Lc Lf (js i)) (js i + 2) :=
      Finset.prod_congr rfl fun i _ => by
        rw [seedSeries, PowerSeries.coeff_mk, if_neg (by have := hjs i; omega)]
    rw [hc]
    exact gauss_moment K (W 0).kernel Lc Lf hΓ B _ ((@Lib.Gaussian.torusJB_tree _ _ _ _ K (W 0) _ Lf B))
      (fun A => ∏ i, torusYj K W H (js i) A B) _ fun A hA => by
        rw [map_prod]
        exact Finset.prod_congr rfl fun i _ => by
          rw [hTor c Cj q W H Lc Lf hL (js i) (hjs i) A B hA, Lib.Gaussian.polyEvalT_eq]
  unfold Lib.Series.muC expS
  rw [map_sum, map_sum]
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (by omega : k + 1 ≤ n + 1)) fun v _ hv => by
    rw [map_rat_smul, map_rat_smul, Lib.Series.coeff_pow_eq _ hy0,
      Lib.Series.sumCompR_eq_zero (by simp only [mem_range, not_lt] at hv; omega), map_zero, smul_zero]]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_rat_smul, map_rat_smul, Lib.Series.coeff_pow_eq _ hy0,
    Lib.Series.map_sumCompR (evHeat (Lib.Gaussian.ghat (gammaTor K (W 0).kernel Lc Lf))
      (Lib.Gaussian.coordV (Sum.elim (fun x : FreeT K.b Lf => torusJB K (W 0) Lf B x.1) B))), Rat.smul_def]
  push_cast
  congr 1
  exact Lib.Series.sumCompR_congr fun js h1 _ => hmom v js h1

/-- The cumulant sum is `Σ_k Λ_{j,k}(JB, B)`. -/
theorem cumSum_eq (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N)
    (Lc Lf : ℕ+) (hL : (Lf : ℕ) = K.b * Lc) (hTor : Vertices.PartTorus K)
    (hΓ : CovPSDT N (gammaT K.params Lc Lf (W 0).kernel)) (B : Field (Torus Lc) (Lie N)) (j : ℕ) :
    ∃ K0, ∀ K', K0 ≤ K' → torusCumSum K W H Lf j B =
      ∑ k ∈ range K', eval (Lib.Gaussian.coordV (Sum.elim (fun x : FreeT K.b Lf => torusJB K (W 0) Lf B x.1) B))
        (lam (Lib.Gaussian.ghat (gammaTor K (W 0).kernel Lc Lf))
          (expS (seedSeries (seedT K H q (actionForms W) Lc Lf)) j) j j k) := by
  set Y := seedT K H q (actionForms W) Lc Lf
  set G := Lib.Gaussian.ghat (N := N) (Co := Link (Torus Lc)) (gammaTor K (W 0).kernel Lc Lf)
  set V := Lib.Gaussian.coordV (Sum.elim (fun x : FreeT K.b Lf => torusJB K (W 0) Lf B x.1) B)
  set E := expS (seedSeries Y) j
  obtain ⟨K0, hK0⟩ := coeff_logS_eval G E j j V
  refine ⟨K0, fun K' hK' => ?_⟩
  rw [← hK0 K' hK']
  unfold torusCumSum
  rw [Lib.Series.cum_identity (gaussExpT (N := N) (torusGamma K (W 0) Lc Lf))
    (fun m Z => torusYj K W H m (torusJB K (W 0) Lf B + Z) B) j]
  set μ : PowerSeries ℝ := PowerSeries.mk fun k => eval V (Lib.Gaussian.heatT G (PowerSeries.coeff k E))
  have hμ0 : PowerSeries.constantCoeff μ = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_expS _ (constantCoeff_seedSeries Y),
      ← C_1, Lib.Gaussian.heatT_C, eval_C]
  have hμ1 : PowerSeries.constantCoeff (μ - 1) = 0 := by rw [map_sub, hμ0, map_one, sub_self]
  have hcomp : ∀ r, sumCompositions r j
      (fun ks => ∏ i, Lib.Series.muC (gaussExpT (N := N) (torusGamma K (W 0) Lc Lf))
        (fun m Z => torusYj K W H m (torusJB K (W 0) Lf B + Z) B) (ks i)) =
      PowerSeries.coeff j ((μ - 1) ^ r) := by
    intro r
    rw [Lib.Series.coeff_pow_eq _ hμ1, Lib.Series.sumCompositions_eq_sumCompR]
    refine Lib.Series.sumCompR_congr fun ks h1 h2 => Finset.prod_congr rfl fun i _ => ?_
    rw [map_sub, PowerSeries.coeff_one, if_neg (by have := h1 i; omega), sub_zero, PowerSeries.coeff_mk,
      muC_gauss K W H Lc Lf hL hTor hΓ B j (ks i) (h2 i), evHeat_apply]
  have hX : PowerSeries.X ∣ μ - 1 := PowerSeries.X_dvd_iff.2 hμ1
  have htop : PowerSeries.coeff j ((μ - 1) ^ (j + 1)) = 0 :=
    PowerSeries.X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd hX _) j (by omega)
  unfold logS
  rw [map_sum, Finset.sum_Icc_succ_top (by omega), map_rat_smul, htop, smul_zero, add_zero]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hcomp, map_rat_smul, Rat.smul_def]
  push_cast
  rfl

theorem eval_zero_uK {Fi Co : Type} [Fintype Fi] [Fintype Co] [DecidableEq Fi] [DecidableEq Co]
    (Γ : Fi → Fi → ℝ) (Y : ℕ → (d : ℕ) → MKern Fi Co N d) (hUq : HeatRec.Uniq N) (D j k : ℕ) :
    eval 0 (uK Γ Y D j k) = 0 := by
  have S := (hUq Fi Co Γ Y (heatU Γ Y)).mpr rfl
  unfold uK
  rw [map_sum]
  refine Finset.sum_eq_zero fun d _ => ?_
  rcases d with _ | d
  · rw [S.1, Lib.Gaussian.polyK_zero, map_zero]
  · exact Lib.Gaussian.eval_zero_polyK (by omega) _

theorem uK_time {Fi Co : Type} [Fintype Fi] [Fintype Co] [DecidableEq Fi] [DecidableEq Co]
    (Γ : Fi → Fi → ℝ) (Y : ℕ → (d : ℕ) → MKern Fi Co N d) (hY : HeatSeedDeg Y) (hTime : HeatRec.Time N)
    (D j k : ℕ) (hj : 1 ≤ j) (hk : heatKmax j < k) : uK Γ Y D j k = 0 := by
  unfold uK
  exact Finset.sum_eq_zero fun d _ => by rw [hTime Fi Co Γ Y hY j k d hj hk, Lib.Gaussian.polyK_zero]

/-- `P_j` of the cumulants is `Σ_{k ≤ ⌊3j/2⌋} u_{j,k}(JB, B)`. -/
theorem torusPj_eq (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N)
    (Lc Lf : ℕ+) (hL : (Lf : ℕ) = K.b * Lc) (hTor : Vertices.PartTorus K)
    (hΓ : CovPSDT N (gammaT K.params Lc Lf (W 0).kernel))
    (hsym : ∀ e e', gammaT K.params Lc Lf (W 0).kernel e e' = gammaT K.params Lc Lf (W 0).kernel e' e)
    (hY : HeatSeedDeg (seedT K H q (actionForms W) Lc Lf)) (hUq : HeatRec.Uniq N) (hSym : HeatRec.Symm N)
    (hTime : HeatRec.Time N) (j : ℕ) (hj : 1 ≤ j) (B : Field (Torus Lc) (Lie N)) :
    torusPj K W H Lf j B = ∑ k ∈ range (heatKmax j + 1),
      eval (Lib.Gaussian.coordV (Sum.elim (fun x : FreeT K.b Lf => torusJB K (W 0) Lf B x.1) B))
        (uK (gammaTor K (W 0).kernel Lc Lf) (seedT K H q (actionForms W) Lc Lf) (j + 4) j k) := by
  obtain ⟨K1, h1⟩ := cumSum_eq K W H Lc Lf hL hTor hΓ B j
  obtain ⟨K2, h2⟩ := cumSum_eq K W H Lc Lf hL hTor hΓ 0 j
  have hpeq := lam_peq_uK (gammaTor K (W 0).kernel Lc Lf) (fun x y => hsym x.1 y.1)
    (seedT K H q (actionForms W) Lc Lf) hY hUq hSym j j hj le_rfl
  have hV0 : Lib.Gaussian.coordV (Sum.elim (fun x : FreeT K.b Lf => torusJB K (W 0) Lf (0 : Field (Torus Lc) (Lie N)) x.1)
      (0 : Field (Torus Lc) (Lie N))) = 0 := by
    funext a
    rcases a with ⟨x | f, α⟩ <;> simp [Lib.Gaussian.coordV, torusJB]
  unfold torusPj
  rw [if_neg (by omega), h1 (K1 + K2 + heatKmax j + 1) (by omega), h2 (K1 + K2 + heatKmax j + 1) (by omega),
    ← Finset.sum_sub_distrib, hV0]
  rw [Finset.sum_congr rfl fun k _ => Lib.Poly.eval_sub_eq_of_pderiv_eq (hpeq k) _ _]
  simp only [eval_zero_uK _ _ hUq, sub_zero]
  symm
  refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => ?_
  rw [uK_time _ _ hY hTime _ j k hj (by simp only [mem_range, not_lt] at hk; omega), map_zero]

theorem evalFin_mul_sum {Co : Type} {d : ℕ} (c : ℝ) {ι : Type} (s : Finset ι) (F : ι → CKern Co N d)
    (B : Co →₀ Lie N) : CKern.evalFin (fun x => c * ∑ k ∈ s, F k x) B = c * ∑ k ∈ s, (F k).evalFin B := by
  simp only [CKern.evalFin, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]

/-- `P_j` of the recursion is `Σ_{k ≤ ⌊3j/2⌋} u_{j,k}(JB, B)`. -/
theorem PT_eq (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N)
    (Lc Lf : ℕ+) (hY : HeatSeedDeg (seedT K H q (actionForms W) Lc Lf)) (hUq : HeatRec.Uniq N) (j : ℕ)
    (hj : 1 ≤ j) (B : Field (Torus Lc) (Lie N)) :
    PT K H q (W 0).kernel (actionForms W) Lc Lf j (Finsupp.equivFunOnFinite.symm B) =
      ∑ k ∈ range (heatKmax j + 1),
        eval (Lib.Gaussian.coordV (Sum.elim (fun x : FreeT K.b Lf => torusJB K (W 0) Lf B x.1) B))
          (uK (gammaTor K (W 0).kernel Lc Lf) (seedT K H q (actionForms W) Lc Lf) (j + 4) j k) := by
  have S := (hUq _ _ (gammaTor K (W 0).kernel Lc Lf) (seedT K H q (actionForms W) Lc Lf)
    (heatU (gammaTor K (W 0).kernel Lc Lf) (seedT K H q (actionForms W) Lc Lf))).mpr rfl
  have hX : Sum.elim (fun x => ∑ f, jTor K (W 0).kernel Lc Lf x f • (Finsupp.equivFunOnFinite.symm B) f)
      (fun f => (Finsupp.equivFunOnFinite.symm B) f) =
      Sum.elim (fun x : FreeT K.b Lf => torusJB K (W 0) Lf B x.1) B := by
    funext e
    rcases e with x | f <;> simp [jTor, torusJB]
  unfold PT heatP heatOut
  rw [if_neg (by omega)]
  rw [Finset.sum_congr rfl fun d _ => by
    rw [evalFin_mul_sum, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]]
  simp only [evalFin_substJ, hX, Lib.Gaussian.kernEvalT_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold uK
  rw [map_sum]
  refine Finset.sum_subset (fun d hd => by simp only [mem_filter, mem_Icc] at hd; simp only [mem_range]; omega)
    fun d _ hd => ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · rw [S.1, Lib.Gaussian.polyK_zero, map_zero]
  · rw [heatU_vanish _ _ hY j hj k d hd1 fun h => hd (by
      unfold Lib.SUChart.DegInv at h; simp only [mem_filter, mem_Icc]; omega), Lib.Gaussian.polyK_zero, map_zero]

/-- **`PartP`**: `PT = torusPj`. -/
theorem partP (K : Construction N ε) (hHR : HeatRec.Stmt N) (hV : Vertices.Stmt N ε K)
    (hFl : Fluctuation.Stmt N ε K) : HeatGauss.PartP K := by
  intro c Cj q W H Lc Lf hK hL j B
  have hM := Lib.Resolvent.stepMatT_posDef K hFl hK hL
  have hΓ : CovPSDT N (gammaT K.params Lc Lf (W 0).kernel) := Lib.Resolvent.covPSDT_gammaT K.params Lc Lf (W 0).kernel hM
  have hsym := Lib.Resolvent.gammaT_symm K.params Lc Lf (W 0).kernel hM
  have hY := (hV.1 H q (actionForms W)).2 Lc Lf
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [PT, torusPj, torusKprime]
  · rw [PT_eq K W H Lc Lf hY hHR.1 j hj B,
      torusPj_eq K W H Lc Lf hL hV.2.2.2.1 hΓ hsym hY hHR.1 hHR.2.2 hHR.2.1 j hj B]

end Torus

end YMFlow.M2.Proofs.HeatGauss
