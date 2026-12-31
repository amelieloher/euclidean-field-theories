module

public import YMFlow.M2.Proofs.BypartsP.LamD
public import YMFlow.Lib.Graphs.Graphs03
public import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Taylor.Taylor01
public import YMFlow.Lib.Taylor.Taylor12
public import YMFlow.Lib.Taylor.Taylor16
import YMFlow.Lib.Taylor.Taylor28
import YMFlow.Lib.Taylor.Taylor38

/-!
# BypartsP, helper: the bound on the derivative of the logarithm of the weight

With `w = ψ_X'(0)v`, `s Λ'(X)v + ⟨P̃(A_X), v⟩ = -s(H-S)'w - s(S'(U_X) - S'(V_X))w - s(S - S̄)'w
- (DY^s v - Σ_{j≤n} s^j DY_j v)`, and every term is bounded.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BypartsP

open YMFlow Metric

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}

/-- The slice radius property of `exists_slice_radius`. -/
def SliceRad (N : ℕ) (r Kψ : ℝ) : Prop :=
  ∀ X : Lie N, ‖X‖ < r →
    ContDiffAt ℝ 1 (fun w => Lib.Taylor.psi N (X, w)) 0 ∧
    ‖fderiv ℝ (fun w => Lib.Taylor.psi N (X, w)) 0‖ ≤ Kψ ∧ Lib.Taylor.psi N (X, 0) = 0 ∧
    (∀ w : Lie N, ‖w‖ < r → expSU (Lib.Taylor.psi N (X, w)) * expSU X = expSU (X + w)) ∧
    ContDiffAt ℝ 1 (phiL N X) 0 ∧ phiL N X 0 = X ∧
    (∀ Y : Lie N, ‖Y‖ < r → expSU (phiL N X Y) = expSU Y * expSU X)

theorem SliceRad.three {r Kψ : ℝ} (hr : SliceRad N r Kψ) : ∀ X : Lie N, ‖X‖ < r →
    ContDiffAt ℝ 1 (fun w => Lib.Taylor.psi N (X, w)) 0 ∧ Lib.Taylor.psi N (X, 0) = 0 ∧
    (∀ w : Lie N, ‖w‖ < r → expSU (Lib.Taylor.psi N (X, w)) * expSU X = expSU (X + w)) :=
  fun X hX => ⟨(hr X hX).1, (hr X hX).2.2.1, (hr X hX).2.2.2.1⟩

/-- The Taylor property of `taylor_Ys` for the data `W` at the level `m`. -/
def TaylorProp (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N) (Lf Lc : ℕ+) (n : ℕ)
    (s rY CT : ℝ) : Prop :=
  ∀ (e' : Link (Torus Lf)) (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)),
    s * ‖((A, B) : Lib.Taylor.EF N Lf Lc)‖ < rY →
    ∃ D : Lie N →L[ℝ] ℝ, HasFDerivAt (fun X => torusYs K W H s (A + atLink e' X) B) D 0 ∧
    ∃ LY : ℕ → (Lie N →L[ℝ] ℝ),
      (∀ j ≤ n, HasFDerivAt (fun X => torusYj K W H j (A + atLink e' X) B) (LY j) 0) ∧
      ∀ Z, |D Z - ∑ j ∈ Finset.range (n + 1), s ^ j * LY j Z| ≤
        CT * s ^ (n + 1) * (1 + ‖((A, B) : Lib.Taylor.EF N Lf Lc)‖) ^ (n + 2) * ‖Z‖

theorem lam_eq_slices (W : Fin (q + 1) → LocalAction N c Cj) (S : EventSetting F m hm1 c₁ χ₀ D)
    (H : HaarChart N) (U : F.Fine m) (e' : Link (Torus (F.side m)))
    (B : Field (Torus (F.side (m + 1))) (Lie N)) :
    Lam W S H U (Lib.Misc.Ahat S U) e' B = fun X =>
      -sliceF (SmoothEnergy.gap F m hm1.prev) U e' X -
        (sliceF (F.S m hm1.prev) U e' X - sliceF (F.S m hm1.prev) (expField (S.s • Lib.Misc.Ahat S U)) e' X) -
        sliceF (fun V => F.S m hm1.prev V - F.Sbar m hm1.prev V) (expField (S.s • Lib.Misc.Ahat S U)) e' X -
        remainderR F m hm1.prev W (Lib.Graphs.AX (F := F) S.s (Lib.Misc.Ahat S U) e' X) -
        torusYs K W H S.s (Lib.Graphs.AX (F := F) S.s (Lib.Misc.Ahat S U) e' X) B :=
  funext fun X => lam_split W S H U (Lib.Misc.Ahat S U) e' B X

theorem lam_deriv (hD : DerivNorm.Stmt N) (hN : 0 < N) (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀)
    (S : EventSetting F m hm1 c₁ χ₀ D)
    (hL : 0 < Real.log (F.βs m)) (hbig : 2 * Lib.Misc.L7 S < S.s⁻¹)
    (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N) (n : ℕ)
    {r Kψ : ℝ} (hr : SliceRad N r Kψ) (h3r : 3 * (S.s * Lib.Misc.L7 S) ≤ r)
    {rY CT : ℝ} (hT : TaylorProp (K := K) W H (F.side m) (F.side (m + 1)) n S.s rY CT) (hCT : 0 ≤ CT)
    (hYc : ∀ P : Lib.Taylor.EF N (F.side m) (F.side (m + 1)), S.s * ‖P‖ < rY →
      ContDiffAt ℝ 1 (fun Q : Lib.Taylor.EF N (F.side m) (F.side (m + 1)) => torusYs K W H S.s Q.1 Q.2) P)
    (h3Y : S.s * (3 * Lib.Misc.L7 S) < rY)
    (hgap : IsCk 6 (SmoothEnergy.gap F m hm1.prev) Finset.univ)
    (hRs : ContDiff ℝ 1 (remainderR F m hm1.prev W))
    {CO uO : ℝ} (hO : ∀ (U : F.Fine m) e, ‖fderiv ℝ (Lib.Taylor.mslice (fun V => F.S m hm1.prev V -
      F.Sbar m hm1.prev V) U e) 0‖ ≤ CO * F.βs m ^ (-uO))
    (R : ℕ) {ΔS : ℝ} (hΔ0 : 0 ≤ ΔS) (hΔ : ∀ (U V : F.Fine m) e, (∀ f, ldist e f < R → U f = V f) →
      ∀ Y, |fderiv ℝ (Lib.Taylor.mslice (F.S m hm1.prev) U e) 0 Y - fderiv ℝ (Lib.Taylor.mslice (F.S m hm1.prev) V e) 0 Y| ≤
        ΔS * ‖Y‖)
    (U : F.Fine m) (hU : ∀ e, inTreeT K.b e → U e = 1) (e' : FreeT K.b (F.side m))
    (hK : Lib.Graphs.K0 S U e'.1 ≠ 0)
    (hR : ∀ f, ldist e'.1 f < R → LinkOfCellsT (F.side_succ hm1) S.o S.RY f)
    (B : Field (Torus (F.side (m + 1))) (Lie N)) (hB : ‖B‖ ≤ Lib.Misc.L7 S) :
    (∀ X ∈ ball (0 : Lie N) (3 * (S.s * Lib.Misc.L7 S)), ContDiffAt ℝ 1 (Lam W S H U (Lib.Misc.Ahat S U) e'.1 B) X) ∧
    ∀ X : Lie N, ‖X‖ < 2 * (S.s * Lib.Misc.L7 S) → ∀ v : Lie N, ‖v‖ ≤ 1 →
      |S.s * fderiv ℝ (Lam W S H U (Lib.Misc.Ahat S U) e'.1 B) X v +
          inner ℝ (Ptil (F := F) (W 0).kernel (Yfun W H n S.s hm1.prev B) B e'.1
            (Lib.Graphs.AX (F := F) S.s (Lib.Misc.Ahat S U) e'.1 X)) v| ≤
        (S.s * Kψ * ΔS + S.s * Kψ * (CO * F.βs m ^ (-uO)) +
            CT * S.s ^ (n + 1) * (1 + 2 * Lib.Misc.L7 S) ^ (n + 2)) +
          S.s * Kψ * ‖lieGrad (SmoothEnergy.gap F m hm1.prev) (Lib.Graphs.UX U e'.1 X) e'.1‖ := by
  have hs := Lib.Graphs.s_pos S
  have h7 := Lib.Graphs.L7_pos S hL
  set U' := expField (S.s • Lib.Misc.Ahat S U) with hU'
  set Λ := Lam W S H U (Lib.Misc.Ahat S U) e'.1 B with hΛ
  have hS : IsCk 6 (F.S m hm1.prev) Finset.univ := isCk_S F m hm1.prev
  have hSS : IsCk 6 (fun V => F.S m hm1.prev V - F.Sbar m hm1.prev V) Finset.univ :=
    isCk_sub (isCk_S F m hm1.prev) (isCk_Sbar F m hm1.prev)
  have hle : (1 : WithTop ℕ∞) ≤ 6 := by norm_num
  have hpair : ∀ X : Lie N, ‖X‖ ≤ 3 * (S.s * Lib.Misc.L7 S) →
      ‖((Lib.Graphs.AX (F := F) S.s (Lib.Misc.Ahat S U) e'.1 X, B) : Lib.Taylor.EF N (F.side m) (F.side (m + 1)))‖ ≤ 3 * Lib.Misc.L7 S :=
    fun X hX => norm_prod_le_iff.2 ⟨norm_AX_le S hχ hL U hK (by norm_num) hX, by linarith⟩
  rw [hΛ, lam_eq_slices]
  refine ⟨fun X hX => ?_, fun X hX v hv => ?_⟩
  · rw [mem_ball_zero_iff] at hX
    have hXr : ‖X‖ < r := by linarith
    have hY : ContDiffAt ℝ 1 (fun X' => torusYs K W H S.s (Lib.Graphs.AX (F := F) S.s (Lib.Misc.Ahat S U) e'.1 X') B) X := by
      have h1 := hYc _ (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hpair X hX.le) hs.le) h3Y)
      exact h1.comp X ((Lib.Graphs.contDiff_AX S.s (Lib.Misc.Ahat S U) e'.1).prodMk contDiff_const).contDiffAt
    have hRc : ContDiffAt ℝ 1 (fun X' => remainderR F m hm1.prev W (Lib.Graphs.AX (F := F) S.s (Lib.Misc.Ahat S U) e'.1 X')) X :=
      hRs.contDiffAt.comp X (Lib.Graphs.contDiff_AX S.s (Lib.Misc.Ahat S U) e'.1).contDiffAt
    have hg := contDiffAt_sliceF hr.three U e'.1 hXr (Lib.Taylor.contDiffAt_mslice_of_isCk hle hgap _ _)
    have hSa := contDiffAt_sliceF hr.three U e'.1 hXr (Lib.Taylor.contDiffAt_mslice_of_isCk hle hS _ _)
    have hSb := contDiffAt_sliceF hr.three U' e'.1 hXr (Lib.Taylor.contDiffAt_mslice_of_isCk hle hS _ _)
    have hSc := contDiffAt_sliceF hr.three U' e'.1 hXr (Lib.Taylor.contDiffAt_mslice_of_isCk hle hSS _ _)
    exact (((hg.neg.sub (hSa.sub hSb)).sub hSc).sub hRc).sub hY
  · have hXr : ‖X‖ < r := by nlinarith [mul_pos hs h7]
    have hX2 : ‖X‖ ≤ 2 * (S.s * Lib.Misc.L7 S) := hX.le
    set AXX := Lib.Graphs.AX (F := F) S.s (Lib.Misc.Ahat S U) e'.1 X with hAXX
    have hP2 : ‖((AXX, B) : Lib.Taylor.EF N (F.side m) (F.side (m + 1)))‖ ≤ 2 * Lib.Misc.L7 S :=
      norm_prod_le_iff.2 ⟨norm_AX_le S hχ hL U hK le_rfl hX2, by linarith⟩
    have hsm : S.s * ‖((AXX, B) : Lib.Taylor.EF N (F.side m) (F.side (m + 1)))‖ < rY :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) hs.le) h3Y
    obtain ⟨DY, hDY, LY, hLY, hTb⟩ := hT e'.1 AXX B hsm
    set LRm := fderiv ℝ (fun Y => remainderR F m hm1.prev W (AXX + atLink e'.1 Y)) 0 with hLRm
    have hRd : HasFDerivAt (fun Y => remainderR F m hm1.prev W (AXX + atLink e'.1 Y)) LRm 0 :=
      ((hRs.comp (Lib.Taylor.contDiff_add_atLink AXX e'.1)).differentiable one_ne_zero 0).hasFDerivAt
    have dm : ∀ {G : F.Fine m → ℝ}, IsCk 6 G Finset.univ → ∀ U₀ : F.Fine m,
        DifferentiableAt ℝ (Lib.Taylor.mslice G (Function.update U₀ e'.1 (expSU X)) e'.1) 0 :=
      fun hG U₀ => (Lib.Taylor.contDiffAt_mslice_of_isCk hle hG _ _).differentiableAt one_ne_zero
    have h1 := hasFDerivAt_sliceF hr U e'.1 hXr (dm hgap U)
    have h2a := hasFDerivAt_sliceF hr U e'.1 hXr (dm hS U)
    have h2b := hasFDerivAt_sliceF hr U' e'.1 hXr (dm hS U')
    have h3 := hasFDerivAt_sliceF hr U' e'.1 hXr (dm hSS U')
    have h4 := hasFDerivAt_comp_AX (F := F) (A₀ := Lib.Misc.Ahat S U) (e' := e'.1) (s := S.s) X
      (G := remainderR F m hm1.prev W) hRd
    have h5 := hasFDerivAt_comp_AX (F := F) (A₀ := Lib.Misc.Ahat S U) (e' := e'.1) (s := S.s) X
      (G := fun A => torusYs K W H S.s A B) hDY
    have hall := (((h1.neg.sub (h2a.sub h2b)).sub h3).sub h4).sub h5
    erw [hall.fderiv]
    have hYd : HasFDerivAt (fun Y => Yfun W H n S.s hm1.prev B (AXX + atLink e'.1 Y))
        (∑ j ∈ Finset.Icc 1 n, S.s ^ j • LY j + LRm) 0 :=
      (HasFDerivAt.fun_sum (u := Finset.Icc 1 n) fun j hj => (hLY j (Finset.mem_Icc.1 hj).2).const_mul (S.s ^ j)).fun_add hRd
    have hin : inner ℝ (Ptil (F := F) (W 0).kernel (Yfun W H n S.s hm1.prev B) B e'.1 AXX) v =
        LY 0 v + (∑ j ∈ Finset.Icc 1 n, S.s ^ j * LY j v + LRm v) := by
      unfold Ptil
      rw [inner_add_left, inner_coordGrad, hYd.fderiv, ← Lib.Taylor.LY0_eq hD K W H AXX B
        (Lib.Graphs.AX_bounds S hN hc hχ hL U hU e' hK hX2).1 e'.2 (hLY 0 (Nat.zero_le _)) v]
      simp only [add_apply, sum_apply,
        smul_apply, smul_eq_mul]
    rw [hin]
    have hsplit := Lib.Series.sum_range_Icc (fun j => S.s ^ j * LY j v) n
    simp only [pow_zero, one_mul] at hsplit
    set ψ' := fderiv ℝ (fun w => Lib.Taylor.psi N (X, w)) 0 with hψ'
    set w := ψ' v with hw'
    have hw : ‖w‖ ≤ Kψ := (ψ'.le_opNorm v).trans (by nlinarith [(hr X hXr).2.1, norm_nonneg ψ'])
    have hagree : ∀ f, ldist e'.1 f < R →
        Function.update U e'.1 (expSU X) f = Function.update U' e'.1 (expSU X) f := fun f hf => by
      rw [hU', ← expField_AX]
      exact (Lib.Graphs.exp_AX_eq S hc hχ hL hbig U e'.1 hK (hR f hf) X).symm
    have e1 : |S.s * fderiv ℝ (Lib.Taylor.mslice (SmoothEnergy.gap F m hm1.prev)
        (Function.update U e'.1 (expSU X)) e'.1) 0 w| ≤
        S.s * Kψ * ‖lieGrad (SmoothEnergy.gap F m hm1.prev) (Lib.Graphs.UX U e'.1 X) e'.1‖ := by
      have h := (fderiv ℝ (Lib.Taylor.mslice (SmoothEnergy.gap F m hm1.prev)
        (Function.update U e'.1 (expSU X)) e'.1) 0).le_opNorm w
      rw [Real.norm_eq_abs, ← Lib.Taylor.norm_lieGrad_eq] at h
      rw [abs_mul, abs_of_pos hs, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((h.trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))).trans_eq
        (mul_comm _ _)) hs.le
    have e2 : |S.s * (fderiv ℝ (Lib.Taylor.mslice (F.S m hm1.prev) (Function.update U e'.1 (expSU X)) e'.1) 0 w -
        fderiv ℝ (Lib.Taylor.mslice (F.S m hm1.prev) (Function.update U' e'.1 (expSU X)) e'.1) 0 w)| ≤
        S.s * Kψ * ΔS := by
      have h := (hΔ _ _ e'.1 hagree w).trans (mul_le_mul_of_nonneg_left hw hΔ0)
      rw [abs_mul, abs_of_pos hs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.trans_eq (mul_comm _ _)) hs.le
    have e3 : |S.s * fderiv ℝ (Lib.Taylor.mslice (fun V => F.S m hm1.prev V - F.Sbar m hm1.prev V)
        (Function.update U' e'.1 (expSU X)) e'.1) 0 w| ≤ S.s * Kψ * (CO * F.βs m ^ (-uO)) := by
      have hO' := hO (Function.update U' e'.1 (expSU X)) e'.1
      have h := (ContinuousLinearMap.le_opNorm _ w).trans
        (mul_le_mul hO' hw (norm_nonneg _) (le_trans (by positivity) hO'))
      rw [Real.norm_eq_abs] at h
      rw [abs_mul, abs_of_pos hs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.trans_eq (mul_comm _ _)) hs.le
    have e4 : |DY v - ∑ j ∈ Finset.range (n + 1), S.s ^ j * LY j v| ≤
        CT * S.s ^ (n + 1) * (1 + 2 * Lib.Misc.L7 S) ^ (n + 2) := by
      have hp : (1 + ‖((AXX, B) : Lib.Taylor.EF N (F.side m) (F.side (m + 1)))‖) ^ (n + 2) ≤
          (1 + 2 * Lib.Misc.L7 S) ^ (n + 2) := pow_le_pow_left₀ (by positivity) (by linarith) _
      have hc0 : 0 ≤ CT * S.s ^ (n + 1) := by positivity
      exact (hTb v).trans (le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hp hc0) hv (norm_nonneg _)
        (by positivity)) (le_of_eq (mul_one _)))
    simp only [sub_apply, neg_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, smul_apply, smul_eq_mul]
    rw [hsplit] at e4
    have key : ∀ a b₁ b₂ c₀ l d : ℝ, S.s * (-a - (b₁ - b₂) - c₀ - S.s⁻¹ * l - S.s⁻¹ * d) +
        (LY 0 v + (∑ j ∈ Finset.Icc 1 n, S.s ^ j * LY j v + l)) =
        -(S.s * a) - S.s * (b₁ - b₂) - S.s * c₀ -
          (d - (LY 0 v + ∑ j ∈ Finset.Icc 1 n, S.s ^ j * LY j v)) := by
      intro a b₁ b₂ c₀ l d
      field_simp
      ring
    rw [key]
    have := abs_le.1 e1
    have := abs_le.1 e2
    have := abs_le.1 e3
    have := abs_le.1 e4
    exact abs_le.2 ⟨by linarith, by linarith⟩

end YMFlow.M2.Proofs.BypartsP
