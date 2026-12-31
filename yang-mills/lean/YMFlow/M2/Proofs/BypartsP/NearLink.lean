module

public import YMFlow.M2.Proofs.BypartsP.LamB
public import YMFlow.Lib.Graphs.Graphs03
public import YMFlow.Lib.Graphs.Graphs05
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.LatticeSym.LatticeSym03
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.OneStep.OneStep06
public import YMFlow.Lib.Taylor.Taylor01
import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Taylor.Taylor16

/-!
# BypartsP, helper: the conditional bound at one near link

For a free link `e'` near the centre, `|⟨Ψ_{e'}⟩(V)| ≤ ⟨G_{e'}⟩(V)` with the majorant `GI` of the gap
`H - S`: the resampling of `U_{e'}` (`cond_link`), the slice integration by parts (`haar_slice`), the
weight on the slice (`weight_hyp`) and the bound on the logarithm of the weight (`lam_deriv`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BypartsP

open YMFlow Metric MeasureTheory

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}

/-- `|B(V)_e| ≤ ℓ^D ≤ ℓ^{2D+7}`. -/
theorem norm_Bfld_le (S : EventSetting F m hm1 c₁ χ₀ D) (hL1 : 1 ≤ Real.log (F.βs m))
    (V : F.Coarse m) : ‖S.Bfld V‖ ≤ Lib.Misc.L7 S := by
  have hs := Lib.Graphs.s_pos S
  have hD := S.six_le_D
  have hLD : Real.log (F.βs m) ^ D ≤ Lib.Misc.L7 S :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have h0 : 0 ≤ Lib.Misc.L7 S := (Lib.Graphs.L7_pos S (by linarith)).le
  refine pi_norm_le_iff_of_nonneg h0 |>.2 fun e => ?_
  unfold EventSetting.Bfld
  split_ifs with h
  · have h1 := (S.event V h.1 e h.2).2
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs, inv_mul_le_iff₀ hs]
    refine h1.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hLD hs.le))
    rfl
  · simpa using h0

/-- Links at distance `< R` from a link within `Rf` of the centre are links of the cells. -/
theorem cells_of_ldist (S : EventSetting F m hm1 c₁ χ₀ D) {e' : Link (Torus (F.side m))} {Rf R : ℕ}
    (he' : pdist e'.1 (coarsePt (F.side_succ hm1) S.o) ≤ Rf) (hR : R + Rf + 1 ≤ S.RY)
    (f : Link (Torus (F.side m))) (hf : ldist e' f < R) :
    LinkOfCellsT (F.side_succ hm1) S.o S.RY f := by
  have hb := K.three_le_b
  refine Lib.OneStep.linkOfCells_of_pdist (F.side_succ hm1) (by omega) S.o (R₀ := R + Rf) hR f ?_
  have h1 := Lib.LatticeSym.pdist_triangle_Realise f.1 e'.1 (coarsePt (F.side_succ hm1) S.o)
  have h2 : pdist f.1 e'.1 = ldist e' f := Lib.LatticeSym.pdist_comm _ _
  have h3 : R + Rf ≤ (R + Rf) * K.b := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem near_link (hA : CondLaw.PartA N ε K) (hDc : CondLaw.PartD N ε K) (hD : DerivNorm.Stmt N)
    (hN : 0 < N) (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀)
    (hmul : ∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W)
    (hinv : ∀ V : SU N, absSU V⁻¹ = absSU V) (habs : ∀ A : Lie N, absSU (expSU A) ≤ ‖A‖)
    (S : EventSetting F m hm1 c₁ χ₀ D)
    (hL1 : 1 ≤ Real.log (F.βs m)) (hbig : 2 * Lib.Misc.L7 S < S.s⁻¹) (H : HaarChart N)
    (hrH : 3 * (S.s * Lib.Misc.L7 S) < H.r) (hrc : 3 * (S.s * Lib.Misc.L7 S) < c₁) (hδ : 4 * (3 * (S.s * Lib.Misc.L7 S)) ≤ K.δ₀)
    {Cχ : ℝ} (hCχ : 0 ≤ Cχ) (hcut : Lib.Graphs.CutData (N := N) χ₀ Cχ (S.s * Lib.Misc.L7 S))
    (W : Fin (q + 1) → LocalAction N c Cj) (hcp : 0 < c) (n : ℕ)
    {r Kψ : ℝ} (hr : SliceRad N r Kψ) (hKψ : 0 ≤ Kψ) (h3r : 3 * (S.s * Lib.Misc.L7 S) ≤ r)
    {rY CT : ℝ} (hT : TaylorProp (K := K) W H (F.side m) (F.side (m + 1)) n S.s rY CT) (hCT : 0 ≤ CT)
    (hYc : ∀ P : Lib.Taylor.EF N (F.side m) (F.side (m + 1)), S.s * ‖P‖ < rY →
      ContDiffAt ℝ 1 (fun Q : Lib.Taylor.EF N (F.side m) (F.side (m + 1)) => torusYs K W H S.s Q.1 Q.2) P)
    (h3Y : S.s * (3 * Lib.Misc.L7 S) < rY)
    (hgap : IsCk 6 (SmoothEnergy.gap F m hm1.prev) Finset.univ)
    (hRs : ContDiff ℝ 1 (remainderR F m hm1.prev W))
    {CO uO : ℝ} (hCO : 0 ≤ CO) (hO : ∀ (U : F.Fine m) e, ‖fderiv ℝ (Lib.Taylor.mslice (fun V => F.S m hm1.prev V -
      F.Sbar m hm1.prev V) U e) 0‖ ≤ CO * F.βs m ^ (-uO))
    (R : ℕ) {ΔS : ℝ} (hΔ0 : 0 ≤ ΔS) (hΔ : ∀ (U V : F.Fine m) e, (∀ f, ldist e f < R → U f = V f) →
      ∀ Y, |fderiv ℝ (Lib.Taylor.mslice (F.S m hm1.prev) U e) 0 Y - fderiv ℝ (Lib.Taylor.mslice (F.S m hm1.prev) V e) 0 Y| ≤
        ΔS * ‖Y‖)
    (V : F.Coarse m) (hV : V ∈ S.𝒰)
    {g : Field (Torus (F.side m)) (Lie N) → ℝ} (hg : ContDiff ℝ 1 g) {Fb : ℝ}
    (hgb : ∀ A, (∀ e, inTreeT K.b e → A e = 0) → (∀ e, ‖A e‖ ≤ 2 * Lib.Misc.L7 S) → |g A| ≤ Fb)
    (e' : FreeT K.b (F.side m)) {Rf : ℕ}
    (he' : pdist e'.1.1 (coarsePt (F.side_succ hm1) S.o) ≤ Rf)
    (hRY : 2 * K.R₀ + Rf + 1 ≤ S.RY) (hRR : R + Rf + 1 ≤ S.RY) :
    ‖∫ p, PsiL S g (Ptil (F := F) (W 0).kernel (Yfun W H n S.s hm1.prev (S.Bfld V)) (S.Bfld V) e'.1)
        e'.1 (Lib.Misc.Uprime S V p.1) ∂(F.condLaw m hm1 V)‖ₑ ≤
      ∫⁻ p, ENNReal.ofReal (Lib.Graphs.GI S (SmoothEnergy.gap F m hm1.prev) e'.1 Fb Cχ
        (S.s * Kψ * ΔS + S.s * Kψ * (CO * F.βs m ^ (-uO)) +
          CT * S.s ^ (n + 1) * (1 + 2 * Lib.Misc.L7 S) ^ (n + 2)) Kψ (Lib.Misc.Uprime S V p.1)) ∂(F.condLaw m hm1 V) := by
  have hL : 0 < Real.log (F.βs m) := by linarith
  have hs := Lib.Graphs.s_pos S
  have h7 := Lib.Graphs.L7_pos S hL
  have hL7 : 1 ≤ Lib.Misc.L7 S := Real.one_le_rpow hL1 (by linarith [S.six_le_D])
  have hb := K.three_le_b
  have hP := continuous_Ptil (F := F) (Kk := (W 0).kernel)
    (contDiff_Yfun hcp W H n S.s hm1 hRs (S.Bfld V)) (S.Bfld V) e'.1
  have hGc : Continuous (SmoothEnergy.gap F m hm1.prev) := Lib.Taylor.continuous_of_isCk hN hc hgap
  have hη : 0 ≤ S.s * Kψ * ΔS + S.s * Kψ * (CO * F.βs m ^ (-uO)) +
      CT * S.s ^ (n + 1) * (1 + 2 * Lib.Misc.L7 S) ^ (n + 2) := by
    have : 0 ≤ F.βs m ^ (-uO) := Real.rpow_nonneg (by linarith [Lib.Misc.three_le_beta hm1.prev]) _
    positivity
  have hcells : LinkOfCellsT (F.side_succ hm1) S.o S.RY e'.1 :=
    Lib.OneStep.linkOfCells_of_pdist (F.side_succ hm1) (by omega) S.o (R₀ := Rf) (by omega) e'.1
      (he'.trans (Nat.le_mul_of_pos_right _ (by omega)))
  have hB := norm_Bfld_le S hL1 V
  refine cond_link S hA hDc hc hχ hL V hg _ hP hGc e' Fb Cχ _ Kψ fun v hv U hU => ?_
  have hld := lam_deriv hD hN hc hχ S hL hbig W H n hr h3r hT hCT hYc h3Y hgap hRs hO R hΔ0 hΔ U hU e'
  exact haar_slice S hN hc habs hχ hL hbig H hrH hrc hL7 hCχ hcut V hg _ hP hgb hGc hη hKψ e' hcells v hv
    U hU (fun hK => weight_hyp S W hc hχ hmul hinv habs hL hbig H hrH hδ V hV U e' he' hRY hK)
    (fun hK => (hld hK (cells_of_ldist S he' hRR) (S.Bfld V) hB).1)
    (fun hK X hX => (hld hK (cells_of_ldist S he' hRR) (S.Bfld V) hB).2 X hX v hv)

end YMFlow.M2.Proofs.BypartsP
