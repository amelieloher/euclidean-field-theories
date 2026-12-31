module

public import YMFlow.M2.Proofs.BypartsP.SetDelta
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Graphs.Graphs03
import YMFlow.Lib.Graphs.Graphs05
import YMFlow.Lib.Graphs.Graphs06
import YMFlow.Lib.Laplace.Laplace01
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.LatticeSym.LatticeSym03
public import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.OneStep.OneStep06
import YMFlow.Lib.Resolvent.Resolvent01
public import YMFlow.Lib.Taylor.Taylor01
import YMFlow.Lib.Taylor.Taylor03
import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Taylor.Taylor16

/-!
# BypartsP, helper: the bound for one setting

For one setting with `β = β_m` large in the explicit sense of the hypotheses (`ℓ = log β ≥ 2`,
`2ℓ^{2D+7} < s⁻¹`, `3sℓ^{2D+7}` below the radii, `4R₀ + 8ℓ⁵ + 10 ≤ ℓ⁶`):
`‖lhs‖_{p,𝒰} ≤ Fb Q(β)` with
`Q = G_S (C_χ x_A + η + s K_ψ x_B) + G_T e^{-c_Fℓ⁵/2}(P_m + 1)`: the near links (`|e - e'| ≤ ℓ⁵`) by
`near_link` and `GI_major`, the far links by `enorm_avg_far` and `norm_Ptil_le`, the means by Statement
x.jensen, and `Σ|Γ|` by the decay of `Γ`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BypartsP

open YMFlow Metric Matrix MeasureTheory
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}

/-- `η` as a function of `β`. -/
def etab (Kψ K₁ C1 cK CO CT D : ℝ) (n : ℕ) (β : ℝ) : ℝ :=
  β ^ (-(1 / 2 : ℝ)) * Kψ * DSb cK K₁ C1 β + β ^ (-(1 / 2 : ℝ)) * Kψ * (CO * β ^ (-((n : ℝ) / 2))) +
    CT * (β ^ (-(1 / 2 : ℝ))) ^ (n + 1) * (1 + 2 * Real.log β ^ (2 * D + 7)) ^ (n + 2)

/-- The final bound as a function of `β` (and of the values `x_A`, `η`, `x_B`, `P_m`). -/
def Qb (GS GT cF Cχ Kψ xA η xB Pm β : ℝ) : ℝ :=
  GS * (Cχ * xA + η + β ^ (-(1 / 2 : ℝ)) * Kψ * xB) +
    GT * (Real.exp (-(cF / 2 * Real.log β ^ 5)) * (Pm + 1))

theorem Pmb_nonneg {cM Col : ℝ} (hcM : 0 < cM) (hCol : 0 ≤ Col) (b : ℕ) (n : ℕ) {CY MR β : ℝ}
    (hCY : 0 ≤ CY) (hMR : 0 ≤ MR) (hL : 0 ≤ Real.log β) (D : ℝ) : 0 ≤ Pmb cM Col b D n CY MR β := by
  have h1 : 0 ≤ Real.log β ^ D := Real.rpow_nonneg hL _
  have h2 : 0 ≤ Real.log β ^ (2 * D + 7) := Real.rpow_nonneg hL _
  have h3 : 0 ≤ Lib.Laplace.cnt ((Real.log β ^ D + 1) * b) := cnt_nonneg (by positivity)
  have h4 : 0 ≤ Lib.Laplace.cnt (Real.log β ^ D) := cnt_nonneg h1
  unfold Pmb PmBb
  positivity

/-- **The bound for one setting.** -/
theorem bound_setting (hA : CondLaw.PartA N ε K) (hDc : CondLaw.PartD N ε K) (hD : DerivNorm.Stmt N)
    (hN : 0 < N) (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀)
    (hmul : ∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W)
    (hinv : ∀ V : SU N, absSU V⁻¹ = absSU V) (habs : ∀ A : Lie N, absSU (expSU A) ≤ ‖A‖)
    (S : EventSetting F m hm1 c₁ χ₀ D) (H : HaarChart N)
    {Cχ : ℝ} (hCχ : 0 ≤ Cχ) (hcut : ∀ a, 0 < a → Lib.Graphs.CutData (N := N) χ₀ Cχ a)
    {r Kψ : ℝ} (hr : SliceRad N r Kψ) (hKψ : 0 ≤ Kψ)
    (W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj) {u : ℝ} (hu : 1 / 2 ≤ u)
    {CR : ℝ → ℝ → ℝ} (hDat : DataOfOrderWith K q W u CR) (hPer : Remainder.Periodisation N ε K)
    (hcp : 0 < c) (n : ℕ)
    {rY CT : ℝ} (hT : TaylorProp (K := K) (W F m hm1.prev) H (F.side m) (F.side (m + 1)) n S.s rY CT)
    (hCT : 0 ≤ CT)
    (hYc : ∀ P : Lib.Taylor.EF N (F.side m) (F.side (m + 1)), S.s * ‖P‖ < rY →
      ContDiffAt ℝ 1 (fun Q : Lib.Taylor.EF N (F.side m) (F.side (m + 1)) =>
        torusYs K (W F m hm1.prev) H S.s Q.1 Q.2) P)
    (hgap : IsCk 6 (SmoothEnergy.gap F m hm1.prev) Finset.univ)
    {CO : ℝ} (hCO : 0 ≤ CO) (hO : ∀ (U : F.Fine m) e, ‖fderiv ℝ (Lib.Taylor.mslice (fun V => F.S m hm1.prev V -
      F.Sbar m hm1.prev V) U e) 0‖ ≤ CO * F.βs m ^ (-((n : ℝ) / 2)))
    {K₁ : ℝ} (hK₁ : 0 ≤ K₁)
    (htail : ∀ (Cj : ℕ → ℝ) (W : LocalTerms N K.c Cj) (R : ℕ),
      ∑' X : Finset (Link ℤ), (if R ≤ dOrigin X then (X.card : ℝ) else 0) * (cNorm (W.a X) X 1).toReal ≤
        K₁ * (ENNReal.ofReal (Cj 1)).toReal * Real.exp (-(K.c / 2 * R)))
    (hH : GaugeInv (F.energyAt m hm1.prev))
    (hPD : (stepMatT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel).PosDef) {cM : ℝ}
    (hcM0 : 0 < cM) (hcM : ∀ y, cM * (y ⬝ᵥ y) ≤
      y ⬝ᵥ ((stepMatT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)⁻¹ *ᵥ y))
    {Col : ℝ} (hCol0 : 0 ≤ Col) (hCol : ∀ f, ∑ e'' : FreeT K.b (F.side m),
      |jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel e''.1 f| ≤ Col)
    {cF CF : ℝ} (hcF : 0 < cF)
    (hΓ : ∀ e e', |gammaT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel e e'| ≤
      CF * Real.exp (-(cF * ldist e e')))
    {CY : ℝ} (hCY0 : 0 ≤ CY)
    (hCY : ∀ (e' : Link (Torus (F.side m))) (A : Field (Torus (F.side m)) (Lie N))
      (B : Field (Torus (F.side (m + 1))) (Lie N)) (j : ℕ), j ≤ n → ∀ L : Lie N →L[ℝ] ℝ,
      HasFDerivAt (fun X => torusYj K (W F m hm1.prev) H j (A + atLink e' X) B) L 0 →
      ∀ Z, |L Z| ≤ CY * (1 + ‖((A, B) : Lib.Taylor.EF N (F.side m) (F.side (m + 1)))‖) ^ (n + 2) * ‖Z‖)
    {p : ℝ} (hp : 1 ≤ p)
    (hJA : (∫⁻ V in S.𝒰, Xbad S V ^ p ∂(F.law (m + 1) hm1)) / F.law (m + 1) hm1 S.𝒰 ≤
      ENNReal.ofReal (Real.exp (Real.log (F.βs m) ^ D - Real.log (F.βs m) ^ (D + 1))))
    {CJ : ℝ} (hJB : ∀ e, (∫⁻ V in S.𝒰, Xgr F m hm1 e V ^ p ∂(F.law (m + 1) hm1)) /
      F.law (m + 1) hm1 S.𝒰 ≤
        ENNReal.ofReal (CJ * Real.exp (Real.log (F.βs m) ^ D - Real.log (F.βs m) ^ (D + 1))))
    (hL2 : 2 ≤ Real.log (F.βs m)) (hbig : 2 * Lib.Misc.L7 S < S.s⁻¹) (hrH : 3 * (S.s * Lib.Misc.L7 S) < H.r)
    (hrc : 3 * (S.s * Lib.Misc.L7 S) < c₁) (hδ : 4 * (3 * (S.s * Lib.Misc.L7 S)) ≤ K.δ₀) (h3r : 3 * (S.s * Lib.Misc.L7 S) ≤ r)
    (h3Y : S.s * (3 * Lib.Misc.L7 S) < rY)
    (hR6 : 4 * (K.R₀ : ℝ) + 8 * Real.log (F.βs m) ^ 5 + 10 ≤ Real.log (F.βs m) ^ 6)
    (f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ) {Fb : ℝ}
    (hf : Byparts.FunHyp S f Fb) (e : FreeT K.b (F.side m))
    (he : (pdist e.1.1 (coarsePt (F.side_succ hm1) S.o) : ℝ) ≤ Real.log (F.βs m) ^ 5) :
    normPU (F.law (m + 1) hm1) S.𝒰 p (fun V => ‖S.avg (fun A B => f A B • (A e.1 -
        applyJT (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel) B e.1)) V -
      ∑ e' : FreeT K.b (F.side m),
        gammaT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel e.1 e'.1 •
        S.avg (fun A B => coordGrad (fun A' => f A' B) A e'.1 -
          f A B • coordGrad (Yfun (W F m hm1.prev) H n S.s hm1.prev B) A e'.1) V‖) ≤
      ENNReal.ofReal (Fb * Qb (|CF| * (4 * Lib.Graphs.B1 (cF / 4) ^ 4)) (|CF| * (4 * Lib.Graphs.B1 (cF / 2 / 4) ^ 4)) cF Cχ Kψ
        (Real.exp (Real.log (F.βs m) ^ D - Real.log (F.βs m) ^ (D + 1)) ^ (1 / p))
        (etab Kψ K₁ (ENNReal.ofReal (K.Cj 1)).toReal K.c CO CT D n (F.βs m))
        ((|CJ| * Real.exp (Real.log (F.βs m) ^ D - Real.log (F.βs m) ^ (D + 1))) ^ (1 / p))
        (Pmb cM Col K.b D n CY (Fintype.card (LieIdx N) * max (CR (2 * D + 8) (1 / 2)) 0) (F.βs m))
        (F.βs m)) := by
  classical
  have hL : 0 < Real.log (F.βs m) := by linarith
  have hL1 : 1 ≤ Real.log (F.βs m) := by linarith
  have hs := Lib.Graphs.s_pos S
  have h7 := Lib.Graphs.L7_pos S hL
  have hFb : 0 ≤ Fb := hf.2.2.1
  have hb3 := K.three_le_b
  set ℓ := Real.log (F.βs m) with hℓ
  have hp0 : 0 < p := by linarith
  have hRs : ContDiff ℝ 1 (remainderR F m hm1.prev (W F m hm1.prev)) :=
    (Lib.Taylor.contDiff_of_smoothSlices (hPer q c Cj F m hm1.prev (W F m hm1.prev) 0).1).of_le (by norm_num)
  have hGc : Continuous fun U => F.energyAt m hm1.prev U - F.S m hm1.prev U :=
    Lib.Taylor.continuous_of_isCk hN hc hgap
  have hBn : ∀ V e, ‖S.Bfld V e‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7) := fun V e =>
    (norm_le_pi_norm (S.Bfld V) e).trans ((norm_Bfld_le S hL1 V).trans (by unfold Lib.Misc.L7 at h7 ⊢; linarith))
  -- the radii
  set Rf : ℕ := ⌈2 * ℓ ^ 5⌉₊ with hRfdef
  have hl5 : 0 ≤ ℓ ^ 5 := by positivity
  have hRf : (Rf : ℝ) < 2 * ℓ ^ 5 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hRYlo := S.RY_lo
  have hRY : 2 * K.R₀ + Rf + 1 ≤ S.RY := by
    have : ((2 * K.R₀ + Rf + 1 : ℕ) : ℝ) ≤ S.RY := by
      push_cast
      have : (0 : ℝ) ≤ K.R₀ := Nat.cast_nonneg _
      linarith
    exact_mod_cast this
  set R : ℕ := S.RY - Rf - 1 with hRdef
  have hRR : R + Rf + 1 ≤ S.RY := by omega
  have hRreal : ℓ ^ 6 / 4 ≤ R := by
    have h1 : (R : ℝ) + Rf + 1 = S.RY := by exact_mod_cast (by omega : R + Rf + 1 = S.RY)
    have : (0 : ℝ) ≤ K.R₀ := Nat.cast_nonneg _
    linarith
  set ΔS := DSb K.c K₁ (ENNReal.ofReal (K.Cj 1)).toReal (F.βs m)
  have hΔ0 : 0 ≤ ΔS := DSb_nonneg K.c_pos hK₁ ENNReal.toReal_nonneg (by linarith [Lib.Misc.three_le_beta hm1.prev])
  have hΔ := S_diff_le' F m hm1.prev hK₁ htail hL1 R hRreal
  set η := etab Kψ K₁ (ENNReal.ofReal (K.Cj 1)).toReal K.c CO CT D n (F.βs m)
  have hη : 0 ≤ η := by
    have : 0 ≤ F.βs m ^ (-((n : ℝ) / 2)) := Real.rpow_nonneg (by linarith [Lib.Misc.three_le_beta hm1.prev]) _
    have : 0 ≤ F.βs m ^ (-(1 / 2 : ℝ)) := hs.le
    unfold η etab
    positivity
  set Pm := Pmb cM Col K.b D n CY (Fintype.card (LieIdx N) * max (CR (2 * D + 8) (1 / 2)) 0) (F.βs m)
  have hPm : 0 ≤ Pm := Pmb_nonneg hcM0 hCol0 K.b n hCY0 (by positivity) hL.le D
  set T := Finset.univ.filter fun e' : FreeT K.b (F.side m) => (ldist e.1 e'.1 : ℝ) ≤ ℓ ^ 5
  set xA := Real.exp (ℓ ^ D - ℓ ^ (D + 1)) ^ (1 / p)
  set xB := (|CJ| * Real.exp (ℓ ^ D - ℓ ^ (D + 1))) ^ (1 / p)
  have hxA : 0 ≤ xA := Real.rpow_nonneg (Real.exp_pos _).le _
  have hxB : 0 ≤ xB := Real.rpow_nonneg (by positivity) _
  have hb := normPU_le hA hDc hN hc hχ hL hGc S hp (W F m hm1.prev 0).kernel hPD f hf
    (fun B => Yfun (W F m hm1.prev) H n S.s hm1.prev B)
    (fun B => contDiff_Yfun hcp (W F m hm1.prev) H n S.s hm1 hRs B) e T
    (a := Fb * Cχ) (b := Fb * η) (d := Fb * S.s * Kψ) (cF := Fb * (Pm + 1)) (xA := xA) (xB := xB)
    (by positivity) (by positivity) (by positivity) (by positivity) hxA hxB ?_ ?_
    (Lib.Resolvent.Qp_le_of_pow hp0 (Real.exp_pos _).le hJA)
    (fun e' => Lib.Resolvent.Qp_le_of_pow hp0 (by positivity) ((hJB e'.1).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le))))
  · refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
    have hS1 := Lib.Graphs.sum_T_gamma_le _ hcF hΓ e.1 T
    have hS2 := Lib.Graphs.sum_Tc_gamma_le (b := K.b) _ hcF hΓ e.1 (ℓ ^ 5)
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hq : 0 ≤ Cχ * xA + η + S.s * Kψ * xB := by positivity
    unfold Qb
    calc (∑ i ∈ T, |gammaT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel e.1 i.1|) *
          (Fb * Cχ * xA + Fb * η + Fb * S.s * Kψ * xB) +
        (∑ i ∈ Tᶜ, |gammaT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel e.1 i.1|) *
          (Fb * (Pm + 1))
        = Fb * ((∑ i ∈ T, |gammaT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel e.1
            i.1|) * (Cχ * xA + η + S.s * Kψ * xB) +
          (∑ i ∈ Tᶜ, |gammaT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel e.1 i.1|) *
            (Pm + 1)) := by ring
      _ ≤ Fb * (|CF| * (4 * Lib.Graphs.B1 (cF / 4) ^ 4) * (Cχ * xA + η + S.s * Kψ * xB) +
          |CF| * (Real.exp (-(cF / 2 * ℓ ^ 5)) * (4 * Lib.Graphs.B1 (cF / 2 / 4) ^ 4)) * (Pm + 1)) := by
          gcongr
      _ = _ := by unfold EventSetting.s; ring
  · -- the near links
    intro V hV e' he'
    have he'5 : (ldist e.1 e'.1 : ℝ) ≤ ℓ ^ 5 := (Finset.mem_filter.1 he').2
    have he'R : pdist e'.1.1 (coarsePt (F.side_succ hm1) S.o) ≤ Rf := by
      have h1 := Lib.LatticeSym.pdist_triangle_Realise e'.1.1 e.1.1 (coarsePt (F.side_succ hm1) S.o)
      have h2 : pdist e'.1.1 e.1.1 = ldist e.1 e'.1 := Lib.LatticeSym.pdist_comm _ _
      have h3 : (pdist e'.1.1 (coarsePt (F.side_succ hm1) S.o) : ℝ) ≤ Rf := by
        have h4 : ((pdist e'.1.1 (coarsePt (F.side_succ hm1) S.o) : ℕ) : ℝ) ≤
            (pdist e'.1.1 e.1.1 : ℝ) + (pdist e.1.1 (coarsePt (F.side_succ hm1) S.o) : ℝ) := by
          exact_mod_cast h1
        rw [h2] at h4
        exact h4.trans ((by linarith : (ldist e.1 e'.1 : ℝ) + _ ≤ 2 * ℓ ^ 5).trans (Nat.le_ceil _))
      exact_mod_cast h3
    have hcells : LinkOfCellsT (F.side_succ hm1) S.o S.RY e'.1 :=
      Lib.OneStep.linkOfCells_of_pdist (F.side_succ hm1) (by omega) S.o (R₀ := Rf) (by omega) e'.1
        (he'R.trans (Nat.le_mul_of_pos_right _ (by omega)))
    have hgb : ∀ A, (∀ e, inTreeT K.b e → A e = 0) → (∀ e, ‖A e‖ ≤ 2 * Lib.Misc.L7 S) →
        |Lib.Misc.fz K.b f (S.Bfld V) A| ≤ Fb := fun A hA0 hAn => by
      have := (hf.2.2.2 A (S.Bfld V) hA0 hAn (hBn V)).1
      unfold Lib.Misc.fz
      rwa [Lib.Graphs.zeroTree_eq_self hA0]
    refine (near_link hA hDc hD hN hc hχ hmul hinv habs S hL1 hbig H hrH hrc hδ hCχ
      (hcut _ (by positivity)) (W F m hm1.prev) hcp n hr hKψ h3r hT hCT hYc h3Y hgap hRs hCO hO R hΔ0
      hΔ V hV (hf.2.1 (S.Bfld V)) hgb e' he'R hRY hRR).trans (lintegral_mono fun pp => ?_)
    exact GI_major S hχ hFb hCχ hη hKψ hH V hV e'.1 hcells pp.1
  · -- the far links
    intro V hV e' _
    refine enorm_avg_far S hA hDc hχ hL V (fun A hA0 hAn => hf.2.2.2 A _ hA0 hAn (hBn V)) _ e' hPm
      fun U hU h0 => ?_
    exact norm_Ptil_le S hN hc hχ hL2 W hu hDat hPer hcp H n hPD hcM0 hcM hCol0 hCol hCY0 hCY V e' U hU h0

end YMFlow.M2.Proofs.BypartsP
