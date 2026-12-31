module

public import YMFlow.M1.Proofs.Byparts.Core
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Graphs.Graphs03
import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.Laplace.Laplace01
public import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.Misc.Misc09

/-!
# Byparts, helper: the bound for one setting, assembled

`‖lhs‖_{1,𝒰} ≤ Fb (W₀ (Cχ x_A + η + s C_L x_B) + T_l (P + 1))` from `near_link` on the near links,
`enorm_avg_far` on the far links and `final_bound`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Byparts

open MeasureTheory Metric YMFlow Matrix
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

theorem norm_Bfld_le2 (hL1 : 1 ≤ Real.log (F.βs m)) (V : F.Coarse m)
    (f : Link (Torus (F.side (m + 1)))) : ‖S.Bfld V f‖ ≤ 2 * Lib.Misc.L7 S := by
  have hD0 : 0 ≤ D := by linarith [S.six_le_D]
  refine (Lib.Graphs.norm_Bfld_le S V f).trans ?_
  have h1 := Real.rpow_le_rpow_of_exponent_le hL1 (show D ≤ 2 * D + 7 by linarith)
  have h2 : 0 ≤ Lib.Misc.L7 S := (Real.rpow_pos_of_pos (by linarith) _).le
  unfold Lib.Misc.L7; unfold Lib.Misc.L7 at h2; linarith

theorem PmB_nonneg (hL : 0 < Real.log (F.βs m)) {c Col : ℝ} (hc : 0 < c) (hCol : 0 ≤ Col) :
    0 ≤ Lib.Laplace.PmB S c Col := by
  have h1 : 0 ≤ Lib.Misc.L7 S := (Lib.Graphs.L7_pos S hL).le
  have h2 : 0 ≤ Real.log (F.βs m) ^ D := (Real.rpow_pos_of_pos hL _).le
  unfold Lib.Laplace.PmB Lib.Laplace.cnt
  have h3 : ∀ r : ℝ, 0 ≤ Real.exp 1 * (4 * (2 + 8 * r) ^ 4) := fun r => by positivity
  exact mul_nonneg (inv_nonneg.2 hc.le) (add_nonneg (mul_nonneg (by linarith) (h3 _))
    (mul_nonneg hCol (mul_nonneg h2 (h3 _))))

theorem etaL_nonneg {CL M2 c' C' R' MB CT : ℝ} (hCL : 0 ≤ CL) (hM2 : 0 ≤ M2) (hCT : 0 ≤ CT) :
    0 ≤ etaL S CL M2 c' C' R' MB CT := by
  have hs := (Lib.Graphs.s_pos S).le
  unfold etaL
  have : 0 ≤ CT * S.s * (3 * Lib.Misc.L7 S) ^ 2 := mul_nonneg (mul_nonneg hCT hs) (sq_nonneg _)
  have : 0 ≤ S.s * CL * M2 := mul_nonneg (mul_nonneg hs hCL) hM2
  have := le_max_right (C' * F.βs m ^ C' * Real.exp (-(c' * R') / (1 + Real.log (F.βs m) ^ 2))) 0
  have := le_max_right MB 0
  linarith

theorem core_bound (hA : CondLaw.PartA N ε K) (hD : CondLaw.PartD N ε K) (hN : 0 < N)
    (hId : Jensen.Identity N ε K) (hE : Facts.Calc.ExpBoundsStmt N) (hc : LogRadius N c₁)
    (hmul : ∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W)
    (hinv : ∀ V : SU N, absSU V⁻¹ = absSU V) (habs : ∀ A : Lie N, absSU (expSU A) ≤ ‖A‖)
    (hlog : ∀ V : SU N, ∃ A : Lie N, expSU A = V) (hχ : CutoffSpec χ₀)
    (hL1 : 1 ≤ Real.log (F.βs m)) (hbig : 2 * Lib.Misc.L7 S < S.s⁻¹) (H : HaarChart N)
    (hr : 3 * (S.s * Lib.Misc.L7 S) < H.r) (hrc : 3 * (S.s * Lib.Misc.L7 S) < c₁)
    (hδ : 4 * (3 * (S.s * Lib.Misc.L7 S)) ≤ K.δ₀) {Cχ : ℝ} (hCχ : 0 ≤ Cχ)
    (hcut : Lib.Graphs.CutData (N := N) χ₀ Cχ (S.s * Lib.Misc.L7 S)) {CL : ℝ} (hCL0 : 0 ≤ CL)
    (hCL : ∀ X : Lie N, ContDiffAt ℝ 1 (Lib.Misc.logExp 1 X) 0 ∧ ‖fderiv ℝ (Lib.Misc.logExp 1 X) 0‖ ≤ CL)
    (hP : 1 ≤ m → IsCk 6 (F.Upsilon m hm1.prev) Finset.univ ∧
      IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (F.energyAt m hm1.prev) Finset.univ)
    (hH : GaugeInv (F.energyAt m hm1.prev)) {MG : ℝ}
    (hMG : ∀ U e, ‖lieGrad (F.Upsilon m hm1.prev) U e‖ ≤ MG)
    {M2 : ℝ} (hM20 : 0 ≤ M2) (hM2 : ∀ U (e : Link (Torus (F.side m))) (X : Lie N), ‖X‖ ≤ 1 →
      |mixedDeriv (fun U => F.S m hm1.prev U - F.Sbar m hm1.prev U) (fun _ : Fin 1 => atLink e X) U| ≤
        M2)
    {d : Decomp (Torus (F.side m)) N} (hTW : Data.TorusTermwise d (SbE F m hm1.prev S.s))
    {c' C' : ℝ} (hEF : EveryFieldAt c' C' (F.βs m) d) (hWt : SmoothSlices 6 (WtE F m hm1.prev S.s))
    {D' MB : ℝ} (hD' : 0 ≤ D') (hEb : SmoothSlices 6 (EbE F m hm1.prev S.s))
    (hMB : normD (EbE F m hm1.prev S.s) (F.βs m) D' ≤ ENNReal.ofReal MB)
    (hrD : 3 * Lib.Misc.L7 S ≤ Real.log (F.βs m) ^ D') {CT : ℝ} (hCT : 0 ≤ CT) (hT : TaylorAt S H CT)
    (hR6 : 4 * (K.R₀ : ℝ) + 4 * Real.log (F.βs m) ^ 5 + 5 ≤ Real.log (F.βs m) ^ 6)
    (hPD : (stepMatT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev)).PosDef) {cF CF : ℝ}
    (hcF : 0 < cF) (hcM : ∀ y, cF * (y ⬝ᵥ y) ≤
      y ⬝ᵥ ((stepMatT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev))⁻¹ *ᵥ y))
    {Col : ℝ} (hCol0 : 0 ≤ Col) (hCol : ∀ f, ∑ e'' : FreeT K.b (F.side m),
      |jmapT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) e''.1 f| ≤ Col)
    (hΓ : ∀ e e', |F.GammaL m hm1 e e'| ≤ CF * Real.exp (-(cF * ldist e e')))
    (hG : Continuous fun U => F.energyAt m hm1.prev U - F.S m hm1.prev U) {xA xB : ℝ}
    (hxA : 0 ≤ xA) (hxB : 0 ≤ xB)
    (hJA : S.mean1U (fun V => F.condAvgNN m hm1
      (fun q => S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (q.1, V)) V) ≤ ENNReal.ofReal xA)
    (hJB : ∀ e, S.mean1U (fun V => F.condAvgNN m hm1
      (fun q => ‖lieGrad (fun U => F.energyAt m hm1.prev U - F.S m hm1.prev U) q.1 e‖ₑ) V) ≤
        ENNReal.ofReal xB)
    (f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ) (Fb : ℝ)
    (hf : Byparts.FunHyp S f Fb) (e : FreeT K.b (F.side m))
    (he : (pdist e.1.1 (coarsePt (F.side_succ hm1) S.o) : ℝ) ≤ Real.log (F.βs m) ^ 5) :
    S.norm1U (Byparts.lhs S f e.1) ≤ ENNReal.ofReal (Fb * (|CF| * (4 * Lib.Graphs.B1 (cF / 4) ^ 4) *
      (Cχ * xA + etaL S CL M2 c' C' (Rp S) MB CT + S.s * CL * xB) +
      |CF| * (Real.exp (-(cF / 2 * Real.log (F.βs m) ^ 5)) * (4 * Lib.Graphs.B1 (cF / 2 / 4) ^ 4)) *
        (Lib.Laplace.PmB S cF Col + 1))) := by
  obtain ⟨-, hC1, hFb, hbd⟩ := hf
  have hL : 0 < Real.log (F.βs m) := by linarith
  have hB := norm_Bfld_le2 S hL1
  have hη := etaL_nonneg S (c' := c') (C' := C') (R' := Rp S) (MB := MB) hCL0 hM20 hCT
  have hR' := Rp_nonneg S hL1 hR6
  refine final_bound S hA hD hN hId hc hχ hL hPD hG f (fun V => hC1 (S.Bfld V)) e (Tn S e) hFb
    hCχ hη hCL0 hxA hxB (PmB_nonneg S hL hcF hCol0) hJA hJB (fun V hV e' he' => ?_)
    (fun V hV e' _ => ?_) (Lib.Graphs.sum_T_gamma_le _ hcF hΓ e.1 _) (Lib.Graphs.sum_Tc_gamma_le _ hcF hΓ e.1 _)
  · obtain ⟨hp, hc', hfar⟩ := near_props S hL1 hR6 e he e' he'
    exact near_link S hA hD hN hE hc hmul hinv habs hlog hχ hL1 hbig H hr hrc hδ hCχ hcut hCL0
      hCL hP hH hMG hM2 hTW hEF hWt hD' hEb hMB hrD hT hη hFb V hV (hC1 (S.Bfld V))
      (fun A hA hb => (hbd A (S.Bfld V) hA hb (hB V)).1) e' hc' hp (geom_nat S hL1 hR6).1 hR'
      hfar
  · exact enorm_avg_far S hA hD hχ hL V (fun A hA hb => hbd A (S.Bfld V) hA hb (hB V)) e'
      (PmB_nonneg S hL hcF hCol0) fun U hU h0 =>
        norm_Pf_le S hN hc hχ hL hPD hcF hcM hCol0 hCol V e' U hU h0

end YMFlow.M1.Byparts
