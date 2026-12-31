module

public import YMFlow.M1.Proofs.Byparts.Choose
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Graphs.Graphs03
import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.Misc.Misc09

/-!
# Byparts, helper: the bound `Fb α^{-1/2+ε₁}` for one setting with `α ≥ A₀`

The conditions `Conds` give the hypotheses of `core_bound`; its right side is at most `s Pol(α)`
(`etaL_le`, `PmB_le`, `total_le`) and `Pol(α) ≤ α^{ε₁}`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Byparts

open MeasureTheory Metric YMFlow Matrix
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

theorem conds_basic {ε₁ r₀ c₂ R₀ c' cF C' : ℝ} {P : ℝ → ℝ}
    (h : Conds D ε₁ r₀ c₂ R₀ c' cF C' P (F.βs m)) :
    1 ≤ Real.log (F.βs m) ∧ 1 ≤ 3 * Lib.Misc.L7 S ∧ 3 * Lib.Misc.L7 S ≤ Real.log (F.βs m) ^ (2 * D + 8) := by
  have hl : 3 ≤ Real.log (F.βs m) := h.1
  have h1 : 1 ≤ Lib.Misc.L7 S := Real.one_le_rpow (by linarith) (by linarith [S.six_le_D])
  refine ⟨by linarith, by linarith, ?_⟩
  rw [show 2 * D + 8 = (2 * D + 7) + 1 by ring, Real.rpow_add_one (by linarith)]
  unfold Lib.Misc.L7 at h1 ⊢
  nlinarith

theorem xB_le (hL1 : 1 ≤ Real.log (F.βs m)) (CJ : ℝ) :
    |CJ| * Real.exp (Real.log (F.βs m) ^ D - Real.log (F.βs m) ^ (D + 1)) ≤ |CJ| := by
  refine mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)
  have := Real.rpow_le_rpow_of_exponent_le hL1 (show D ≤ D + 1 by linarith)
  linarith

theorem pol_final {ε₁ X P : ℝ} (hX : X ≤ S.s * P) (hP : |P| ≤ F.βs m ^ ε₁) :
    X ≤ F.βs m ^ (-(1 / 2 : ℝ) + ε₁) := by
  have hb : 0 < F.βs m := by linarith [Lib.Misc.three_le_beta hm1.prev]
  rw [Real.rpow_add hb]
  exact hX.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hP) (Lib.Graphs.s_pos S).le)

theorem bound_setting (hA : CondLaw.PartA N ε K) (hD : CondLaw.PartD N ε K) (hN : 0 < N)
    (hId : Jensen.Identity N ε K) (hE : Facts.Calc.ExpBoundsStmt N) (hc : LogRadius N c₁)
    (hmul : ∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W)
    (hinv : ∀ V : SU N, absSU V⁻¹ = absSU V) (habs : ∀ A : Lie N, absSU (expSU A) ≤ ‖A‖)
    (hlog : ∀ V : SU N, ∃ A : Lie N, expSU A = V) (hχ : CutoffSpec χ₀) (H : HaarChart N)
    {Cχ : ℝ} (hCχ : 0 ≤ Cχ) (hcut : ∀ a, 0 < a → Lib.Graphs.CutData (N := N) χ₀ Cχ a) {CL : ℝ}
    (hCL0 : 0 ≤ CL)
    (hCL : ∀ X : Lie N, ContDiffAt ℝ 1 (Lib.Misc.logExp 1 X) 0 ∧ ‖fderiv ℝ (Lib.Misc.logExp 1 X) 0‖ ≤ CL)
    (hP : 1 ≤ m → IsCk 6 (F.Upsilon m hm1.prev) Finset.univ ∧
      IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (F.energyAt m hm1.prev) Finset.univ)
    (hH : GaugeInv (F.energyAt m hm1.prev)) {MG : ℝ}
    (hMG : ∀ U e, ‖lieGrad (F.Upsilon m hm1.prev) U e‖ ≤ MG)
    {Cv : ℝ} (hM2 : ∀ U (e : Link (Torus (F.side m))) (X : Lie N), ‖X‖ ≤ 1 →
      |mixedDeriv (fun U => F.S m hm1.prev U - F.Sbar m hm1.prev U) (fun _ : Fin 1 => atLink e X) U| ≤
        |Cv| * F.βs m ^ (-1 : ℝ))
    {d : Decomp (Torus (F.side m)) N} (hTW : Data.TorusTermwise d (SbE F m hm1.prev S.s))
    {c' C' : ℝ} (hc' : 0 < c') (hEF : EveryFieldAt c' C' (F.βs m) d)
    (hWt : SmoothSlices 6 (WtE F m hm1.prev S.s)) {CB cB : ℝ} (hcB : 0 < cB)
    (hEb : SmoothSlices 6 (EbE F m hm1.prev S.s))
    (hMB : normD (EbE F m hm1.prev S.s) (F.βs m) (2 * D + 8) ≤ ENNReal.ofReal
      (CB * Real.log (F.βs m) ^ (2 * (2 * D + 8) + 16) * F.βs m ^ (-1 - cB)))
    {c₂ CT : ℝ} (hT : 1 ≤ 3 * Lib.Misc.L7 S → S.s ≤ c₂ / (3 * Lib.Misc.L7 S) → TaylorAt S H (max CT 0))
    (hPD : (stepMatT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev)).PosDef) {cF CF : ℝ}
    (hcF : 0 < cF) (hcM : ∀ y, cF * (y ⬝ᵥ y) ≤
      y ⬝ᵥ ((stepMatT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev))⁻¹ *ᵥ y))
    {Col : ℝ} (hCol0 : 0 ≤ Col) (hCol : ∀ f, ∑ e'' : FreeT K.b (F.side m),
      |jmapT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) e''.1 f| ≤ Col)
    (hΓ : ∀ e e', |F.GammaL m hm1 e e'| ≤ CF * Real.exp (-(cF * ldist e e')))
    (hG : Continuous fun U => F.energyAt m hm1.prev U - F.S m hm1.prev U)
    (hJA : S.mean1U (fun V => F.condAvgNN m hm1
      (fun q => S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (q.1, V)) V) ≤
        ENNReal.ofReal (Real.exp (Real.log (F.βs m) ^ D - Real.log (F.βs m) ^ (D + 1))))
    {CJ : ℝ} (hJB : ∀ e, S.mean1U (fun V => F.condAvgNN m hm1
      (fun q => ‖lieGrad (fun U => F.energyAt m hm1.prev U - F.S m hm1.prev U) q.1 e‖ₑ) V) ≤
        ENNReal.ofReal (CJ * Real.exp (Real.log (F.βs m) ^ D - Real.log (F.βs m) ^ (D + 1))))
    {ε₁ : ℝ} (hC : Conds D ε₁ (min (min H.r c₁) (K.δ₀ / 4)) c₂ K.R₀ c' cF C'
      (Pol D (2 * (2 * D + 8) + 16) K.b (|CF| * (4 * Lib.Graphs.B1 (cF / 4) ^ 4)) Cχ CL Cv C' CB (max CT 0) CJ
        (|CF| * (4 * Lib.Graphs.B1 (cF / 2 / 4) ^ 4)) cF Col) (F.βs m))
    (f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ) (Fb : ℝ)
    (hf : Byparts.FunHyp S f Fb) (e : FreeT K.b (F.side m))
    (he : (pdist e.1.1 (coarsePt (F.side_succ hm1) S.o) : ℝ) ≤ Real.log (F.βs m) ^ 5) :
    S.norm1U (Byparts.lhs S f e.1) ≤ ENNReal.ofReal (Fb * F.βs m ^ (-(1 / 2 : ℝ) + ε₁)) := by
  obtain ⟨hL1, h3L, hrD⟩ := conds_basic S hC
  obtain ⟨-, hbig, h3, hs2, hR6, hRl, htl, hxA, hPol⟩ := hC
  have hβ1 : 1 ≤ F.βs m := by linarith [Lib.Misc.three_le_beta hm1.prev]
  have hL : 0 < Real.log (F.βs m) := by linarith
  have h3' : 3 * (S.s * Lib.Misc.L7 S) < min (min H.r c₁) (K.δ₀ / 4) := h3
  have hb := core_bound S hA hD hN hId hE hc hmul hinv habs hlog hχ hL1 hbig H
    (by linarith [min_le_left (min H.r c₁) (K.δ₀ / 4), min_le_left H.r c₁, h3'])
    (by linarith [min_le_left (min H.r c₁) (K.δ₀ / 4), min_le_right H.r c₁, h3'])
    (by linarith [min_le_right (min H.r c₁) (K.δ₀ / 4), h3']) hCχ
    (hcut _ (mul_pos (Lib.Graphs.s_pos S) (by linarith))) hCL0 hCL hP hH hMG
    (mul_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos (by linarith) _).le) hM2 hTW hEF hWt
    (by linarith [S.six_le_D]) hEb hMB hrD (le_max_right _ _) (hT h3L hs2) hR6 hPD hcF hcM hCol0
    hCol hΓ hG (Real.exp_pos _).le (mul_nonneg (abs_nonneg CJ) (Real.exp_pos _).le) hJA
    (fun e => (hJB e).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _)
      (Real.exp_pos _).le))) f Fb hf e he
  refine hb.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hf.2.2.1))
  refine pol_final S ?_ hPol
  have hη := etaL_le S hβ1 (Cv := Cv) (CL := CL) (CB := CB) (CT := max CT 0) hc' hCL0 hcB
    (geom_nat S hL1 hR6).2.2 hRl (k := 2 * (2 * D + 8) + 16) (Real.rpow_pos_of_pos hL _).le
  have hTl : |CF| * (Real.exp (-(cF / 2 * Real.log (F.βs m) ^ 5)) * (4 * Lib.Graphs.B1 (cF / 2 / 4) ^ 4)) ≤
      |CF| * (4 * Lib.Graphs.B1 (cF / 2 / 4) ^ 4) * S.s := by
    have : 0 ≤ |CF| * (4 * Lib.Graphs.B1 (cF / 2 / 4) ^ 4) := by positivity
    calc |CF| * (Real.exp (-(cF / 2 * Real.log (F.βs m) ^ 5)) * (4 * Lib.Graphs.B1 (cF / 2 / 4) ^ 4))
        = |CF| * (4 * Lib.Graphs.B1 (cF / 2 / 4) ^ 4) * Real.exp (-(cF / 2 * Real.log (F.βs m) ^ 5)) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htl this
  exact total_le (by positivity) hCχ (Lib.Graphs.s_pos S).le hCL0 (by positivity)
    (PmB_nonneg S hL hcF hCol0) hxA (xB_le hL1 CJ) hη hTl (PmB_le S hcF hCol0 hL)

end YMFlow.M1.Byparts
