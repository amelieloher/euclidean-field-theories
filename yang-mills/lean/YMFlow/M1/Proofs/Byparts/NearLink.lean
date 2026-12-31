module

public import YMFlow.M1.Proofs.Byparts.Mean
public import YMFlow.Lib.Graphs.Graphs03
import YMFlow.Lib.Graphs.Graphs05
import YMFlow.Lib.Graphs.Graphs06
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Taylor.Taylor01

/-!
# Byparts, helper: the bound of one near link

For a free link `e'` deep inside `bY`, the average of `Ψ_{e'}` is at most the average of
`Fb Cχ 1_bad + Fb η + Fb s C |∇(H - S)_{e'}|`: the inequality of one link (`haar_slice`) with the
weight of `weight_hyp` and the logarithmic derivative of `lam_deriv_le`, through `cond_link` and the
majorant `GI_major`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Byparts

open MeasureTheory Metric YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

/-- `|∇Υ|` is bounded (Statement 5.7 for `m ≥ 1`; `Υ = 0` for `m = 0`). -/
theorem lieGrad_Upsilon_bdd {hm : F.Def m} {C : ℝ}
    (hP : 1 ≤ m → IsCk 6 (F.Upsilon m hm) Finset.univ ∧
      ∀ (es : Fin 1 → Link (Torus (F.side m))) (As : Fin 1 → Field (Torus (F.side m)) (Lie N)),
        (∀ i, IsUnitFieldAt (es i) (As i)) → ∀ U, |mixedDeriv (F.Upsilon m hm) As U| ≤ C)
    (e : Link (Torus (F.side m))) : ∃ MG : ℝ, ∀ U, ‖lieGrad (F.Upsilon m hm) U e‖ ≤ MG := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    refine ⟨0, fun U => ?_⟩
    have : F.Upsilon 0 hm = fun _ => 0 := funext fun U => Upsilon_zero hm U
    have h2 : Lib.Taylor.mslice (fun _ : F.Fine 0 => (0 : ℝ)) U e = fun _ => 0 := rfl
    rw [this, Lib.Taylor.norm_lieGrad_eq, h2,
      show fderiv ℝ (fun _ : Lie N => (0 : ℝ)) 0 = 0 from fderiv_const_apply 0]
    exact ContinuousLinearMap.opNorm_zero.le
  · refine ⟨C, fun U => ?_⟩
    have hd := (Lib.Taylor.contDiffAt_mslice_of_isCk (by norm_num) (hP h0).1 U e).differentiableAt one_ne_zero
    have hu : ∀ X : Lie N, ‖X‖ ≤ 1 → IsUnitFieldAt e (atLink e X) := fun X hX =>
      ⟨fun f hf => by simp [atLink, hf], by simpa [atLink] using hX⟩
    rw [Lib.Taylor.norm_lieGrad_eq]
    exact Lib.Taylor.norm_fderiv_mslice_le hd ((abs_nonneg _).trans ((hP h0).2 (fun _ => e)
      (fun _ => atLink e 0) (fun _ => hu 0 (by simp)) U))
      fun X hX => (hP h0).2 (fun _ => e) (fun _ => atLink e X) (fun _ => hu X hX) U

/-- **The bound of one near link.** -/
theorem near_link (hA : CondLaw.PartA N ε K) (hD : CondLaw.PartD N ε K) (hN : 0 < N)
    (hE : Facts.Calc.ExpBoundsStmt N) (hc : LogRadius N c₁)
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
    {M2 : ℝ} (hM2 : ∀ U (e : Link (Torus (F.side m))) (X : Lie N), ‖X‖ ≤ 1 →
      |mixedDeriv (fun U => F.S m hm1.prev U - F.Sbar m hm1.prev U) (fun _ : Fin 1 => atLink e X) U| ≤
        M2)
    {d : Decomp (Torus (F.side m)) N} (hTW : Data.TorusTermwise d (SbE F m hm1.prev S.s))
    {c' C' : ℝ} (hEF : EveryFieldAt c' C' (F.βs m) d) (hWt : SmoothSlices 6 (WtE F m hm1.prev S.s))
    {D' MB : ℝ} (hD' : 0 ≤ D') (hEb : SmoothSlices 6 (EbE F m hm1.prev S.s))
    (hMB : normD (EbE F m hm1.prev S.s) (F.βs m) D' ≤ ENNReal.ofReal MB)
    (hrD : 3 * Lib.Misc.L7 S ≤ Real.log (F.βs m) ^ D') {CT : ℝ} (hT : TaylorAt S H CT)
    {R' : ℝ} (hη : 0 ≤ etaL S CL M2 c' C' R' MB CT)
    {f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ} {Fb : ℝ}
    (hFb : 0 ≤ Fb) (V : F.Coarse m) (hV : V ∈ S.𝒰) (hg : ContDiff ℝ 1 (Lib.Misc.fz K.b f (S.Bfld V)))
    (hgb : ∀ A, (∀ e, inTreeT K.b e → A e = 0) → (∀ e, ‖A e‖ ≤ 2 * Lib.Misc.L7 S) → |f A (S.Bfld V)| ≤ Fb)
    (e' : FreeT K.b (F.side m)) (he' : LinkOfCellsT (F.side_succ hm1) S.o S.RY e'.1) {Rf : ℕ}
    (hRf : pdist e'.1.1 (coarsePt (F.side_succ hm1) S.o) ≤ Rf) (hR : 2 * K.R₀ + Rf + 1 ≤ S.RY)
    (hR' : 0 ≤ R')
    (hfar : ∀ f, ¬ LinkOfCellsT (F.side_succ hm1) S.o S.RY f → R' ≤ (ldist e'.1 f : ℝ)) :
    ‖∫ p, PsiL S (Lib.Misc.fz K.b f (S.Bfld V)) (S.Bfld V) e'.1 (Lib.Misc.Uprime S V p.1) ∂(F.condLaw m hm1 V)‖ₑ ≤
      ∫⁻ p, (ENNReal.ofReal (Fb * Cχ) * S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (p.1, V) +
        ENNReal.ofReal (Fb * etaL S CL M2 c' C' R' MB CT) + ENNReal.ofReal (Fb * S.s * CL) *
          ‖lieGrad (fun U => F.energyAt m hm1.prev U - F.S m hm1.prev U) p.1 e'.1‖ₑ)
        ∂(F.condLaw m hm1 V) := by
  have hL : 0 < Real.log (F.βs m) := by linarith
  have hL7 : 1 ≤ Lib.Misc.L7 S := Real.one_le_rpow hL1 (by linarith [S.six_le_D])
  have hGc := continuous_Upsilon hN hc hm1.prev fun h => (hP h).1
  refine (cond_link S hA hD hc hχ hL V hg (S.Bfld V) hGc e' Fb Cχ _ CL fun v hv U hU => ?_).trans
    (lintegral_mono fun p => GI_major S hχ hFb hCχ hη hCL0 hH V hV e'.1 he' p.1)
  have hgb' : ∀ A, (∀ e, inTreeT K.b e → A e = 0) → (∀ e, ‖A e‖ ≤ 2 * Lib.Misc.L7 S) →
      |Lib.Misc.fz K.b f (S.Bfld V) A| ≤ Fb := fun A hA hb => by
    simp only [Lib.Misc.fz, Lib.Graphs.zeroTree_eq_self hA]; exact hgb A hA hb
  exact haar_slice S hN hc habs hχ hL hbig H hr hrc hL7 hCχ hcut V hg (S.Bfld V) hgb' hGc hη hCL0
    e' he' (fun U => hMG U e'.1) v hv U hU
    (fun hK => weight_hyp S hc hχ hmul hinv habs hL hbig H hr hδ V hV U e' hRf hR hK)
    (fun hK X hX => (lam_C1 S hN hc hlog hχ hL1 H (fun X => (hCL X).1) (fun h => (hP h).2)
      hTW.2.1 hWt hT V U hU e' hK (le_of_lt (mem_ball_zero_iff.1 hX))).2)
    (fun hK X hX => lam_deriv_le S hN hE hc habs hlog hχ hL1 hbig H hrc hCL hP hM2 hTW hEF hWt hD'
      hEb hMB hrD hT V U hU e' hR' hfar hK v hv (by linarith [mul_pos (Lib.Graphs.s_pos S) (Lib.Graphs.L7_pos S hL)]))

end YMFlow.M1.Byparts
