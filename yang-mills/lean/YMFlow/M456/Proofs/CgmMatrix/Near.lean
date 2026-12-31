module

public import YMFlow.M456.Proofs.CgmMatrix.Flat
public import YMFlow.M456.Proofs.CgmMatrix.LinkMap
public import YMFlow.Lib.Resolvent.Resolvent03
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import YMFlow.Lib.Misc.Misc09

/-!
# c.matrix, helper: part (i)

At `V = exp(a)`, `a = β^{-1/2}A`, `|A| ≤ (log β)^D`, the energy is `S_m` up to a constant (part (iv) of
d.admissible) and `S̄_m(e^y V) = S̄_m(exp Ω(y))` with the coordinates `Ω` of `LinkMap`.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.CgmMatrix

open YMFlow Filter Topology
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- What "β large" gives: `(log β)^D ≤ β^{ε₁}`, `β^{-1/2}(log β)^D < ρ` and `4(log β)^D < c exp((log log β)²)`. -/
theorem large_beta {D : ℝ} (hD : 1 ≤ D) {ε₁ : ℝ} (hε₁ : 0 < ε₁) {ρ : ℝ} (hρ : 0 < ρ) {c : ℝ} (hc : 0 < c) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → Real.log β ^ D ≤ β ^ ε₁ ∧
      β ^ (-(1 / 2 : ℝ)) * Real.log β ^ D < ρ ∧
      4 * Real.log β ^ D < c * Real.exp (Real.log (Real.log β) ^ 2) := by
  have h1 := (isLittleO_log_rpow_rpow_atTop D hε₁).bound one_pos
  have h2 := (isLittleO_log_rpow_rpow_atTop D (show (0 : ℝ) < 1 / 2 by norm_num)).bound (half_pos hρ)
  have h3 := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop
    (max (D + 1) (Real.log (4 / c) + 1))
  obtain ⟨β₀, hβ₀⟩ := eventually_atTop.1 (h1.and (h2.and (h3.and (eventually_gt_atTop (3 : ℝ)))))
  refine ⟨β₀, fun β hβ => ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := hβ₀ β hβ
  have hβ0 : 0 < β := by linarith
  have hlog : 0 < Real.log β := Real.log_pos (by linarith)
  have hL : 0 ≤ Real.log β ^ D := Real.rpow_nonneg hlog.le _
  rw [Real.norm_of_nonneg hL, Real.norm_of_nonneg (Real.rpow_nonneg hβ0.le _)] at g1 g2
  refine ⟨by linarith, ?_, ?_⟩
  · have hp : 0 < β ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hβ0 _
    have hpp : β ^ (-(1 / 2 : ℝ)) * β ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hβ0]; norm_num
    calc _ ≤ β ^ (-(1 / 2 : ℝ)) * (ρ / 2 * β ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left g2 hp.le
      _ = ρ / 2 * (β ^ (-(1 / 2 : ℝ)) * β ^ (1 / 2 : ℝ)) := by ring
      _ < ρ := by rw [hpp]; linarith
  · set x := Real.log (Real.log β) with hx
    have gx : max (D + 1) (Real.log (4 / c) + 1) ≤ x := g3
    have gx1 := (le_max_left _ _).trans gx
    have gx2 := (le_max_right _ _).trans gx
    have e1 : Real.log β ^ D = Real.exp (x * D) := by rw [Real.rpow_def_of_pos hlog]
    have e2 : 4 = c * Real.exp (Real.log (4 / c)) := by
      rw [Real.exp_log (by positivity)]; field_simp
    rw [e1]
    nth_rewrite 1 [e2]
    rw [mul_assoc, ← Real.exp_add]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by nlinarith)) hc

/-- Near `V = exp(a)` with `4|a| < τ` the Hessian of the energy is that of `S_m`. -/
theorem vHess_near (hN : 2 ≤ N) (F : Flow K) (m : ℕ) (hm : F.Def m) {a : Field (Torus (F.side m)) (Lie N)}
    (ha : 4 * ‖a‖ < (F.adm m hm).τ) {Om : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side m)) (Lie N)}
    (hOm : ContDiffAt ℝ 2 Om 0) (hOm0 : Om 0 = a)
    (hexp : ∀ᶠ y in 𝓝 (0 : Field (Torus (F.side m)) (Lie N)), expField (Om y) = expMul y (expField a))
    (B : Field (Torus (F.side m)) (Lie N)) :
    vHess (F.energyAt m hm) (expField a) B = iteratedFDeriv ℝ 2
      (fun y : Field (Torus (F.side m)) (Lie N) => F.S m hm (expMul y (expField a))) 0 ![B, B] := by
  obtain ⟨k, hk⟩ := (F.adm m hm).HS_const
  have hn : ∀ᶠ y in 𝓝 (0 : Field (Torus (F.side m)) (Lie N)), 4 * ‖Om y‖ < (F.adm m hm).τ := by
    have h1 : Tendsto (fun y => 4 * ‖Om y‖) (𝓝 0) (𝓝 (4 * ‖Om 0‖)) :=
      (hOm.continuousAt.norm).const_mul 4
    rw [hOm0] at h1
    exact h1.eventually (gt_mem_nhds ha)
  set k' : ℝ := k + F.βs m * (F.adm m hm).W.onTorus (1 : Field (Torus (F.side m)) (SU N)) with hk'
  have hev : ∀ᶠ y in 𝓝 (0 : Field (Torus (F.side m)) (Lie N)),
      F.energyAt m hm (expMul y (expField a)) = F.S m hm (expMul y (expField a)) + k' := by
    filter_upwards [hn, hexp] with y hy1 hy2
    rw [← hy2]
    have h := hk (expField (Om y)) fun p =>
      (YMFlow.Lib.Resolvent.absSU_hol_le (by omega) (expField (Om y)) (a := ‖Om y‖)
        (fun e => (YMFlow.Lib.SUChart.absSU_expSU_le (by omega) (Om y e)).trans (norm_le_pi_norm _ e)) p).trans
          hy1.le
    simp only [Flow.S, Flow.Wt, Flow.Em]
    linarith
  have hS := S_smooth F m hm (expField a)
  have hline : (fun t : ℝ => F.energyAt m hm (HS.expMul (t • B) (expField a))) =ᶠ[𝓝 0] fun t =>
      F.S m hm (expMul (t • B) (expField a)) + k' := by
    have hcont : Tendsto (fun t : ℝ => t • B) (𝓝 0) (𝓝 0) :=
      (continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ B)
    exact hcont.eventually hev
  have hc2 : ContDiffAt ℝ (2 : ℕ) (fun t : ℝ => F.S m hm (expMul (t • B) (expField a))) 0 := by
    rw [show (0 : Field (Torus (F.side m)) (Lie N)) = (0 : ℝ) • B by simp] at hS
    exact ContDiffAt.comp (g := fun y => F.S m hm (expMul y (expField a))) (f := fun t : ℝ => t • B) (0 : ℝ) hS
      (contDiff_id.smul contDiff_const).contDiffAt
  rw [← YMFlow.Lib.Taylor.iteratedDeriv_line_TorusMoment hS B]
  unfold vHess HS.vHess
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv, (hline.iteratedFDeriv ℝ 2).eq_of_nhds,
    YMFlow.Lib.Taylor.iteratedFDeriv_add_const_at (by norm_num) hc2]

/-- A symmetric form with bounded block rows at two equal fields. -/
theorem form_le {L : ℕ+} {G : Field (Torus L) (Lie N) → ℝ} {x : Field (Torus L) (Lie N)}
    (hG : ContDiffAt ℝ 2 G x) {S : ℝ} (hrow : ∀ e, ∑ f, bsize (iteratedFDeriv ℝ 2 G x) e f ≤ S) {k : ℝ}
    (hk : 0 ≤ k) {v B : Field (Torus L) (Lie N)} (hv : ∀ e, ‖v e‖ ≤ k * ‖B e‖) :
    |iteratedFDeriv ℝ 2 G x ![v, v]| ≤ k * k * S * ∑ e, ‖B e‖ ^ 2 :=
  schur_form (hess_symm hG) (bsize_nonneg _) (le_bsize _) hrow (x := fun e => ‖B e‖)
    (fun _ => norm_nonneg _) hk hk hv hv

/-- The chain rule at `V`: the second derivatives of `S_m` and `S̄_m` in the coordinates `Ω`. -/
theorem near_chain (F : Flow K) (m : ℕ) (hm : F.Def m) {a : Field (Torus (F.side m)) (Lie N)}
    {Om : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side m)) (Lie N)}
    (hOm : ContDiffAt ℝ 2 Om 0) (hOm0 : Om 0 = a)
    (hexp : ∀ᶠ y in 𝓝 (0 : Field (Torus (F.side m)) (Lie N)), expField (Om y) = expMul y (expField a))
    (hG : ContDiffAt ℝ 2 (fun A : Field (Torus (F.side m)) (Lie N) => F.Sbar m hm (expField A)) a)
    (B : Field (Torus (F.side m)) (Lie N)) :
    ContDiffAt ℝ 2 (fun y : Field (Torus (F.side m)) (Lie N) =>
      F.S m hm (expMul y (expField a)) - F.Sbar m hm (expMul y (expField a))) 0 ∧
    iteratedFDeriv ℝ 2 (fun y : Field (Torus (F.side m)) (Lie N) => F.S m hm (expMul y (expField a))) 0 ![B, B] =
      iteratedFDeriv ℝ 2 (fun y : Field (Torus (F.side m)) (Lie N) =>
        F.S m hm (expMul y (expField a)) - F.Sbar m hm (expMul y (expField a))) 0 ![B, B] +
      (iteratedFDeriv ℝ 2 (fun A : Field (Torus (F.side m)) (Lie N) => F.Sbar m hm (expField A)) a
          ![fderiv ℝ Om 0 B, fderiv ℝ Om 0 B] +
        fderiv ℝ (fun A : Field (Torus (F.side m)) (Lie N) => F.Sbar m hm (expField A)) a
          (iteratedFDeriv ℝ 2 Om 0 ![B, B])) := by
  subst hOm0
  set G := fun A : Field (Torus (F.side m)) (Lie N) => F.Sbar m hm (expField A) with hGd
  have hev : (fun y : Field (Torus (F.side m)) (Lie N) => F.Sbar m hm (expMul y (expField (Om 0)))) =ᶠ[𝓝 0]
      G ∘ Om := by
    filter_upwards [hexp] with y hy
    simp only [hGd, Function.comp, hy]
  have hQ : ContDiffAt ℝ 2 (fun y : Field (Torus (F.side m)) (Lie N) =>
      F.Sbar m hm (expMul y (expField (Om 0)))) 0 := (hG.comp 0 hOm).congr_of_eventuallyEq hev
  have hP := S_smooth F m hm (expField (Om 0))
  refine ⟨hP.sub hQ, ?_⟩
  rw [← hess_comp hG hOm B, ← (hev.iteratedFDeriv ℝ 2).eq_of_nhds, ← add_apply,
    ← iteratedFDeriv_add_apply (hP.sub hQ) hQ]
  congr 2
  funext y
  simp

/-- The remainder in part (i): `β·D²𝓡` and `β^{1/2}·D𝓡` are bounded, `𝓡` being of order `2`. -/
theorem near_rem (hE : YMFlow.M2.Energy.Orders N ε K) (hPer : YMFlow.M2.Remainder.Periodisation N ε K)
    (Fd : YMFlow.M2.PertFlow K 1) {D : ℝ} (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Flow K) (m : ℕ) (hm : F.Def m) (A : Field (Torus (F.side m)) (Lie N)),
      (∀ e, ‖A e‖ ≤ Real.log (F.βs m) ^ D) → ∀ v u B : Field (Torus (F.side m)) (Lie N),
      (∀ e, ‖v e‖ ≤ 2 * ‖B e‖) → (∀ e, ‖u e‖ ≤ ‖B e‖ ^ 2) →
      |F.βs m * iteratedFDeriv ℝ 2 (remainderR F m hm (Fd.W m)) A ![v, v] +
        F.βs m ^ (1 / 2 : ℝ) * fderiv ℝ (remainderR F m hm (Fd.W m)) A u| ≤ C * ∑ e, ‖B e‖ ^ 2 := by
  obtain ⟨CR, hDat⟩ := YMFlow.M2.dataOfOrder_iff.1 (YMFlow.M2.dataOfOrder_of_remainders (hE 1 Fd))
  set d : ℝ := (Fintype.card (LieIdx N) : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  set C₀ := max (CR D 1) 0 with hC₀
  have hC₀0 : 0 ≤ C₀ := le_max_right _ _
  refine ⟨2 * 2 * (d ^ 2 * C₀) + d * C₀, by positivity, fun F m hm A hA v u B hv hu => ?_⟩
  have hβ3 := (@Lib.Misc.three_le_beta _ _ _ F m hm)
  have hβ : 0 < F.βs m := by linarith
  have hinv : F.βs m ^ (-(((1 : ℕ) : ℝ) + 1) + 1) = (F.βs m)⁻¹ := by
    rw [← Real.rpow_neg_one]; norm_num
  set S₂ : ℝ := ∑ e, ‖B e‖ ^ 2 with hS₂
  have hS₂0 : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ => by positivity
  have hM0 : 0 ≤ C₀ * (F.βs m)⁻¹ := mul_nonneg hC₀0 (inv_nonneg.2 hβ.le)
  have hR : ContDiffAt ℝ 2 (remainderR F m hm (Fd.W m)) A :=
    ((YMFlow.Lib.Taylor.contDiff_of_smoothSlices (hPer 1 _ _ F m hm (Fd.W m) A).1).of_le
      (by norm_num)).contDiffAt
  have hnorm : F.remNormD m hm 1 (Fd.W m) D ≤ ENNReal.ofReal (C₀ * (F.βs m)⁻¹) := by
    refine ((hDat.2 D hD 1 one_pos F m hm).2).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hinv]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.2 hβ.le)
  have hrow : ∀ e, ∑ f, bsize (iteratedFDeriv ℝ 2 (remainderR F m hm (Fd.W m)) A) e f ≤
      d ^ 2 * (C₀ * (F.βs m)⁻¹) := fun e =>
    row_of_weighted (bsize_nonneg _) (by linarith) e (bsize_row _ e fun a b =>
      rem_row hPer F m hm (Fd.W m) (by linarith) hM0 hnorm A hA e a b)
  have b1 := form_le hR hrow (k := 2) (by norm_num) hv
  have b2 := rem_d1 hPer (fun _ m _ => Fd.W m) hDat hD one_pos F m hm A hA u
  rw [hinv] at b2
  have hu2 : ∑ e, ‖u e‖ ≤ S₂ := Finset.sum_le_sum fun e _ => hu e
  have b2' := b2.trans (mul_le_mul_of_nonneg_left hu2 (mul_nonneg hd0 hM0))
  have ht0 : 0 ≤ F.βs m ^ (1 / 2 : ℝ) := Real.rpow_nonneg hβ.le _
  have ht : F.βs m ^ (1 / 2 : ℝ) ≤ F.βs m := by
    conv_rhs => rw [← Real.rpow_one (F.βs m)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hβ, abs_of_nonneg ht0]
  calc _ ≤ F.βs m * (2 * 2 * (d ^ 2 * (C₀ * (F.βs m)⁻¹)) * S₂) + F.βs m * (d * (C₀ * (F.βs m)⁻¹) * S₂) :=
        add_le_add (mul_le_mul_of_nonneg_left b1 hβ.le)
          (mul_le_mul ht b2' (abs_nonneg _) hβ.le)
    _ = _ := by field_simp

/-- The actions `W_{m,0}`, `W_{m,1}` in part (i). -/
theorem near_act (hN : 2 ≤ N) (Fd : YMFlow.M2.PertFlow K 1) :
    ∃ r C₁ C₂ : ℝ, 0 < r ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ (m : ℕ) (L : ℕ+) (β : ℝ), 0 < β →
      ∀ a : Field (Torus L) (Lie N), ‖a‖ < r →
      (∀ h, ContDiffAt ℝ 2 (fun A : Field (Torus L) (Lie N) => (Fd.W m h).onTorus (expField A)) a) ∧
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1 → ∀ B v u : Field (Torus L) (Lie N), (∀ e, ‖v e - B e‖ ≤ κ * ‖B e‖) →
        (∀ e, ‖u e‖ ≤ κ * ‖B e‖ ^ 2) →
        |∑ h : Fin (1 + 1), β ^ ((1 : ℝ) - h) *
              iteratedFDeriv ℝ 2 (fun A : Field (Torus L) (Lie N) => (Fd.W m h).onTorus (expField A)) a ![v, v] +
            ∑ h : Fin (1 + 1), β ^ ((1 : ℝ) - h) *
              fderiv ℝ (fun A : Field (Torus L) (Lie N) => (Fd.W m h).onTorus (expField A)) a u -
            β * torusKForm L (Kseq K.params m) B| ≤
          (C₁ + C₂ * (β * (‖a‖ + κ))) * ∑ e, ‖B e‖ ^ 2 := by
  haveI := YMFlow.Lib.Misc.exists_idx hN
  obtain ⟨r, C, hr, hC, hw⟩ := w_second (N := N) (Fd.W 0 0).c_pos Fd.Cj
  obtain ⟨S, hS, hk⟩ := kform_le (N := N) (Fd.W 0 0).c_pos Fd.Cj
  refine ⟨min r 1, 2 * C + S, C, lt_min hr one_pos, by positivity, hC, fun m L β hβ a ha =>
    ⟨fun h => (hw (Fd.W m h).toLocalTerms L a (ha.trans_le (min_le_left _ _))).1,
      fun κ hκ0 hκ1 B v u hv hu => ?_⟩⟩
  have har := ha.trans_le (min_le_left r 1)
  have ha1 := ha.trans_le (min_le_right r 1)
  set S₂ : ℝ := ∑ e, ‖B e‖ ^ 2 with hS₂
  have hS₂0 : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ => by positivity
  have w0 := (hw (Fd.W m 0).toLocalTerms L a har).2 κ hκ0 hκ1 B v u hv hu
  have w1 := (hw (Fd.W m 1).toLocalTerms L a har).2 κ hκ0 hκ1 B v u hv hu
  have k1 := hk (Fd.W m 1).toLocalTerms L B
  have hker : (Fd.W m 0).toLocalTerms.kernel = Kseq K.params m := YMFlow.Lib.Laplace.kernel_eq Fd m
  rw [hker] at w0
  have e0 : β ^ ((1 : ℝ) - ((0 : Fin 2) : ℕ)) = β := by simp
  have e1 : β ^ ((1 : ℝ) - ((1 : Fin 2) : ℕ)) = 1 := by simp
  rw [Fin.sum_univ_two, Fin.sum_univ_two, e0, e1]
  unfold torusKForm
  set X0 := iteratedFDeriv ℝ 2 (fun A : Field (Torus L) (Lie N) => (Fd.W m 0).onTorus (expField A)) a ![v, v]
  set Y0 := fderiv ℝ (fun A : Field (Torus L) (Lie N) => (Fd.W m 0).onTorus (expField A)) a u
  set X1 := iteratedFDeriv ℝ 2 (fun A : Field (Torus L) (Lie N) => (Fd.W m 1).onTorus (expField A)) a ![v, v]
  set Y1 := fderiv ℝ (fun A : Field (Torus L) (Lie N) => (Fd.W m 1).onTorus (expField A)) a u
  set Q0 := ∑ e, ∑ f, perKern L L (Kseq K.params m) e f * inner ℝ (B e) (B f)
  set Q1 := ∑ e, ∑ f, perKern L L (Fd.W m 1).toLocalTerms.kernel e f * inner ℝ (B e) (B f)
  have hid : β * X0 + 1 * X1 + (β * Y0 + 1 * Y1) - β * Q0 =
      β * (X0 + Y0 - Q0) + (X1 + Y1 - Q1) + Q1 := by ring
  rw [hid]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_of_pos hβ]
  have g0 := mul_le_mul_of_nonneg_left w0 hβ.le
  have g1 : C * (‖a‖ + κ) * S₂ ≤ 2 * C * S₂ :=
    mul_le_mul_of_nonneg_right (by nlinarith) hS₂0
  calc _ ≤ β * (C * (‖a‖ + κ) * S₂) + 2 * C * S₂ + S * S₂ := by linarith
    _ = _ := by ring

/-- **Part (i) before `β` is taken large**: the error is at most `C₁ + C₂β|a|`. -/
theorem near_core (hN : 2 ≤ N) {c₁ : ℝ} (hc : LogRadius N c₁) (hE : YMFlow.M2.Energy.Orders N ε K)
    (hPer : YMFlow.M2.Remainder.Periodisation N ε K) (hO : YMFlow.M2.Omission.Difference N ε K)
    (Fd : YMFlow.M2.PertFlow K 1) {D : ℝ} (hD : 1 ≤ D) :
    ∃ ρ C₁ C₂ : ℝ, 0 < ρ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ (F : Flow K) (m : ℕ) (hm : F.Def m)
      (A a : Field (Torus (F.side m)) (Lie N)), (∀ e, ‖A e‖ ≤ Real.log (F.βs m) ^ D) →
      F.βs m ^ (1 / 2 : ℝ) • a = A → ‖a‖ < ρ → 4 * ‖a‖ < (F.adm m hm).τ →
      ∀ B : Field (Torus (F.side m)) (Lie N),
        |vHess (F.energyAt m hm) (expField a) B - F.βs m * torusKForm (F.side m) (Kseq K.params m) B| ≤
          (C₁ + C₂ * (F.βs m * ‖a‖)) * ∑ e, ‖B e‖ ^ 2 := by
  obtain ⟨r₀, M, hr₀, hM, hOm⟩ := exists_omega hc (by omega : 0 < N)
  obtain ⟨CΔ, hCΔ, hΔ⟩ := delta_row hO (D := 1) le_rfl (u := 0) le_rfl
  obtain ⟨CR, hCR, hR⟩ := near_rem hE hPer Fd hD
  obtain ⟨r₁, C₁, C₂, hr₁, hC₁, hC₂, hW⟩ := near_act hN Fd
  refine ⟨min (min r₀ r₁) (1 / (M + 1)), CΔ + CR + C₁, C₂ * (1 + M), by positivity, by positivity,
    by positivity, fun F m hm A a hA haA ha hτ B => ?_⟩
  have hβ : 0 < F.βs m := by linarith [(@Lib.Misc.three_le_beta _ _ _ F m hm)]
  have ha0 : ‖a‖ < r₀ := ha.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ha1 : ‖a‖ < r₁ := ha.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hκ : M * ‖a‖ ≤ 1 := by
    have h1 : ‖a‖ ≤ 1 / (M + 1) := (ha.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ (by linarith)] at h1
    nlinarith [norm_nonneg a]
  have hκ0 : 0 ≤ M * ‖a‖ := mul_nonneg hM (norm_nonneg a)
  obtain ⟨Om, hOm2, hOm0, hexp, hb⟩ := hOm (F.side m) a ha0
  obtain ⟨hWs, hWb⟩ := hW m (F.side m) (F.βs m) hβ a ha1
  obtain ⟨hG, hG1, hG2⟩ := Sbar_hess hPer F m hm (Fd.W m) a hWs
  obtain ⟨hPQ, hch⟩ := near_chain F m hm hOm2 hOm0 hexp hG B
  rw [vHess_near hN F m hm hτ hOm2 hOm0 hexp B, hch, hG1, hG2, haA]
  set v := fderiv ℝ Om 0 B with hv
  set u := iteratedFDeriv ℝ 2 Om 0 ![B, B] with hu
  set S₂ : ℝ := ∑ e, ‖B e‖ ^ 2 with hS₂
  have hv2 : ∀ e, ‖v e‖ ≤ 2 * ‖B e‖ := fun e => by
    have h1 := norm_add_le (v e - B e) (B e)
    rw [sub_add_cancel] at h1
    nlinarith [(hb B e).1, norm_nonneg (B e)]
  have hu2 : ∀ e, ‖u e‖ ≤ ‖B e‖ ^ 2 := fun e =>
    (hb B e).2.trans (mul_le_of_le_one_left (by positivity) hκ)
  have g1 := form_le hPQ (fun e => row_of_weighted (bsize_nonneg _) zero_le_one e
    (hΔ F m hm (expField a) hPQ e)) (k := 1) zero_le_one (v := B) (B := B) fun e => by rw [one_mul]
  simp only [neg_zero, Real.rpow_zero, mul_one, one_mul] at g1
  have g2 := hR F m hm A hA v u B hv2 hu2
  have g3 := hWb (M * ‖a‖) hκ0 hκ B v u (fun e => (hb B e).1) (fun e => (hb B e).2)
  refine le_trans (le_of_eq (congrArg abs ?_)) ((abs_add_three _ _ _).trans
    ((add_le_add (add_le_add g1 g2) g3).trans (le_of_eq (by ring))))
  ring

/-- **Corollary 4.3 (i).** -/
theorem near (hN : 2 ≤ N) {c₁ : ℝ} (hc : LogRadius N c₁) (hE : YMFlow.M2.Energy.Orders N ε K)
    (hPer : YMFlow.M2.Remainder.Periodisation N ε K) (hO : YMFlow.M2.Omission.Difference N ε K)
    (hP : YMFlow.M2.PerturbativeForm K) : YMFlow.M456.CgmMatrix.Near N ε K := by
  intro D hD ε₁ hε₁
  obtain ⟨Fd⟩ := hP.1 1 le_rfl
  obtain ⟨ρ, C₁, C₂, hρ, hC₁, hC₂, hcore⟩ := near_core hN hc hE hPer hO Fd hD
  obtain ⟨β₀, hlarge⟩ := large_beta hD hε₁ hρ K.c_pos
  refine ⟨max β₀ (C₁ + C₂), fun F m hm hC A hA B => ?_⟩
  obtain ⟨l1, l2, l3⟩ := hlarge (F.βs m) ((le_max_left _ _).trans hC)
  have hβ3 := (@Lib.Misc.three_le_beta _ _ _ F m hm)
  have hβ : 0 < F.βs m := by linarith
  set β := F.βs m with hβd
  set s := β ^ (-(1 / 2 : ℝ)) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hβ _
  have hts : β ^ (1 / 2 : ℝ) * s = 1 := by rw [hs, ← Real.rpow_add hβ]; norm_num
  have hL0 : 0 ≤ Real.log β ^ D := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hna : ‖s • A‖ ≤ s * Real.log β ^ D := by
    rw [norm_smul, Real.norm_of_nonneg hs0.le]
    exact mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hL0).2 hA) hs0.le
  have hτ : 4 * ‖s • A‖ < (F.adm m hm).τ := by
    have h1 := (F.adm m hm).tau_bounds.1
    set X := Real.exp (Real.log (Real.log β) ^ 2) with hX
    have hX0 : 0 < X := Real.exp_pos _
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hX0] at h1
    have h2 : 4 * Real.log β ^ D < (F.adm m hm).τ * β ^ (1 / 2 : ℝ) := l3.trans_le h1
    have h3 := mul_lt_mul_of_pos_right h2 hs0
    rw [mul_assoc, mul_assoc, hts, mul_one] at h3
    linarith
  have h := hcore F m hm A (s • A) hA (by rw [smul_smul, hts, one_smul]) (hna.trans_lt l2) hτ B
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => by positivity))
  have hp1 : 1 ≤ β ^ ((1 / 2 : ℝ) + ε₁) := Real.one_le_rpow (by linarith) (by linarith)
  have hβs : β * s = β ^ (1 / 2 : ℝ) := by
    rw [hs]; nth_rewrite 1 [← Real.rpow_one β]; rw [← Real.rpow_add hβ]; norm_num
  have hp2 : β * ‖s • A‖ ≤ β ^ ((1 / 2 : ℝ) + ε₁) := by
    calc β * ‖s • A‖ ≤ β * (s * Real.log β ^ D) := mul_le_mul_of_nonneg_left hna hβ.le
      _ = β ^ (1 / 2 : ℝ) * Real.log β ^ D := by rw [← mul_assoc, hβs]
      _ ≤ β ^ (1 / 2 : ℝ) * β ^ ε₁ := mul_le_mul_of_nonneg_left l1 (Real.rpow_nonneg hβ.le _)
      _ = _ := (Real.rpow_add hβ _ _).symm
  calc C₁ + C₂ * (β * ‖s • A‖) ≤ C₁ * β ^ ((1 / 2 : ℝ) + ε₁) + C₂ * β ^ ((1 / 2 : ℝ) + ε₁) :=
        add_le_add (le_mul_of_one_le_right hC₁ hp1) (mul_le_mul_of_nonneg_left hp2 hC₂)
    _ = (C₁ + C₂) * β ^ ((1 / 2 : ℝ) + ε₁) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

end YMFlow.M456.Proofs.CgmMatrix
