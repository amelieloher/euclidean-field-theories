module

public import YMFlow.M2.Proofs.Polynomials.S2RV
public import YMFlow.M2.Proofs.Polynomials.HalfMain
import YMFlow.Lib.OneStep.PJ2

/-!
# Polynomials, helper: Step 2 of l.polynomials (09:281-291) for large `β`

With `G = 𝓜_𝓡 f` and `E[G] = E[G(JB+Z,B)]`, (e.onerecursion) for `G` (`onerec`, `n = 0`, `w = u`; its premises from
`prem_G`) gives `⟨G⟩ = Ψ + ⟨1⟩E[G] - ⟨𝓜_𝓡 G⟩` with `‖Ψ‖_{p,𝒰} ≤ Cβ^{-u-1/2+ε}`, so
`Φ_n - ⟨G⟩ + E[G] = Φ_n - Ψ - (⟨1⟩ - 1)E[G] + ⟨𝓜_𝓡 G⟩`, with (e.halfway) for `Φ_n`, PartOne for `⟨1⟩ - 1`, the bound
of the covariance `E[G]` and `|𝓜_𝓡 G| ≤ Cβ^{-2u+ε}` (`rvertex2`, `2u ≥ u + 1/2`).
-/

@[expose] public section
noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {c : ℝ} {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}

/-- **Step 2 for large `β`**: `‖Φ_n - ⟨𝓜_𝓡 f⟩ + E[𝓜_𝓡 f]‖_{p,𝒰} ≤ C β^{-v+ε}`, given the bound `C_c β^{-u+ε}` of the
covariance `E[𝓜_𝓡 f]` on `𝒰`. -/
theorem step2 (hHS : M2.HSEquation.Stmt N ε K) (hGE : M2.GaussEquation.Stmt N ε K)
    (hGA : M2.GaussAverage.Stmt N ε K) (hR : M2.Remainder.Stmt N ε K) (hJ : M2.JensenP.Stmt N ε K)
    (hPB : M2.PolyBridge.Stmt N) (hV : M2.Vertices.Stmt N ε K) (hFl : Fluctuation.Stmt N ε K)
    (hc : 0 < c) (Cj : ℕ → ℝ) (q : ℕ) {u : ℝ} (hu : 1 / 2 ≤ u) (CW : ℝ) (CR : ℝ → ℝ → ℝ) (H : HaarChart N)
    (hc₁ : LogRadius N c₁) (hχ : CutoffSpec χ₀) (hD : 6 ≤ D) (d : ℕ) {ν : ℝ} (hν : 0 < ν) (n : ℕ) {p : ℝ}
    (hp : 1 ≤ p) {ε₁ : ℝ} (hε₁ : 0 < ε₁) (Cc : ℝ) :
    ∃ A₀ C : ℝ, ∀ W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj,
    M2.OneStepDataWith K q W u CW CR →
    ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (S : EventSetting F m hm1 c₁ χ₀ D)
      (Yset : Finset (Pt (Torus (F.side m)))), A₀ ≤ F.βs m → Yset.Nonempty → Yset.card ≤ 3 →
      (∀ y ∈ Yset, (pdist y (coarsePt (F.side_succ hm1) S.o) : ℝ) ≤ K.b * Real.log (F.βs m) ^ 4) →
      ∀ P : MFam (Link (Torus (F.side m))) (Link (Torus (F.side (m + 1)))) N, P.DegLE d →
      polyLocNorm (posAllT K.b (F.side (m + 1)) (F.side m)) Yset ν P ≤ ENNReal.ofReal 1 →
      (∀ V ∈ S.𝒰, |gaussExpT (N := N) (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
        (fun Z => MG (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
          (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)
          (fun A' _ => remainderR F m hm1.prev (W F m hm1.prev) A') (M2.PolyBridge.polyFn P d)
          (applyJT (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel) (S.Bfld V) + Z)
          (S.Bfld V))| ≤ Cc * F.βs m ^ (-u + ε₁)) →
      normPU (F.law (m + 1) hm1) S.𝒰 p (fun V => halfPhi H W S P d n V -
        S.avg (MG (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
          (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)
          (fun A' _ => remainderR F m hm1.prev (W F m hm1.prev) A') (M2.PolyBridge.polyFn P d)) V +
        gaussExpT (N := N) (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
          (fun Z => MG (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
            (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)
            (fun A' _ => remainderR F m hm1.prev (W F m hm1.prev) A') (M2.PolyBridge.polyFn P d)
            (applyJT (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel) (S.Bfld V) + Z)
            (S.Bfld V))) ≤
        ENNReal.ofReal (C * F.βs m ^ (-min (u + 1 / 2) (((n : ℝ) + 1) / 2) + ε₁)) := by
  have hD0 : 0 ≤ D := by linarith
  have hp0 : 0 < p := by linarith
  have hu0 : 0 ≤ u := by linarith
  obtain ⟨Ah, Ch, hh⟩ := halfway hHS hGE hGA hR hJ hPB hV hFl hc Cj q u CW CR H hc₁ hχ hD n d ν 1 hν
    zero_le_one p hp ε₁ hε₁
  obtain ⟨Cf, Cfar, AG, hG⟩ := prem_G hGE hGA hR hFl hc Cj q hu0 CW CR hD0 d hν
  obtain ⟨Ar, Cr, hon⟩ := onerec hHS c Cj q u CW CR H c₁ hc₁ χ₀ hχ D hD 0 u hu0 p hp ε₁ hε₁ Cf Cfar
  obtain ⟨Av, Cv, hv⟩ := rvertex2 hGE hGA hR hFl hc Cj q hu0 CW CR hD0 d hν hε₁
  obtain ⟨A1, h1⟩ := partOne hJ c₁ hc₁ χ₀ hχ D hD
  obtain ⟨C1, hC1⟩ := h1 p hp (1 / 2)
  set v := min (u + 1 / 2) (((n : ℝ) + 1) / 2) with hv_def
  refine ⟨max (max Ah Ar) (max (max AG Av) (max A1 (Real.exp 2))),
    max Ch 0 + max Cr 0 + max Cc 0 * max C1 0 + max Cv 0, ?_⟩
  intro W hW F m hm1 S Yset hβ hY hY3 hYo P hP hPn hcov
  have hβAh : Ah ≤ F.βs m := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ
  have hβAr : Ar ≤ F.βs m := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ
  have hβAG : AG ≤ F.βs m := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβ
  have hβAv : Av ≤ F.βs m := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβ
  have hβA1 : A1 ≤ F.βs m := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ
  have hβe : Real.exp 2 ≤ F.βs m := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ
  have hβ0 : 0 < F.βs m := (Real.exp_pos 2).trans_le hβe
  have hβ1 : 1 ≤ F.βs m := (Real.one_le_exp (by norm_num)).trans hβe
  have hL2 : 2 ≤ Real.log (F.βs m) := (Real.le_log_iff_exp_le hβ0).2 hβe
  have hL0 : 0 ≤ Real.log (F.βs m) := by linarith
  set Γ := torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m) with hΓ_def
  set J := jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel with hJ_def
  set R := remainderR F m hm1.prev (W F m hm1.prev) with hR_def
  set G := MG Γ J (fun A' _ => R A') (M2.PolyBridge.polyFn P d) with hG_def
  have hW0 := hW.2.2.1 F m hm1.prev
  have hS := covPSDT_data hGE hW F m hm1
  have hsym := gamma_symm_data hGE (W F m hm1.prev 0) hW0 F m hm1
  have hRc : ContDiff ℝ 6 R :=
    YMFlow.Lib.Taylor.contDiff_of_smoothSlices (hR.2.2.2.2.2.2.2 q c Cj F m hm1.prev (W F m hm1.prev) 0).1
  have hGc : Continuous (fun x : Field (Torus (F.side m)) (Lie N) × Field (Torus (F.side (m + 1))) (Lie N) =>
      G x.1 x.2) := continuous_MG_R hS hsym J hP (hRc.of_le (by norm_num))
  obtain ⟨M6, hM6, hb6⟩ := exists_norm_iteratedFDeriv_remainderR_le6 hR F m hm1.prev (W F m hm1.prev)
  have hGI : InterpHyp F m G :=
    interpHyp_MG F m hS hsym J hP (hRc.of_le (by norm_num)) hM6 fun x j hj => hb6 x j (by omega)
  have hYo' : ∀ y ∈ Yset, (pdist y (coarsePt (F.side_succ hm1) S.o) : ℝ) ≤ K.b * Real.log (F.βs m) ^ 4 := hYo
  have hfe := hG W hW F m hm1 Yset (coarsePt (F.side_succ hm1) S.o) hβAG hY hYo' P hP hPn
  obtain ⟨-, -, hΨm, hΨ⟩ := hon W hW F m hm1 S hβAr G hGc.measurable hGI hfe.1 hfe.2
  have hG0 : MG Γ J (fun A' B => ∑ j ∈ Finset.Icc 1 0, S.s ^ j * torusYj K (W F m hm1.prev) H j A' B + R A') G =
      MG Γ J (fun A' _ => R A') G := by
    congr 1
    funext A' B
    simp
  rw [hG0] at hΨm hΨ
  set EG : Field (Torus (F.side (m + 1))) (SU N) → ℝ := fun V =>
    gaussExpT (N := N) Γ (fun Z => G (applyJT J (S.Bfld V) + Z) (S.Bfld V)) with hEG
  set Ψ : Field (Torus (F.side (m + 1))) (SU N) → ℝ := fun V =>
    S.avg G V - S.avg (fun _ _ => (1 : ℝ)) V * EG V + S.avg (MG Γ J (fun A' _ => R A') G) V with hΨ_def
  set T1 : Field (Torus (F.side (m + 1))) (SU N) → ℝ := fun V => (S.avg (fun _ _ => (1 : ℝ)) V - 1) * EG V
    with hT1
  set T3 : Field (Torus (F.side (m + 1))) (SU N) → ℝ := fun V => S.avg (MG Γ J (fun A' _ => R A') G) V
    with hT3
  set Φ : Field (Torus (F.side (m + 1))) (SU N) → ℝ := fun V => halfPhi H W S P d n V - S.avg G V + EG V
    with hΦ
  have hid : ∀ V, Φ V = halfPhi H W S P d n V - Ψ V - T1 V + T3 V := fun V => by
    simp only [hΦ, hΨ_def, hT1, hT3]; ring
  -- measurability
  have hB := YMFlow.Lib.Misc.measurable_Bfld hc₁ S
  have hEGm : Measurable EG := (measurable_gaussExp_param Γ J G hGc).comp hB
  have hHm : Measurable (halfPhi H W S P d n) := measurable_halfPhi hGE hR hc₁ hχ H hW S P hP n
  have hΦm : Measurable Φ := (hHm.sub (measurable_avg hc₁ hχ S hGc.measurable)).add hEGm
  have hT1m : Measurable T1 :=
    ((measurable_avg hc₁ hχ S (g := fun _ _ => (1 : ℝ)) measurable_const).sub measurable_const).mul hEGm
  have hΨm' : AEMeasurable Ψ ((F.law (m + 1) hm1).restrict S.𝒰) := hΨm
  have hT3m : AEMeasurable T3 ((F.law (m + 1) hm1).restrict S.𝒰) := by
    have e : T3 = fun V => Φ V - halfPhi H W S P d n V + Ψ V + T1 V := funext fun V => by rw [hid V]; ring
    rw [e]
    exact ((hΦm.aemeasurable.sub hHm.aemeasurable).add hΨm').add hT1m.aemeasurable
  -- the bounds
  have hbase : ∀ x : ℝ, 0 ≤ F.βs m ^ x := fun x => Real.rpow_nonneg hβ0.le x
  have hvu : v ≤ u + 1 / 2 := min_le_left _ _
  have b0 : normPU (F.law (m + 1) hm1) S.𝒰 p (halfPhi H W S P d n) ≤
      ENNReal.ofReal (max Ch 0 * F.βs m ^ (-v + ε₁)) :=
    (hh W hW F m hm1 S Yset hβAh hY hY3 hYo P hP hPn).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hbase _)))
  have b1 : normPU (F.law (m + 1) hm1) S.𝒰 p Ψ ≤ ENNReal.ofReal (max Cr 0 * F.βs m ^ (-v + ε₁)) := by
    refine hΨ.trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul (le_max_left _ _) (rpow_mono_exp hβ1 ?_) (hbase _) (le_max_right _ _)
    push_cast
    linarith
  have b2 : normPU (F.law (m + 1) hm1) S.𝒰 p T1 ≤
      ENNReal.ofReal (max Cc 0 * max C1 0 * F.βs m ^ (-v + ε₁)) := by
    have hmono : normPU (F.law (m + 1) hm1) S.𝒰 p T1 ≤ normPU (F.law (m + 1) hm1) S.𝒰 p
        (fun V => (max Cc 0 * F.βs m ^ (-u + ε₁)) * (S.avg (fun _ _ => (1 : ℝ)) V - 1)) :=
      Lib.OneStep.normPU_mono hp0.le S.𝒰_meas fun V hV => by
        simp only [hT1]
        rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (le_max_right _ _) (hbase _)), mul_comm]
        exact mul_le_mul_of_nonneg_right ((hcov V hV).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (hbase _))) (abs_nonneg _)
    refine hmono.trans ?_
    rw [Lib.OneStep.normPU_const_mul hp0, abs_of_nonneg (mul_nonneg (le_max_right _ _) (hbase _))]
    have h1b := (hC1 F m hm1 S hβA1).2.2
    calc ENNReal.ofReal (max Cc 0 * F.βs m ^ (-u + ε₁)) *
          normPU (F.law (m + 1) hm1) S.𝒰 p (fun V => S.avg (fun _ _ => (1 : ℝ)) V - 1)
        ≤ ENNReal.ofReal (max Cc 0 * F.βs m ^ (-u + ε₁)) * ENNReal.ofReal (max C1 0 * F.βs m ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul' le_rfl (h1b.trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (hbase _))))
      _ = ENNReal.ofReal (max Cc 0 * max C1 0 * (F.βs m ^ (-u + ε₁) * F.βs m ^ (-(1 / 2 : ℝ)))) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg (le_max_right _ _) (hbase _))]
          congr 1
          ring
      _ ≤ ENNReal.ofReal (max Cc 0 * max C1 0 * F.βs m ^ (-v + ε₁)) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (le_max_right _ _) (le_max_right _ _)))
          rw [← Real.rpow_add hβ0]
          exact rpow_mono_exp hβ1 (by linarith)
  have b3 : normPU (F.law (m + 1) hm1) S.𝒰 p T3 ≤ ENNReal.ofReal (max Cv 0 * F.βs m ^ (-v + ε₁)) := by
    refine normPU_le S hp fun V _ => ?_
    have hBρ : ∀ f, ‖S.Bfld V f‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7) := fun f =>
      (YMFlow.Lib.OneStep.Bfld_le S hL0 V f).trans (by
        have h1 : Real.log (F.βs m) ^ D ≤ Real.log (F.βs m) ^ (2 * D + 7) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        have h2 : 0 ≤ Real.log (F.βs m) ^ (2 * D + 7) := Real.rpow_nonneg hL0 _
        linarith)
    refine abs_avg_le hc₁ hχ S (by linarith) V (mul_nonneg (le_max_right _ _) (hbase _))
      fun A hA hAρ => ?_
    refine (hv W hW F m hm1 Yset (coarsePt (F.side_succ hm1) S.o) hβAv hY hYo' P hP hPn A (S.Bfld V) hA hAρ
      hBρ).trans ?_
    refine mul_le_mul (le_max_left _ _) (rpow_mono_exp hβ1 (by linarith)) (hbase _) (le_max_right _ _)
  -- assembly
  rw [Lib.OneStep.normPU_congr S.𝒰_meas (fun V _ => hid V)]
  have hstep := (Lib.OneStep.normPU_add_le hp ((hHm.aemeasurable.sub hΨm').sub hT1m.aemeasurable) hT3m).trans
    (add_le_add ((Lib.OneStep.normPU_sub_le hp (hHm.aemeasurable.sub hΨm') hT1m.aemeasurable).trans
      (add_le_add (Lib.OneStep.normPU_sub_le hp hHm.aemeasurable hΨm') le_rfl)) le_rfl)
  refine hstep.trans ?_
  have hp1 : 0 ≤ max Ch 0 * F.βs m ^ (-v + ε₁) := mul_nonneg (le_max_right _ _) (hbase _)
  have hp2 : 0 ≤ max Cr 0 * F.βs m ^ (-v + ε₁) := mul_nonneg (le_max_right _ _) (hbase _)
  have hp3 : 0 ≤ max Cc 0 * max C1 0 * F.βs m ^ (-v + ε₁) :=
    mul_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) (hbase _)
  calc normPU (F.law (m + 1) hm1) S.𝒰 p (halfPhi H W S P d n) + normPU (F.law (m + 1) hm1) S.𝒰 p Ψ +
        normPU (F.law (m + 1) hm1) S.𝒰 p T1 + normPU (F.law (m + 1) hm1) S.𝒰 p T3
      ≤ ENNReal.ofReal (max Ch 0 * F.βs m ^ (-v + ε₁)) + ENNReal.ofReal (max Cr 0 * F.βs m ^ (-v + ε₁)) +
          ENNReal.ofReal (max Cc 0 * max C1 0 * F.βs m ^ (-v + ε₁)) +
          ENNReal.ofReal (max Cv 0 * F.βs m ^ (-v + ε₁)) :=
        add_le_add (add_le_add (add_le_add b0 b1) b2) b3
    _ = ENNReal.ofReal ((max Ch 0 + max Cr 0 + max Cc 0 * max C1 0 + max Cv 0) * F.βs m ^ (-v + ε₁)) := by
        rw [← ENNReal.ofReal_add hp1 hp2, ← ENNReal.ofReal_add (add_nonneg hp1 hp2) hp3,
          ← ENNReal.ofReal_add (add_nonneg (add_nonneg hp1 hp2) hp3) (mul_nonneg (le_max_right _ _) (hbase _))]
        congr 1
        ring

end YMFlow.M2.Proofs.Polynomials
