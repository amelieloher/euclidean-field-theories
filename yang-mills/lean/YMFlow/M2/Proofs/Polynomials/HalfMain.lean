module

public import YMFlow.M2.Proofs.Polynomials.Halfway
import YMFlow.Lib.OneStep.PJ2

/-!
# Polynomials, helper: the induction (e.halfway)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {c : ℝ} {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}

/-- `s^i = β^{-i/2}`. -/
theorem s_pow {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} (S : EventSetting F m hm1 c₁ χ₀ D)
    (hβ : 0 < F.βs m) (i : ℕ) : S.s ^ i = F.βs m ^ (-((i : ℝ) / 2)) := by
  unfold EventSetting.s
  rw [← Real.rpow_natCast, ← Real.rpow_mul hβ.le]
  congr 1
  ring

/-- **(e.halfway)** for every order. -/
theorem halfway (hHS : M2.HSEquation.Stmt N ε K) (hGE : M2.GaussEquation.Stmt N ε K)
    (hGA : M2.GaussAverage.Stmt N ε K) (hR : M2.Remainder.Stmt N ε K) (hJ : M2.JensenP.Stmt N ε K)
    (hPB : M2.PolyBridge.Stmt N) (hV : M2.Vertices.Stmt N ε K) (hFl : Fluctuation.Stmt N ε K)
    (hc : 0 < c) (Cj : ℕ → ℝ) (q : ℕ) (u CW : ℝ) (CR : ℝ → ℝ → ℝ) (H : HaarChart N)
    (hc₁ : LogRadius N c₁) (hχ : CutoffSpec χ₀) (hD : 6 ≤ D) (n : ℕ) :
    HalfStmt K c Cj q u CW CR H c₁ χ₀ D n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d ν M hν hM p hp ε₁ hε₁
  have hD0 : 0 ≤ D := by linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨c₀, CΓ, hc₀, hCΓ, hdec⟩ := exists_decay classFact hFl hc Cj CW
  obtain ⟨Cf, Cfar, A₁, hfe⟩ := fe_poly (D := D) hPB K.b d hν hc₀ (C₀ := CΓ) hM hD0
  obtain ⟨Ar, Cr, hon⟩ := onerec hHS c Cj q u CW CR H c₁ hc₁ χ₀ hχ D hD n 0 le_rfl p hp ε₁ hε₁ Cf Cfar
  obtain ⟨A1, h1⟩ := partOne hJ c₁ hc₁ χ₀ hχ D hD
  obtain ⟨C1, hC1⟩ := h1 p hp (D * d + u + 1 + n)
  obtain ⟨KE, hKE0, hKE⟩ := abs_Ef_le hGE hFl hc Cj q u CW CR hD0 d
  have hI := fun i => exists_Q hGE hGA hPB hR hV hFl hc Cj q u CW CR H c₁ χ₀ hD0 n ih d hν hM hp hε₁ i
  choose Ai Ci hIi using hI
  set v := min (u + 1 / 2) (((n : ℝ) + 1) / 2) with hv_def
  refine ⟨max (max (max Ar A1) (max A₁ (Real.exp 2))) (∑ i ∈ Finset.Icc 1 n, |Ai i|),
    max Cr 0 + KE * M * max C1 0 + ∑ i ∈ Finset.Icc 1 n, (|Ci i| + |Ci i|), ?_⟩
  intro W hW F m hm1 S Yset hβ hY hY3 hYo P hP hPn
  -- the floor
  have hβ' := (le_max_left _ _).trans hβ
  have hβAr : Ar ≤ F.βs m := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ'
  have hβA1 : A1 ≤ F.βs m := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ'
  have hβA₁ : A₁ ≤ F.βs m := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ'
  have hβe : Real.exp 2 ≤ F.βs m := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ'
  have hβ0 : 0 < F.βs m := (Real.exp_pos 2).trans_le hβe
  have hβ1 : 1 ≤ F.βs m := (Real.one_le_exp (by norm_num)).trans hβe
  have hL2 : 2 ≤ Real.log (F.βs m) := (Real.le_log_iff_exp_le hβ0).2 hβe
  have hL0 : 0 ≤ Real.log (F.βs m) := by linarith
  have hAi : ∀ i ∈ Finset.Icc 1 n, Ai i ≤ F.βs m := fun i hi =>
    (le_abs_self _).trans ((Finset.single_le_sum (fun j _ => abs_nonneg (Ai j)) hi).trans
      ((le_max_right _ _).trans hβ))
  -- the data
  set Γ := torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m)
  set J := jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel
  set R := remainderR F m hm1.prev (W F m hm1.prev)
  set f := M2.PolyBridge.polyFn P d
  have hW0 := hW.2.2.1 F m hm1.prev
  have hS := covPSDT_data hGE hW F m hm1
  have hsym := gamma_symm_data hGE (W F m hm1.prev 0) hW0 F m hm1
  obtain ⟨hdΓ, hdJ⟩ := hdec (W F m hm1.prev 0) hW0 F m hm1
  have hRc : ContDiff ℝ 1 R := (YMFlow.Lib.Taylor.contDiff_of_smoothSlices
    (hR.2.2.2.2.2.2.2 q c Cj F m hm1.prev (W F m hm1.prev) 0).1).of_le (by norm_num)
  have hB := YMFlow.Lib.Misc.measurable_Bfld hc₁ S
  -- the polynomials `Q_i`
  have hQex := fun i => hIi i W hW F m hm1 S Yset
  have hQex' : ∀ i, ∃ Q : MFam (Link (Torus (F.side m))) (Link (Torus (F.side (m + 1)))) N, 1 ≤ i → i ≤ n →
      Q.DegLE (d + i) ∧
      (∀ (A : Field (Torus (F.side m)) (Lie N)) (B : Field (Torus (F.side (m + 1))) (Lie N)),
        M2.PolyBridge.polyFn Q (d + i) A B =
          MG Γ J (M2.PolyBridge.polyFn (vtx K H q (W F m hm1.prev) (F.side (m + 1)) (F.side m) i) (i + 2))
            f A B) ∧
      normPU (F.law (m + 1) hm1) S.𝒰 p (halfPhi H W S Q (d + i) (n - i)) ≤
        ENNReal.ofReal (Ci i * F.βs m ^ (-min (u + 1 / 2) ((((n - i : ℕ) : ℝ) + 1) / 2) + ε₁)) ∧
      ∀ (A : Field (Torus (F.side m)) (Lie N)) (B : Field (Torus (F.side (m + 1))) (Lie N)),
        (∀ e, inTreeT K.b e → A e = 0) → (∀ e, ‖A e‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7)) →
        (∀ f, ‖B f‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7)) →
        |MG Γ J (fun A' _ => R A') (M2.PolyBridge.polyFn Q (d + i)) A B| ≤ Ci i * F.βs m ^ (-u + ε₁) := by
    intro i
    by_cases h : 1 ≤ i ∧ i ≤ n
    · exact hQex i (hAi i (Finset.mem_Icc.2 h)) hY hY3 hYo P hP hPn
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Q hQ using hQex'
  -- (e.onerecursion)
  have hfe' := hfe (F.side (m + 1)) (F.side m) Γ J P Yset (coarsePt (F.side_succ hm1) S.o) (F.βs m)
    (F.side_succ hm1) hS hsym hdΓ hdJ hP hPn hY hY3 hYo hβA₁
  obtain ⟨-, -, hΨm, hΨ⟩ := hon W hW F m hm1 S hβAr f (continuous_polyFn P d).measurable
    (interpHyp_polyFn F m P d) hfe'.1 hfe'.2
  set E : Field (Torus (F.side (m + 1))) (SU N) → ℝ := fun V =>
    gaussExpT (N := N) Γ (fun Z => f (applyJT J (S.Bfld V) + Z) (S.Bfld V)) with hE_def
  set Ψ : Field (Torus (F.side (m + 1))) (SU N) → ℝ := fun V =>
    S.avg f V - S.avg (fun _ _ => (1 : ℝ)) V * E V +
      S.avg (MG Γ J (fun A' B => ∑ j ∈ Finset.Icc 1 n, S.s ^ j * torusYj K (W F m hm1.prev) H j A' B + R A') f) V
    with hΨ_def
  set T1 : Field (Torus (F.side (m + 1))) (SU N) → ℝ := fun V => (S.avg (fun _ _ => (1 : ℝ)) V - 1) * E V
  set T2 : ℕ → Field (Torus (F.side (m + 1))) (SU N) → ℝ := fun i V =>
    S.s ^ i * halfPhi H W S (Q i) (d + i) (n - i) V
  set T3 : ℕ → Field (Torus (F.side (m + 1))) (SU N) → ℝ := fun i V =>
    S.s ^ i * S.avg (MG Γ J (fun A _ => R A) (M2.PolyBridge.polyFn (Q i) (d + i))) V
  have hid : ∀ V ∈ S.𝒰, halfPhi H W S P d n V =
      Ψ V + T1 V - ∑ i ∈ Finset.Icc 1 n, T2 i V + ∑ i ∈ Finset.Icc 1 n, T3 i V := fun V _ =>
    halfPhi_eq hGE hPB hR hV hc₁ hχ H hW S P hP n Q (fun i h1 h2 => ⟨(hQ i h1 h2).1, (hQ i h1 h2).2.1⟩) V
  -- measurability
  have hΨm' : AEMeasurable Ψ ((F.law (m + 1) hm1).restrict S.𝒰) := hΨm
  have hEm : Measurable E := (measurable_gaussExp_param Γ J f (continuous_polyFn P d)).comp hB
  have hT1m : AEMeasurable T1 ((F.law (m + 1) hm1).restrict S.𝒰) :=
    (((measurable_avg hc₁ hχ S (g := fun _ _ => (1 : ℝ)) measurable_const).sub measurable_const).mul
      hEm).aemeasurable
  have hT2m : ∀ i ∈ Finset.Icc 1 n, AEMeasurable (T2 i) ((F.law (m + 1) hm1).restrict S.𝒰) := fun i hi =>
    ((measurable_halfPhi hGE hR hc₁ hχ H hW S (Q i)
      (hQ i (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2).1 (n - i)).const_mul _).aemeasurable
  have hT3m : ∀ i ∈ Finset.Icc 1 n, AEMeasurable (T3 i) ((F.law (m + 1) hm1).restrict S.𝒰) := fun i hi =>
    ((measurable_avg hc₁ hχ S (continuous_MG_R hS hsym J
      (hQ i (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2).1 hRc).measurable).const_mul _).aemeasurable
  -- the four bounds
  have hbase : ∀ x : ℝ, 0 ≤ F.βs m ^ x := fun x => Real.rpow_nonneg hβ0.le x
  have hvn : v ≤ ((n : ℝ) + 1) / 2 := min_le_right _ _
  have hvu : v ≤ u + 1 / 2 := min_le_left _ _
  have b0 : normPU (F.law (m + 1) hm1) S.𝒰 p Ψ ≤ ENNReal.ofReal (max Cr 0 * F.βs m ^ (-v + ε₁)) := by
    refine hΨ.trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul (le_max_left _ _) (rpow_mono_exp hβ1 ?_) (hbase _) (le_max_right _ _)
    linarith
  have hPsum : ∑ a ∈ Finset.range (d + 1), ∑ s, |P a s| ≤ M :=
    (ENNReal.ofReal_le_ofReal_iff hM).1
      ((ofReal_sum_abs_le_polyLocNorm (posAllT K.b (F.side (m + 1)) (F.side m)) Yset hν.le P d).trans hPn)
  have b1 : normPU (F.law (m + 1) hm1) S.𝒰 p T1 ≤
      ENNReal.ofReal (KE * M * max C1 0 * F.βs m ^ (-v + ε₁)) := by
    have hEb : ∀ V, |E V| ≤ KE * F.βs m ^ (D * d) * M := fun V =>
      (hKE W hW F m hm1 (Real.exp_le_exp.2 (by norm_num) |>.trans hβe) P (S.Bfld V)
        (YMFlow.Lib.OneStep.Bfld_le S hL0 V)).trans
        (mul_le_mul_of_nonneg_left hPsum (by positivity))
    have hmono : normPU (F.law (m + 1) hm1) S.𝒰 p T1 ≤ normPU (F.law (m + 1) hm1) S.𝒰 p
        (fun V => (KE * F.βs m ^ (D * d) * M) * (S.avg (fun _ _ => (1 : ℝ)) V - 1)) :=
      Lib.OneStep.normPU_mono hp0.le S.𝒰_meas fun V _ => by
        simp only [T1]
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ KE * F.βs m ^ (D * d) * M), mul_comm]
        exact mul_le_mul_of_nonneg_right (hEb V) (abs_nonneg _)
    refine hmono.trans ?_
    rw [Lib.OneStep.normPU_const_mul hp0, abs_of_nonneg (by positivity)]
    have h1b := (hC1 F m hm1 S hβA1).2.2
    calc ENNReal.ofReal (KE * F.βs m ^ (D * d) * M) *
          normPU (F.law (m + 1) hm1) S.𝒰 p (fun V => S.avg (fun _ _ => (1 : ℝ)) V - 1)
        ≤ ENNReal.ofReal (KE * F.βs m ^ (D * d) * M) *
            ENNReal.ofReal (max C1 0 * F.βs m ^ (-(D * d + u + 1 + n))) :=
          mul_le_mul' le_rfl (h1b.trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (hbase _))))
      _ = ENNReal.ofReal (KE * M * max C1 0 * (F.βs m ^ (D * d) * F.βs m ^ (-(D * d + u + 1 + n)))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
      _ ≤ ENNReal.ofReal (KE * M * max C1 0 * F.βs m ^ (-v + ε₁)) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
          rw [← Real.rpow_add hβ0]
          refine rpow_mono_exp hβ1 ?_
          have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith
  have b2 : ∀ i ∈ Finset.Icc 1 n, normPU (F.law (m + 1) hm1) S.𝒰 p (T2 i) ≤
      ENNReal.ofReal (|Ci i| * F.βs m ^ (-v + ε₁)) := by
    intro i hi
    obtain ⟨hi1, hin⟩ := Finset.mem_Icc.1 hi
    have hb := (hQ i hi1 hin).2.2.1
    simp only [T2]
    rw [Lib.OneStep.normPU_const_mul hp0, s_pow S hβ0 i, abs_of_nonneg (hbase _)]
    calc ENNReal.ofReal (F.βs m ^ (-((i : ℝ) / 2))) *
          normPU (F.law (m + 1) hm1) S.𝒰 p (halfPhi H W S (Q i) (d + i) (n - i))
        ≤ ENNReal.ofReal (F.βs m ^ (-((i : ℝ) / 2))) * ENNReal.ofReal
            (|Ci i| * F.βs m ^ (-min (u + 1 / 2) ((((n - i : ℕ) : ℝ) + 1) / 2) + ε₁)) :=
          mul_le_mul' le_rfl (hb.trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_abs_self _) (hbase _))))
      _ = ENNReal.ofReal (|Ci i| * (F.βs m ^ (-((i : ℝ) / 2)) *
            F.βs m ^ (-min (u + 1 / 2) ((((n - i : ℕ) : ℝ) + 1) / 2) + ε₁))) := by
          rw [← ENNReal.ofReal_mul (hbase _)]
          congr 1
          ring
      _ ≤ ENNReal.ofReal (|Ci i| * F.βs m ^ (-v + ε₁)) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
          rw [← Real.rpow_add hβ0]
          refine rpow_mono_exp hβ1 ?_
          have := v_le_shift u hin
          linarith
  have b3 : ∀ i ∈ Finset.Icc 1 n, normPU (F.law (m + 1) hm1) S.𝒰 p (T3 i) ≤
      ENNReal.ofReal (|Ci i| * F.βs m ^ (-v + ε₁)) := by
    intro i hi
    obtain ⟨hi1, hin⟩ := Finset.mem_Icc.1 hi
    have hrv := (hQ i hi1 hin).2.2.2
    refine normPU_le S hp fun V _ => ?_
    simp only [T3]
    rw [abs_mul, s_pow S hβ0 i, abs_of_nonneg (hbase _)]
    have hBρ : ∀ f, ‖S.Bfld V f‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7) := fun f =>
      (YMFlow.Lib.OneStep.Bfld_le S hL0 V f).trans (by
        have h1 : Real.log (F.βs m) ^ D ≤ Real.log (F.βs m) ^ (2 * D + 7) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        have h2 : 0 ≤ Real.log (F.βs m) ^ (2 * D + 7) := Real.rpow_nonneg hL0 _
        linarith)
    have havg := abs_avg_le hc₁ hχ S (by linarith) V (M := |Ci i| * F.βs m ^ (-u + ε₁))
      (g := MG Γ J (fun A _ => R A) (M2.PolyBridge.polyFn (Q i) (d + i))) (by positivity)
      fun A hA hAρ => (hrv A (S.Bfld V) hA hAρ hBρ).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (hbase _))
    calc F.βs m ^ (-((i : ℝ) / 2)) * |S.avg (MG Γ J (fun A _ => R A) (M2.PolyBridge.polyFn (Q i) (d + i))) V|
        ≤ F.βs m ^ (-((i : ℝ) / 2)) * (|Ci i| * F.βs m ^ (-u + ε₁)) :=
          mul_le_mul_of_nonneg_left havg (hbase _)
      _ = |Ci i| * (F.βs m ^ (-((i : ℝ) / 2)) * F.βs m ^ (-u + ε₁)) := by ring
      _ ≤ |Ci i| * F.βs m ^ (-v + ε₁) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [← Real.rpow_add hβ0]
          refine rpow_mono_exp hβ1 ?_
          have : (1 : ℝ) ≤ i := by exact_mod_cast hi1
          linarith
  -- assembly
  rw [Lib.OneStep.normPU_congr S.𝒰_meas hid]
  have hsum2 := normPU_sum_le hp (Finset.Icc 1 n) T2 hT2m
  have hsum3 := normPU_sum_le hp (Finset.Icc 1 n) T3 hT3m
  have hA1 : AEMeasurable (fun V => Ψ V + T1 V) ((F.law (m + 1) hm1).restrict S.𝒰) := hΨm'.add hT1m
  have hA2 : AEMeasurable (fun V => ∑ i ∈ Finset.Icc 1 n, T2 i V) ((F.law (m + 1) hm1).restrict S.𝒰) :=
    Finset.aemeasurable_fun_sum _ hT2m
  have hA3 : AEMeasurable (fun V => ∑ i ∈ Finset.Icc 1 n, T3 i V) ((F.law (m + 1) hm1).restrict S.𝒰) :=
    Finset.aemeasurable_fun_sum _ hT3m
  have hstep := (Lib.OneStep.normPU_add_le hp (hA1.sub hA2) hA3).trans (add_le_add ((Lib.OneStep.normPU_sub_le hp hA1 hA2).trans
    (add_le_add (Lib.OneStep.normPU_add_le hp hΨm' hT1m) le_rfl)) le_rfl)
  refine hstep.trans ?_
  have hc2 : ∀ i ∈ Finset.Icc 1 n, 0 ≤ |Ci i| * F.βs m ^ (-v + ε₁) := fun i _ => by positivity
  calc normPU (F.law (m + 1) hm1) S.𝒰 p Ψ + normPU (F.law (m + 1) hm1) S.𝒰 p T1 +
        normPU (F.law (m + 1) hm1) S.𝒰 p (fun V => ∑ i ∈ Finset.Icc 1 n, T2 i V) +
        normPU (F.law (m + 1) hm1) S.𝒰 p (fun V => ∑ i ∈ Finset.Icc 1 n, T3 i V)
      ≤ ENNReal.ofReal (max Cr 0 * F.βs m ^ (-v + ε₁)) +
          ENNReal.ofReal (KE * M * max C1 0 * F.βs m ^ (-v + ε₁)) +
          ∑ i ∈ Finset.Icc 1 n, ENNReal.ofReal (|Ci i| * F.βs m ^ (-v + ε₁)) +
          ∑ i ∈ Finset.Icc 1 n, ENNReal.ofReal (|Ci i| * F.βs m ^ (-v + ε₁)) :=
        add_le_add (add_le_add (add_le_add b0 b1) (hsum2.trans (Finset.sum_le_sum b2)))
          (hsum3.trans (Finset.sum_le_sum b3))
    _ = ENNReal.ofReal ((max Cr 0 + KE * M * max C1 0 + ∑ i ∈ Finset.Icc 1 n, (|Ci i| + |Ci i|)) *
          F.βs m ^ (-v + ε₁)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg hc2, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg hc2),
          ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg hc2)]
        congr 1
        simp only [add_mul, Finset.sum_mul, Finset.sum_add_distrib]
        ring

end YMFlow.M2.Proofs.Polynomials
