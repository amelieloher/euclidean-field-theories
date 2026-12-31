module

public import SigmaModel.Statements.Cal.Assembly
public import SigmaModel.Proofs.Cal.MeanStep.Proof
public import SigmaModel.Proofs.Cal.MeanStep.ConstantRun
public import SigmaModel.Proofs.Cal.Support.Step
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# CalRatioBound, P2:L5011–5021
The ratio of the two alignment means, `⌈log² (2+b)⌉` levels above, is positive, does not depend
on the root and the alignment, and differs from one by `b⁻¹`. The mean at the parent level is at
least one half by the bond bounds of the run from a constant field, and the two means differ by
the step error of the signed prediction (CalMeanStep), whose global average is that of the coarse
field. The only open input is `CalBonds.Stmt` (l.cal.bonds, P2:L4828–4865).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace SigmaModel

open Compact Stiff Cal

/-- The long lag times the noise tends to zero, and the lag is small compared with `b`. -/
theorem CalRatioBound.exists_large {K CL : ℝ} (hK : 0 ≤ K) (hCL : 0 < CL) :
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b : ℝ, b₀ ≤ b →
      K * (longLag b : ℝ) * spinNoise b ≤ 1/2 ∧ (longLag b : ℝ) ≤ b / (2*CL) := by
  set T : ℝ := max (max 2 (514*K)) (514*CL) with hT
  have hT2 : 2 ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hTK : 514*K ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hTC : 514*CL ≤ T := le_max_right _ _
  have h16 : (16 : ℝ) ≤ T^4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hT2 4
    norm_num at h
    exact h
  refine ⟨T^4, le_trans (by norm_num) h16, fun b hb => ?_⟩
  have hb16 : (16 : ℝ) ≤ b := h16.trans hb
  have hb0 : 0 ≤ b := le_trans (by norm_num) hb16
  set u : ℝ := Real.sqrt (Real.sqrt b) with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u^2 = Real.sqrt b := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu4 : u^4 = b := by
    rw [show u^4 = (u^2)^2 by ring, hu2, Real.sq_sqrt hb0]
  have hTu : T ≤ u := by
    have h1 : T^2 ≤ Real.sqrt b := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [← pow_mul]
      exact hb
    exact Real.le_sqrt_of_sq_le h1
  have hu1 : 1 ≤ u := le_trans (by norm_num) (hT2.trans hTu)
  have hlag : (longLag b : ℝ) ≤ 257*u := by
    have h1 : (2+b)^((1:ℝ)/8) ≤ 2 * Real.sqrt u := by
      have h2 : 2 + b ≤ (2 * Real.sqrt u)^8 := by
        have h3 : (2 * Real.sqrt u)^8 = 256 * b := by
          rw [mul_pow, show (Real.sqrt u)^8 = ((Real.sqrt u)^2)^4 by ring,
            Real.sq_sqrt hu0, hu4]
          norm_num
        rw [h3]
        linarith only [hb16]
      refine (Real.rpow_le_rpow (by linarith only [hb0]) h2 (by norm_num)).trans (le_of_eq ?_)
      rw [show (1:ℝ)/8 = ((8:ℕ):ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    have h4 : Real.log (2+b) ≤ 16 * Real.sqrt u := by
      refine (Real.log_le_rpow_div (by linarith only [hb0]) (by norm_num : (0:ℝ) < 1/8)).trans ?_
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1/8)]
      linarith only [h1]
    have h5 : 0 ≤ Real.log (2+b) := Real.log_nonneg (by linarith only [hb0])
    have h6 : Real.log (2+b)^2 ≤ 256*u := by
      refine (pow_le_pow_left₀ h5 h4 2).trans (le_of_eq ?_)
      rw [mul_pow, Real.sq_sqrt hu0]
      norm_num
    have h7 := (Nat.ceil_lt_add_one (sq_nonneg (Real.log (2+b)))).le
    unfold longLag logScale
    linarith only [h6, h7, hu1]
  have hK' : 514*K ≤ u := hTK.trans hTu
  have hC' : 514*CL ≤ u := hTC.trans hTu
  refine ⟨?_, ?_⟩
  · unfold spinNoise
    rw [← hu2, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    calc K * (longLag b : ℝ) ≤ K * (257*u) := mul_le_mul_of_nonneg_left hlag hK
      _ = (514*K) * u / 2 := by ring
      _ ≤ u * u / 2 := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK' hu0) two_pos.le
      _ = 1/2 * u^2 := by ring
  · rw [le_div_iff₀ (by positivity)]
    have h1 : u ≤ u^3 := le_self_pow₀ hu1 (by norm_num)
    calc (longLag b : ℝ) * (2*CL) ≤ (257*u) * (2*CL) :=
          mul_le_mul_of_nonneg_right hlag (by positivity)
      _ = (514*CL) * u := by ring
      _ ≤ u^3 * u := mul_le_mul_of_nonneg_right (hC'.trans h1) hu0
      _ = u^4 := by ring
      _ = b := hu4

/-- Strengths within a lag which is small compared with `b` have comparable noise. -/
theorem CalRatioBound.noise_lag_le {b : ℤ → ℝ} {J : ℕ} {H CL : ℝ} (hCL : 0 < CL)
    (hpos : ∀ j : ℕ, j ≤ J → 0 < b j)
    (hlin : ∀ j : ℕ, j ≤ J →
      (H + ((J-j : ℕ) : ℝ))/CL ≤ b j ∧ b j ≤ CL*(H + ((J-j : ℕ) : ℝ)))
    {m h : ℕ} (hmJ : m ≤ J) (hh : (h : ℝ) ≤ b m / (2*CL))
    (j : ℕ) (hj : j ≤ m+h) (hjJ : j ≤ J) :
    spinNoise (b j) ≤ 2*CL * spinNoise (b m) := by
  have hb0 := hpos m hmJ
  have hbj := hpos j hjJ
  set N : ℝ := H + ((J-m : ℕ) : ℝ) with hN
  have hbN : b m ≤ CL * N := (hlin m hmJ).2
  have hhN : (h : ℝ) ≤ N/2 := by
    refine hh.trans ?_
    rw [div_le_iff₀ (by positivity)]
    exact hbN.trans (le_of_eq (by ring))
  have hjN : N/2 ≤ H + ((J-j : ℕ) : ℝ) := by
    have h3 : ((J-m : ℕ) : ℝ) ≤ ((J-j : ℕ) : ℝ) + h := by
      exact_mod_cast (show J-m ≤ (J-j) + h by omega)
    have h5 : (0:ℝ) ≤ ((J-j : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith only [h3, h5, hhN, hN]
  have h6 : N/2 ≤ CL * b j := by
    have h1 := (div_le_iff₀ hCL).mp (hlin j hjJ).1
    rw [mul_comm] at h1
    exact hjN.trans h1
  have h9 : b m ≤ (2*CL)^2 * b j := by
    have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2*CL by positivity)
    have h8 : 0 ≤ CL^2 * b j := mul_nonneg (sq_nonneg _) hbj.le
    have h10 : 2*CL*(N/2) = CL*N := by ring
    have h11 : 2*CL*(CL * b j) = 2*(CL^2 * b j) := by ring
    have h12 : (2*CL)^2 * b j = 4*(CL^2 * b j) := by ring
    linarith only [hbN, h7, h8, h10, h11, h12]
  have h13 : Real.sqrt (b m) ≤ 2*CL * Real.sqrt (b j) := by
    refine (Real.sqrt_le_sqrt h9).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  unfold spinNoise
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀
    (Real.sqrt_pos.mpr hbj) (Real.sqrt_pos.mpr hb0), one_mul]
  exact h13

/-- CalRatioBound from the bond bounds of a reverse run. -/
theorem CalRatioBound.proof_of (h : CalBonds.Stmt) : CalRatioBound.Stmt := by
  have hmean := CalMeanStep.proof_of h
  unfold CalRatioBound.Stmt
  unfold CalBonds.Stmt at h
  unfold CalMeanStep.Stmt at hmean
  refine Cal.forLargeRules_mono ?_ (Cal.forLargeRules_and h hmean)
  rintro r hr ⟨⟨H₁, hH₁, hbonds⟩, H₂, hH₂, hmean⟩
  obtain ⟨H₃, hH₃, hsupport⟩ := CalReverseStepSupport.proof r hr
  have hCL : 0 < r.CL := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨Cb, hCb, hbonds⟩ := hbonds 1 le_rfl
  obtain ⟨Cm, hCm, hmean⟩ := hmean (fun _ => 1) (fun _ _ => one_pos) 1 le_rfl
  obtain ⟨b₁, hb₁, hlarge⟩ := CalRatioBound.exists_large (K := Cb*(1+Cb)*(2*r.CL)) (CL := r.CL)
    (by positivity) hCL
  refine ⟨max (max H₁ H₂) H₃, max b₁ (4*Cm), 2*Cm,
    hH₁.trans ((le_max_left _ _).trans (le_max_left _ _)), hb₁.trans (le_max_left _ _),
    by positivity, fun s hs D hH E hE => ?_⟩
  have hH1 : H₁ ≤ s.H := ((le_max_left _ _).trans (le_max_left _ _)).trans hH
  have hH2 : H₂ ≤ s.H := ((le_max_right _ _).trans (le_max_left _ _)).trans hH
  have hH3 : H₃ ≤ s.H := (le_max_right _ _).trans hH
  have hsup : CalScalarLong.StepSupport E r := by
    intro k V hV
    have h1 := ((hsupport s hs D hH3 hE.1 true k).1 V hV).2
    have h2 := hE.2.2.2.2.1.2.1 k V hV
    exact (congrArg (fun m => m (levelSupport D r.t true k.castSucc)ᶜ) h2).trans h1
  have hclock := hE.1.2.2.2.2.2.2.2.2.2.1
  have hpos : ∀ j : ℕ, j ≤ s.J → 0 < D.b j := hclock.1.2.2.1
  have hlin := hclock.2.2.2.2.1
  have hn : 3 ≤ s.n := by
    rw [hE.1.1]
    exact hr.1
  have : NeZero s.n := ⟨by omega⟩
  let e₀ : Sph s.n := ⟨EuclideanSpace.single 0 1, by simp⟩
  -- the run from a constant field
  have hstart (w : Fin (s.J+1)) (e : Sph s.n) :
      E.restart w (Measure.dirac fun _ => e) = E.givenV w (fun _ => e) := by
    have := CalScalarLong.isMarkov_givenV hE w
    unfold Reference.restart
    exact Measure.dirac_bind (Kernel.measurable _) _
  have hsupp (w : Fin (s.J+1)) (e : Sph s.n) :
      Cal.Supported (Measure.dirac fun _ : s.LevelSite true w => e)
        (levelSupport D r.t true w) := by
    refine ⟨inferInstance, ?_⟩
    have hc : IsClosed (levelSupport D r.t true w) := by
      unfold levelSupport
      exact isClosed_closure
    rw [Measure.dirac_apply' _ hc.measurableSet.compl]
    exact Set.indicator_of_notMem
      (Set.notMem_compl_iff.mpr (CalScalarLong.support_const hr hE w e)) _
  have hzero (w : Fin (s.J+1)) (e : Sph s.n) (q : ℝ≥0) :
      bondLp true w hs (E.restart w (Measure.dirac fun _ => e)) q ≤ 0 := by
    rw [hstart]
    refine Real.iSup_le (fun b => le_of_eq ?_) le_rfl
    have h0 : (fun z : Run s true => chord (z.v w) b) =ᵐ[E.givenV w (fun _ => e)]
        fun _ => (0 : ℝ) := by
      filter_upwards [CalScalarLong.given_level hE w (CalScalarLong.support_const hr hE w e)]
        with z hz
      rw [hz]
      simp [chord]
    unfold euclidLp
    rw [eLpNorm_congr_ae h0]
    simp
  have hone {μ : Measure (Run s true)} {f : Run s true → Amb s.n} {c : ℝ}
      (hf : MemLp f (1 : ℝ≥0∞) μ) (hc : euclidLp μ 1 f ≤ c) : ∫ v, ‖f v‖ ∂μ ≤ c := by
    rw [← lpNorm_one_eq_integral_norm hf.aestronglyMeasurable, ← toReal_eLpNorm]
    exact hc
  -- the two means at the parent level and at the fine level
  have key (i : Fin s.J) (hb : max b₁ (4*Cm) ≤ D.b (i.val+1 : ℕ))
      (hfit : i.val+1+longLag (D.b (i.val+1 : ℕ)) ≤ s.J) :
      ∃ m m' : ℝ, 1/2 ≤ m' ∧ |m' - m| ≤ Cm / D.b (i.val+1 : ℕ) ∧
        ∀ w : Fin (s.J+1), w.val = i.val+1+longLag (D.b (i.val+1 : ℕ)) → ∀ e y,
          alignMean E i.succ w e y = m' ∧ alignMean E i.castSucc w e y = m := by
    set b : ℝ := D.b (i.val+1 : ℕ) with hbdef
    set h : ℕ := longLag b with hhdef
    have hiJ : i.val+1 ≤ s.J := i.isLt
    have hb0 : 0 < b := hpos _ hiJ
    have hh1 : 1 ≤ h := by
      rw [hhdef]
      unfold longLag logScale
      exact Nat.ceil_pos.mpr (pow_pos (Real.log_pos (by linarith only [hb0])) 2)
    let w : Fin (s.J+1) := ⟨i.val+1+h, by omega⟩
    let i' : Fin s.J := ⟨i.val+1, by omega⟩
    have hi' : i'.castSucc = i.succ := Fin.ext rfl
    have hiw : i.succ ≤ w := by
      change i.val+1 ≤ i.val+1+h
      omega
    have hi'w : i'.succ ≤ w := by
      change i.val+1+1 ≤ i.val+1+h
      omega
    obtain ⟨hsmall, hlagb⟩ := hlarge b ((le_max_left _ _).trans hb)
    refine ⟨⟪(e₀ : Amb s.n), CalRatioBound.meanSpin E w e₀ i.castSucc⟫,
      ⟪(e₀ : Amb s.n), CalRatioBound.meanSpin E w e₀ i'.castSucc⟫, ?_, ?_, ?_⟩
    · -- positivity from the bonds of the run from a constant field
      set B : ℝ := Cb*(1+Cb)*(2*r.CL) * spinNoise b with hB
      have hstep (k : Fin s.J) (hk1 : i.val+1 ≤ k.val) (hk2 : k.val+1 ≤ w.val) :
          ‖CalRatioBound.meanSpin E w e₀ k.castSucc -
            CalRatioBound.meanSpin E w e₀ k.succ‖ ≤ B := by
        have hkw : k.succ ≤ w := hk2
        have hb' := hbonds s hs D hH1 E hE w _ (hsupp w e₀)
        have hpar := hb'.2 k hkw
        have hbd := hb'.1 k.succ hkw
        have hz := hzero w e₀ 1
        rw [hstart] at hpar hbd hz
        have hn0 : 0 ≤ spinNoise (D.b (k.val+1 : ℕ)) :=
          inv_nonneg.mpr (Real.sqrt_nonneg _)
        have hbd' : bondLp true k.succ hs (E.givenV w fun _ => e₀) 1 ≤
            Cb * spinNoise (D.b (k.val+1 : ℕ)) := by
          refine hbd.trans ?_
          have h1 : (1/2 : ℝ)^(w.val - k.succ.val) *
              bondLp true w hs (E.givenV w fun _ => e₀) 1 ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) hz
          exact (add_le_add le_rfl h1).trans (le_of_eq (add_zero _))
        refine CalRatioBound.meanSpin_step_parent hE k w e₀ B fun x => ?_
        refine (hone (hpar x).1 (hpar x).2).trans ?_
        have h2 : spinNoise (D.b (k.val+1 : ℕ)) ≤ 2*r.CL * spinNoise b :=
          CalRatioBound.noise_lag_le (b := fun j => D.b j) (H := s.H) hCL hpos
            (fun j hj => (hlin j hj).2) hiJ hlagb (k.val+1)
            (show k.val+1 ≤ i.val+1+h from hk2) (by omega)
        calc Cb * (spinNoise (D.b (k.val+1 : ℕ)) +
              bondLp true k.succ hs (E.givenV w fun _ => e₀) 1)
            ≤ Cb * (spinNoise (D.b (k.val+1 : ℕ)) + Cb * spinNoise (D.b (k.val+1 : ℕ))) :=
              mul_le_mul_of_nonneg_left (add_le_add le_rfl hbd') hCb.le
          _ = Cb*(1+Cb) * spinNoise (D.b (k.val+1 : ℕ)) := by ring
          _ ≤ Cb*(1+Cb) * (2*r.CL * spinNoise b) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = B := by rw [hB]; ring
      have h1 := CalRatioBound.norm_meanSpin_sub_le hr hE w e₀ B (i.val+1) h rfl hstep
        i'.castSucc rfl
      have h3 : (h : ℝ) * B ≤ 1/2 := by
        refine le_trans (le_of_eq ?_) hsmall
        rw [hB]
        ring
      have he : ‖(e₀ : Amb s.n)‖ = 1 := norm_eq_of_mem_sphere e₀
      set μ' := CalRatioBound.meanSpin E w e₀ i'.castSucc with hμ'
      have h4 : |⟪(e₀ : Amb s.n), μ' - e₀⟫| ≤ 1/2 := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [he, one_mul]
        exact h1.trans h3
      rw [inner_sub_right, real_inner_self_eq_norm_sq, he] at h4
      have h5 := (abs_le.mp h4).1
      linarith only [h5]
    · -- the step of the signed prediction
      have hctrl : ControlledStart E r (fun _ => 1) w (Measure.dirac fun _ => e₀) := by
        refine ⟨hsupp w e₀, fun q _ => (hzero w e₀ q).trans ?_⟩
        rw [one_mul]
        exact inv_nonneg.mpr (Real.sqrt_nonneg _)
      have hm := hmean s hs D hH2 E hE w _ hctrl i hiw
      rw [hstart] at hm
      have hnoise : Cm * spinNoise (D.b (i.val+1 : ℕ))^2 = Cm / b := by
        rw [← hbdef, spinNoise, inv_pow, Real.sq_sqrt hb0.le, div_eq_mul_inv]
      have h1 : ‖CalRatioBound.meanSpin E w e₀ i.castSucc -
          CalRatioBound.meanSpin E w e₀ i.succ‖ ≤ Cm / b := by
        refine CalRatioBound.meanSpin_step_predict hr hE hsup i w hiw e₀ _ fun x => ?_
        rw [← hnoise]
        exact hone (hm x).1 (hm x).2
      rw [hi', ← inner_sub_right]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_eq_of_mem_sphere e₀, one_mul, norm_sub_rev]
      exact h1
    · intro w' hw' e y
      obtain rfl : w' = w := Fin.ext hw'
      refine ⟨?_, ?_⟩
      · rw [← hi', CalRatioBound.alignMean_eq hr hE hsup i' w hi'w e y]
        exact CalRatioBound.inner_meanSpin_eq hr hE hsup i' w hi'w e₀ e
      · rw [CalRatioBound.alignMean_eq hr hE hsup i w hiw e y]
        exact CalRatioBound.inner_meanSpin_eq hr hE hsup i w hiw e₀ e
  -- the ratio
  have hz (i : Fin s.J) : ∃ z : ℝ, 0 < z ∧
      |1-z| ≤ min (1/2) (2*Cm / D.b (i.val+1 : ℕ)) ∧
      (D.b (i.val+1 : ℕ) < max b₁ (4*Cm) ∨ s.J < i.val+1+longLag (D.b (i.val+1 : ℕ)) → z = 1) ∧
      (max b₁ (4*Cm) ≤ D.b (i.val+1 : ℕ) → ∀ w : Fin (s.J+1),
        w.val = i.val+1+longLag (D.b (i.val+1 : ℕ)) → ∀ e y,
          0 < alignMean E i.succ w e y ∧
            z * alignMean E i.succ w e y = alignMean E i.castSucc w e y) := by
    have hb0 : 0 < D.b (i.val+1 : ℕ) := hpos _ i.isLt
    by_cases hcase : max b₁ (4*Cm) ≤ D.b (i.val+1 : ℕ) ∧
        i.val+1+longLag (D.b (i.val+1 : ℕ)) ≤ s.J
    · obtain ⟨m, m', hm', hdiff, hali⟩ := key i hcase.1 hcase.2
      have hm0 : 0 < m' := lt_of_lt_of_le (by norm_num) hm'
      have h4 : 4*Cm ≤ D.b (i.val+1 : ℕ) := (le_max_right _ _).trans hcase.1
      have h1 : |1 - m/m'| ≤ 2 * (Cm / D.b (i.val+1 : ℕ)) := by
        have h2 : 1 - m/m' = (m' - m)/m' := by
          rw [sub_div, div_self hm0.ne']
        rw [h2, abs_div, abs_of_pos hm0, div_le_iff₀ hm0]
        have h3 : 0 ≤ Cm / D.b (i.val+1 : ℕ) := (div_pos hCm hb0).le
        have h5 := mul_le_mul_of_nonneg_left hm' (mul_nonneg two_pos.le h3)
        exact hdiff.trans (le_trans (le_of_eq (by ring)) h5)
      have h6 : 2 * (Cm / D.b (i.val+1 : ℕ)) ≤ 1/2 := by
        rw [mul_div_assoc', div_le_iff₀ hb0]
        linarith only [h4]
      have h7 : 0 < m/m' := by
        have h8 := (abs_le.mp (h1.trans h6)).2
        linarith only [h8]
      refine ⟨m/m', h7, le_min (h1.trans h6) (h1.trans (le_of_eq (by ring))), ?_, ?_⟩
      · rintro (h | h)
        · exact absurd hcase.1 (not_le.mpr h)
        · exact absurd hcase.2 (not_le.mpr h)
      · intro _ w hw e y
        obtain ⟨h1', h2'⟩ := hali w hw e y
        rw [h1', h2']
        exact ⟨hm0, div_mul_cancel₀ m hm0.ne'⟩
    · refine ⟨1, one_pos, ?_, fun _ => rfl, fun hb w hw => ?_⟩
      · rw [sub_self, abs_zero]
        exact le_min (by norm_num) (div_nonneg (by positivity) hb0.le)
      · refine absurd ⟨hb, ?_⟩ hcase
        rw [← hw]
        exact Nat.lt_succ_iff.mp w.isLt
  choose z hz using hz
  exact ⟨z, hz⟩

end SigmaModel
