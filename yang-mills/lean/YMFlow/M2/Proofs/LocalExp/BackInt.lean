module

public import YMFlow.M2.Statements.Main
public import YMFlow.M2.Proofs.LocalExp.StepAlg
public import YMFlow.M2.Proofs.LocalExp.Moments

/-!
# p.local, Step 3 (12:350): l.backstep for expectations

`|E[P(B_{m'})] - E[𝒮_{m'}[s',ϱ']P(B_{m'+1})]| ≤ C β_m^{-q-7/4}` for `‖P‖°_ν ≤ C₀`: the case `p = 1`,
`ε = 1/4` of l.backstep, for `P/M` with an integer `M ≥ C₀` (`stepMap_natsmul`).
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace YMFlow.M2.Proofs.LocalExp

open YMFlow M2 YMFlow.Lib.Poly

variable {N : ℕ} {ε : ℝ}

theorem stepMap_good (K : Construction N ε) (H : HaarChart N) {n : ℕ} (Fd : PertFlow K n) (hT : TPF N)
    (hB : M2.FormalZ.PartBound K) (hA : M2.FormalZ.PartAlg K) {P : ZPoly N} {D : ℕ} (hP : Good P D)
    (m' : ℕ) (s ϱ : ℝ) : Good (stepMap K H n Fd.W m' s ϱ P) (D + n) := by
  rw [stepMap_eq]
  refine Good.sum _ fun k hk => Good.sum _ fun j hj => ?_
  simp only [mem_range] at hk hj
  exact ((good_avg K H Fd hB hA (good_compWPoly hT hP k) m' j).dsc _).mono (by omega)

/-- `|E f(U) - E g(V)| ≤ ‖E[f(U)|V] - g(V)‖_{L¹}` under the joint law. -/
theorem tower_le {K : Construction N ε} (Fl : Flow K) (m' : ℕ) (hm1 : Fl.Def (m' + 1))
    (hfst : (Fl.jointLaw m' hm1).map Prod.fst = Fl.law m' hm1.prev)
    [IsProbabilityMeasure (Fl.jointLaw m' hm1)]
    {f : Field (Torus (Fl.side m')) (SU N) → ℝ} {g : Field (Torus (Fl.side (m' + 1))) (SU N) → ℝ}
    (hfm : Measurable f) (hgm : Measurable g)
    (hf : Integrable (fun p => f p.1) (Fl.jointLaw m' hm1))
    (hg : Integrable (fun p => g p.2) (Fl.jointLaw m' hm1)) {b : ℝ} (hb : 0 ≤ b)
    (h : eLpNorm (fun p => Fl.condNext m' hm1 f p - g p.2) 1 (Fl.jointLaw m' hm1) ≤ ENNReal.ofReal b) :
    |(∫ U, f U ∂(Fl.law m' hm1.prev)) - ∫ V, g V ∂(Fl.law (m' + 1) hm1)| ≤ b := by
  have hc : Integrable (Fl.condNext m' hm1 f) (Fl.jointLaw m' hm1) := integrable_condExp
  have hcond := Fl.condNext_setIntegral m' hm1 f hf (T := Set.univ) MeasurableSet.univ
  rw [Set.preimage_univ, Measure.restrict_univ] at hcond
  rw [← hfst, ← Flow.jointLaw_snd Fl m' hm1, integral_map measurable_fst.aemeasurable
    hfm.aestronglyMeasurable, integral_map measurable_snd.aemeasurable hgm.aestronglyMeasurable, ← hcond,
    ← integral_sub hc hg, ← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans ?_
  refine ENNReal.toReal_le_of_le_ofReal hb (le_trans (le_of_eq ?_) h)
  rw [eLpNorm_one_eq_lintegral_enorm]
  exact lintegral_congr fun p => ofReal_norm _

/-- **l.backstep for expectations** (12:350). -/
theorem backstep_int (K : Construction N ε) (hBM : BackstepM.Stmt N ε K) (q : ℕ)
    (Fd : PertFlow K (2 * q + 3)) (H : HaarChart N) {c₁ : ℝ} (hc₁ : LogRadius N c₁) (hT : TPF N)
    (hB : M2.FormalZ.PartBound K) (hA : M2.FormalZ.PartAlg K) (hL : M2.FormalZ.PartLin K)
    {ν C₀ : ℝ} (hν : 0 < ν) : ∃ Cb B₀ : ℝ, 0 ≤ Cb ∧
      ∀ X₀ : Lie N, ‖X₀‖ = 1 → ∀ (Fl : Flow K) (m m' : ℕ), B₀ ≤ Fl.βs m → m ≤ m' →
      ∀ hm1 : Fl.Def (m' + 1), Fl.βs m / 2 ≤ Fl.βs (m' + 1) →
      (Fl.jointLaw m' hm1).map Prod.fst = Fl.law m' hm1.prev →
      ∀ P : ZPoly N, P.DegLE (2 * q + 3) → P.IsSymm → ZPoly.wnorm ν P ≤ ENNReal.ofReal C₀ →
        |(∫ U, P.eval (Bfield (Fl.βs m') c₁ X₀ (cubeRadius Fl m) U) ∂(Fl.law m' hm1.prev)) -
          ∫ V, (stepMap K H (2 * q + 3) Fd.W m' (Fl.βs m' ^ (-(1 / 2 : ℝ)))
            (Real.sqrt (Fl.βs m' / Fl.βs (m' + 1))) P).eval
              (Bfield (Fl.βs (m' + 1)) c₁ X₀ (cubeRadius Fl m) V) ∂(Fl.law (m' + 1) hm1)| ≤
          Cb * Fl.βs m ^ (-((q : ℝ) + 7 / 4)) := by
  obtain ⟨C, hC, hbody⟩ := hBM q Fd H c₁ hc₁ ν (1 / 4) 1 hν (by norm_num) le_rfl (2 * q + 3)
  obtain ⟨M, hM⟩ := exists_nat_ge (max C₀ 1)
  have hM1 : (1 : ℝ) ≤ M := (le_max_right _ _).trans hM
  have hM0 : (0 : ℝ) < M := by linarith
  refine ⟨M * C, max C 1, by positivity, ?_⟩
  intro X₀ hX₀ Fl m m' hβ hmm hm1 hhalf hfst P hPd hPs hPn
  have hPne : ZPoly.wnorm ν P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hPn
  have hG : Good P (2 * q + 3) := ⟨hPd, hPs, ν, hν, hPne⟩
  set P' : ZPoly N := (M : ℝ)⁻¹ • P with hP'
  have hG' : Good P' (2 * q + 3) := hG.smul _
  have hPP : P = (M : ℝ) • P' := by rw [hP', smul_smul, mul_inv_cancel₀ hM0.ne', one_smul]
  have hP'n : ZPoly.wnorm ν P' ≤ 1 := by
    refine (wnorm_smul_le ν _ P).trans ((mul_le_mul' le_rfl hPn).trans ?_)
    rw [← enorm_eq_nnnorm, Real.enorm_eq_ofReal (by positivity), ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one,
      inv_mul_le_iff₀ hM0, mul_one]
    exact (le_max_left _ _).trans hM
  obtain ⟨hpr, h1, h2, -, -, h3⟩ := hbody X₀ hX₀ Fl m m' ((le_max_left _ _).trans hβ) hmm hm1 hhalf P'
    hG'.1 hG'.2.1 hP'n
  haveI := hpr
  rw [ENNReal.ofReal_one] at h1 h2 h3
  set s' := Fl.βs m' ^ (-(1 / 2 : ℝ))
  set ϱ' := Real.sqrt (Fl.βs m' / Fl.βs (m' + 1))
  have hGS := stepMap_good K H Fd hT hB hA hG' m' s' ϱ'
  obtain ⟨hSd, hSs, ν', hν', hSn⟩ := hGS
  have hβ0 : 0 ≤ Fl.βs m := by linarith [(le_max_right _ _).trans hβ]
  have key := tower_le Fl m' hm1 hfst
    (measurable_zeval hc₁ (Fl.βs m') X₀ (cubeRadius Fl m) hG'.1 hG'.2.1 hν.le
      (ne_top_of_le_ne_top ENNReal.one_ne_top hP'n))
    (measurable_zeval hc₁ (Fl.βs (m' + 1)) X₀ (cubeRadius Fl m) hSd hSs hν'.le hSn)
    (memLp_one_iff_integrable.1 h1) (memLp_one_iff_integrable.1 h2)
    (mul_nonneg hC.le (Real.rpow_nonneg hβ0 _)) h3
  rw [hPP, stepMap_natsmul K H Fd hT hL hG']
  simp only [eval_smul_LocalCoeff, integral_const_mul]
  rw [← mul_sub, abs_mul, abs_of_pos hM0, mul_assoc]
  refine mul_le_mul_of_nonneg_left (key.trans (le_of_eq ?_)) hM0.le
  congr 2
  push_cast; ring

end YMFlow.M2.Proofs.LocalExp
