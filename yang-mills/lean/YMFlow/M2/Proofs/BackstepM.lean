module

public import YMFlow.Lib.OneStep.XM1
public import YMFlow.M2.Proofs.BackstepM.Final

/-!
# l.backstep (Lemma 12.2): one step backwards

The proof of 12:144-192. The event setting at the level `m'` with `D = 10` and the cube of radius
`R = ⌈(log β_m)^6⌉` (`Setting`, Step 1); on the support of the cut-off `P(B_{m'}) = Σ_k s^k f̃_k(A)` up to
`β_m^{-(n+1)/2+ε₁}` (`Step2`, l.treepoly (ii)); `𝓔_V[f̃_k]` is the sum of the formal averages of level `m'` (`Step3`,
`Scale`: l.polynomials, x.formaltorus, (e.formalbound)); the collection on `𝒰` (`Point`, `NormU`, with x.jensen
for the bad event) and the passage to the joint law (`Final`). Here the constants are chosen and the statements
about the domain (degree, finite norm, `L^p`) are collected.
-/

public section

namespace YMFlow.M2.Proofs.BackstepM

open MeasureTheory Filter YMFlow M2 YMFlow.Lib.Misc YMFlow.Lib.OneStep
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The lemma for any order `n` of the perturbative flow. -/
theorem main (hPo : Polynomials.Stmt N ε K) (hE : Energy.Orders N ε K) (hFZ : FormalZ.Stmt N ε K)
    (hFT : FormalTorus.Stmt N ε K) (hTP : TreePolyN.Stmt N) (hTG : TreeGauge.Stmt N) (hJ : JensenP.PartBad N ε K)
    (hCL : CondLaw.PartA N ε K) (hTa : Tail.Stmt N ε K) (hSi : Side.Stmt N ε K) {n : ℕ}
    (Fd : PertFlow K n) (H : HaarChart N) {c₁ : ℝ} (hc : LogRadius N c₁)
    {ν ε₁ p : ℝ} (hν : 0 < ν) (hε : 0 < ε₁) (hp : 1 ≤ p) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X₀ : Lie N, ‖X₀‖ = 1 → ∀ (F : Flow K) (m m' : ℕ), C ≤ F.βs m → m ≤ m' →
      ∀ hm1 : F.Def (m' + 1), F.βs m / 2 ≤ F.βs (m' + 1) →
      ∀ P : ZPoly N, P.DegLE d → P.IsSymm → ZPoly.wnorm ν P ≤ 1 →
      ∀ S𝒫 : ZPoly N, S𝒫 = stepMap K H n Fd.W m' (F.βs m' ^ (-(1 / 2 : ℝ)))
        (Real.sqrt (F.βs m' / F.βs (m' + 1))) P →
      IsProbabilityMeasure (F.jointLaw m' hm1) ∧
      MemLp (fun pr => P.eval (Bfield (F.βs m') c₁ X₀ (cubeRadius F m) pr.1)) (ENNReal.ofReal p)
        (F.jointLaw m' hm1) ∧
      MemLp (fun pr => S𝒫.eval (Bfield (F.βs (m' + 1)) c₁ X₀ (cubeRadius F m) pr.2)) (ENNReal.ofReal p)
        (F.jointLaw m' hm1) ∧
      S𝒫.DegLE (d + n) ∧ S𝒫.HasFiniteNorm ∧
      eLpNorm (fun pr => F.condNext m' hm1
          (fun U => P.eval (Bfield (F.βs m') c₁ X₀ (cubeRadius F m) U)) pr -
        S𝒫.eval (Bfield (F.βs (m' + 1)) c₁ X₀ (cubeRadius F m) pr.2))
        (ENNReal.ofReal p) (F.jointLaw m' hm1) ≤
      ENNReal.ofReal (C * F.βs m ^ (-((n : ℝ) + 1) / 2 + ε₁)) := by
  obtain ⟨χ₀, hχ⟩ := exists_cutoffSpec
  obtain ⟨cB, A₁, hcB, hA₁, hset⟩ := exists_setting hTa hSi hTG hc χ₀
  obtain ⟨A₂, C₂, hC₂, hnorm⟩ := diffV_norm hPo hE hFZ hFT hTP hTG hJ hCL Fd H hc hχ d hν hp hε
  obtain ⟨ν₁, C₁, hν₁, hC₁, hU⟩ := exists_unif hTP hFZ.1 hFZ.2.1 Fd hν d
  set Cs : ℝ := ((n : ℝ) + 1) * (((n : ℝ) + 1) * (2 ^ (d + n) * C₁)) with hCs
  have hCs0 : 0 ≤ Cs := by positivity
  set a : ℝ := -((n : ℝ) + 1) / 2 + ε₁ with ha
  have hp0 : 0 < p := by linarith
  obtain ⟨A₃, hA₃⟩ := eventually_atTop.1
    (ev_compl (c := cB / p) (by positivity) (1 + Cs) (by positivity) (d + n) (-a))
  refine ⟨max (C₂ + 1) (max A₁ (max A₂ A₃)), lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun X₀ hX F m m' hx hmm hm1 hhalf P hd hS hP S𝒫 hS𝒫 => ?_⟩
  set C := max (C₂ + 1) (max A₁ (max A₂ A₃)) with hCdef
  have hx1 : A₁ ≤ F.βs m := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx2 : A₂ ≤ F.βs m :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hx
  have hx3 : A₃ ≤ F.βs m :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hx
  obtain ⟨hL10, S, hG⟩ := hset X₀ hX F m m' hx1 hmm hm1 hhalf
  have hβα : F.βs (m' + 1) ≤ F.βs m' := YMFlow.Lib.OneStep.beta_succ_le F hm1
  have hαx : F.βs m' ≤ F.βs m := YMFlow.Lib.OneStep.beta_le_of_le F hmm hm1.prev
  have hx10 : 10 ≤ F.βs m := hA₁.trans hx1
  have hP' : ZPoly.wnorm ν P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hP
  have hϱ : Real.sqrt (F.βs m' / F.βs (m' + 1)) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ (by linarith)]
    linarith
  obtain ⟨hSn, hSs⟩ := stepMap_wnorm_le Fd hC₁ hU H m' hd hS hP
    (s := F.βs m' ^ (-(1 / 2 : ℝ))) (Real.rpow_nonneg (by linarith) _)
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)) (Real.sqrt_nonneg _) hϱ
  have hSd := stepMap_degLE hTP hFZ.2.1 H n Fd.W m' (F.βs m' ^ (-(1 / 2 : ℝ)))
    (Real.sqrt (F.βs m' / F.βs (m' + 1))) hν hd hS hP'
  haveI hPJ := isProb_joint F m' hm1
  haveI := isProbabilityMeasure_law F (m' + 1) hm1
  have hb1 : ∀ U : Field (Torus (F.side m')) (SU N),
      |P.eval (Bfield (F.βs m') c₁ X₀ S.RY U)| ≤ (1 + 2 * Real.sqrt (F.βs m')) ^ d := fun U =>
    (eval_Bfield_le hc hX hd hS hν.le zero_le_one (hP.trans (by simp)) _ _ U).trans (by rw [one_mul])
  have hb2 := fun V : Field (Torus (F.side (m' + 1))) (SU N) =>
    eval_Bfield_le hc hX hSd hSs hν₁.le hCs0 hSn (F.βs (m' + 1)) S.RY V
  have hme := measurable_diffV hCL H Fd F m' hm1 hc X₀ S.RY hd hb1 hSd
  have hbd : ∀ V, |diffV H Fd F m' hm1 c₁ X₀ S.RY P V| ≤
      (1 + Cs) * (1 + 2 * Real.sqrt (F.βs m')) ^ (d + n) := fun V => by
    refine (diffV_le_bound hCL H Fd F m' hm1 c₁ X₀ S.RY P hb1 hb2 V).trans ?_
    have hsq := Real.sqrt_le_sqrt hβα
    have hsq0 := Real.sqrt_nonneg (F.βs (m' + 1))
    have g1 : (1 + 2 * Real.sqrt (F.βs m')) ^ d ≤ (1 + 2 * Real.sqrt (F.βs m')) ^ (d + n) :=
      pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _)
    have g2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (show 1 + 2 * Real.sqrt (F.βs (m' + 1)) ≤ 1 + 2 * Real.sqrt (F.βs m') by linarith) (d + n)) hCs0
    rw [add_mul, one_mul]
    exact add_le_add g1 g2
  rw [hS𝒫, ← hG.RY_eq]
  refine ⟨hPJ, ?_, ?_, hSd, ⟨ν₁, hν₁, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hSn⟩, ?_⟩
  · exact MemLp.of_bound ((measurable_eval_Bfield hc _ X₀ S.RY hd).comp measurable_fst).aestronglyMeasurable _
      (Eventually.of_forall fun pr => hb1 pr.1)
  · exact MemLp.of_bound ((measurable_eval_Bfield hc _ X₀ S.RY hSd).comp measurable_snd).aestronglyMeasurable _
      (Eventually.of_forall fun pr => hb2 pr.2)
  · rw [eLpNorm_joint hCL H Fd F m' hm1 hc X₀ S.RY hd hb1 hme]
    refine (eLpNorm_le_normPU_add _ S.𝒰_meas prob_le_one hp hme.aestronglyMeasurable hbd).trans ?_
    have hxa : 0 ≤ F.βs m ^ a := Real.rpow_nonneg (by linarith) _
    have h3 := hA₃ _ hx3 _ hαx
    rw [neg_neg] at h3
    refine (add_le_add (hnorm F m m' hm1 X₀ cB S hX hG hx2 hL10 (hhalf.trans hβα) hαx P hd hS hP)
      (compl_term hp0 hG.prob_compl h3)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) hxa, ← add_one_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hxa)

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.Energy.Stmt N ε K) → (_root_.YMFlow.M2.Polynomials.Stmt N ε K) →
    (_root_.YMFlow.M2.TreePolyN.Stmt N) → (_root_.YMFlow.M2.BypartsP.Stmt N ε K) →
    (_root_.YMFlow.M2.Perturbative.Stmt N ε K) → (_root_.YMFlow.M2.FlowSeries.Stmt N ε K) →
    (_root_.YMFlow.M2.JensenP.Stmt N ε K) → (_root_.YMFlow.M2.FormalZ.Stmt N ε K) →
    (_root_.YMFlow.M2.FormalTorus.Stmt N ε K) → (_root_.YMFlow.SmallFine.Stmt N ε K) →
    (_root_.YMFlow.Fluctuation.Stmt N ε K) → (_root_.YMFlow.Tail.Stmt N ε K) →
    (_root_.YMFlow.Side.Stmt N ε K) → (_root_.YMFlow.TreeGauge.Stmt N) →
    (_root_.YMFlow.CondLaw.Stmt N ε K) → _root_.YMFlow.M2.BackstepM.Stmt N ε K := by
  intro N ε K hE hPo hTP _ _ _ hJ hFZ hFT _ _ hTa hSi hTG hCL q Fd H c₁ hc ν ε₁ p hν hε hp d
  obtain ⟨C, hC, h⟩ := main hPo hE.1 hFZ hFT hTP hTG hJ.2.2 hCL.1 hTa hSi Fd H hc hν hε hp d
  exact ⟨C, hC, fun X₀ hX F m m' hx hmm hm1 hhalf P hd hS hP =>
    h X₀ hX F m m' hx hmm hm1 hhalf P hd hS hP _ rfl⟩

end YMFlow.M2.Proofs.BackstepM
