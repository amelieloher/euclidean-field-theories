module

public import SigmaModel.Proofs.FieldLimit.SobolevCoupling.Pairings
public import SigmaModel.Proofs.FieldLimit.SobolevCoupling.Transport
public import SigmaModel.Proofs.FieldLimit.SobolevCoupling.Scales

/-! # FieldSobolevPathCoupling (L8297–L8305)

Use the supplied Fourier factorization on the given paths, compare the finite
profile laws, and glue the two reconstruction errors. The strong bounds
at order `min 1 ε / 2` allow the uniform tail estimate.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal SchwartzMap

namespace SigmaModel

open SobolevCoupling

private theorem fieldRange_of_max {n R : ℕ} {a β₀ β₁ M₀ M₁ β r B : ℝ}
    (hr : IsFieldRange n a (max β₀ β₁) (max M₀ M₁) β R r B) :
    IsFieldRange n a β₀ M₀ β R r B ∧ IsFieldRange n a β₁ M₁ β R r B := by
  exact ⟨⟨(le_max_left _ _).trans hr.1, hr.2.1, hr.2.2.1,
    (le_max_left _ _).trans hr.2.2.2.1, (le_max_left _ _).trans hr.2.2.2.2.1,
    hr.2.2.2.2.2⟩, ⟨(le_max_right _ _).trans hr.1, hr.2.1, hr.2.2.1,
    (le_max_right _ _).trans hr.2.2.2.1, (le_max_right _ _).trans hr.2.2.2.2.1,
    hr.2.2.2.2.2⟩⟩

private theorem reconstruction_coupling {n k : ℕ} {α ε T : ℝ}
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (D : Ω → Amb n) (E : Ω' → Amb n)
    (X : Ω → PathSpace n ε T) (Y : Ω' → PathSpace n ε T)
    (X' : Ω → PathSpace n α T) (Y' : Ω' → PathSpace n α T)
    (V : Ω → ProfilePath n k T) (V' : Ω' → ProfilePath n k T)
    (L : ProfilePath n k T →L[ℝ] PathSpace n ε T)
    {CF b CS CY d : ℝ} (hCF : 1 ≤ CF) (hL : ‖L‖ ≤ CF)
    (hb : 0 ≤ b) (hCS : 0 ≤ CS) (hCY : 0 ≤ CY) (hd : 0 ≤ d)
    (hX : AEMeasurable (fun o => (D o, X o)) P)
    (hY : AEMeasurable (fun o => (E o, Y o)) P')
    (hV : AEMeasurable (fun o => (D o, V o)) P)
    (hV' : AEMeasurable (fun o => (E o, V' o)) P')
    (hXerr : ∀ᵐ o ∂P, ‖X o - L (V o)‖ ≤ b * ‖X' o‖)
    (hYerr : ∀ᵐ o ∂P', ‖Y o - L (V' o)‖ ≤ b * ‖Y' o‖)
    (hX' : ∫⁻ o, ‖X' o‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal CS)
    (hY' : ∫⁻ o, ‖Y' o‖ₑ ^ 2 ∂P' ≤ ENNReal.ofReal CY)
    (hc : CoupledWithin (P.map fun o => (D o, V o)) (P'.map fun o => (E o, V' o)) d) :
    CoupledWithin (P.map fun o => (D o, X o)) (P'.map fun o => (E o, Y o))
      (b * Real.sqrt CS + CF * d + b * Real.sqrt CY) := by
  let : SecondCountableTopology (HNeg n ε) := Bg.HNegSeparable.proof n ε
  let F : Amb n × ProfilePath n k T → Amb n × PathSpace n ε T :=
    fun p => (p.1, L p.2)
  have hF : Measurable F := measurable_fst.prodMk (L.continuous.measurable.comp measurable_snd)
  have hm : AEMeasurable (fun o => (D o, L (V o))) P := hF.comp_aemeasurable hV
  have hm' : AEMeasurable (fun o => (E o, L (V' o))) P' := hF.comp_aemeasurable hV'
  have h₁ := coupledWithin_of_norm_error hCS hX hm (fun _ => rfl) hXerr hX'
  have h₃ := coupledWithin_of_norm_error hCY hY hm' (fun _ => rfl) hYerr hY'
  have h₂ := coupledWithin_map_clm hc L hCF hL
  change CoupledWithin ((P.map fun o => (D o, V o)).map F)
    ((P'.map fun o => (E o, V' o)).map F) _ at h₂
  rw [hF.aemeasurable.map_map_of_aemeasurable hV, hF.aemeasurable.map_map_of_aemeasurable hV']
    at h₂
  change CoupledWithin (P.map fun o => (D o, L (V o)))
    (P'.map fun o => (E o, L (V' o))) _ at h₂
  let calcLaw := Bg.CoupledWithinCalculus.proof.{0, 0, 0, 0}
    (Amb n) (PathSpace n ε T) (PathSpace n ε T)
  have : IsProbabilityMeasure (P.map fun o => (D o, L (V o))) :=
    (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
  have : IsProbabilityMeasure (P'.map fun o => (E o, L (V' o))) :=
    (Measure.isProbabilityMeasure_map_iff hm').2 inferInstance
  have h₁₂ := calcLaw.2.2.2 _ _ _ _ _ (by positivity) (by positivity) h₁ h₂
  exact calcLaw.2.2.2 _ _ _ _ _ (by positivity) (by positivity) h₁₂
    (calcLaw.2.1 _ _ _ h₃)

theorem FieldSobolevPathCoupling.proof : FieldSobolevPathCoupling.Stmt := by
  intro profiles modes bound inc vals spin limit n hn a ha
  obtain ⟨βP, hβP, HP⟩ := profiles n hn a ha
  obtain ⟨βS, _, HS⟩ := bound inc vals n hn a ha
  refine ⟨max βP βS, hβP.trans_le (le_max_left _ _), ?_⟩
  intro h hh T hT ε hε χ hχ hχc
  let α := min 1 ε / 2
  obtain ⟨hα, hα1, hαε⟩ := cutoff_exponent hε
  obtain ⟨CF, A, hCF, hA, HF⟩ := modes n α ε T hα hαε hT χ hχ hχc
  obtain ⟨CP, MP, hMP, HP'⟩ := HP h hh T hT A hA
  obtain ⟨CS, MS, hCS, hMS, HS'⟩ := HS h hh T α hT hα hα1 χ hχ hχc
  obtain ⟨CY, hCY, HY⟩ := limit n hn h hh T α hT hα χ hχ hχc
  let C := CF * (Real.sqrt CS + Real.sqrt CY) + CF * CF * |CP| * CF ^ (5 / 4 : ℝ) + 1
  have hCF0 : 0 < CF := by linarith
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, max MP MS, hC, hMP.trans (le_max_left _ _), ?_⟩
  intro β R _ r B hr Ω _ P _ q hq Ω' _ P' _ E W hd X Y hX hY hXm hYm
  obtain ⟨hrP, hrS⟩ := fieldRange_of_max hr
  let m := fieldMin r B
  have hm : 1 ≤ m := cutoff_scale_one (hMP.trans hrP.2.2.2.1) (hMP.trans hrP.2.2.2.2.1)
  let Λ := m ^ (1 / 4096 : ℝ)
  have hΛ : 1 ≤ Λ := Real.one_le_rpow hm (by norm_num)
  obtain ⟨k, f, L, hf, hk, hL, g, hg, H⟩ := HF Λ hΛ
  obtain ⟨_, V, V', hV, hV', hVm, hVm', hc⟩ := HP' β R r B hrP Ω P q hq Ω' P' E W hd
    k (CF * Λ ^ 10) f hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2
  obtain ⟨X', hX'm, hX'⟩ := (spin n R β r B h hh T Ω P q hq).1 α hα.le χ hχ hχc
  obtain ⟨Y', hY', _, hY'bound⟩ := HY Ω' P' E W hd
  have hX'bound := HS' β R r B hrS Ω P q hq X' hX'm.aemeasurable hX'
  let D (o : Ω) := anchorDir β r B h (fun t => q t o)
  let b := CF * Λ ^ (α - ε)
  let d := |CP| * (CF * Λ ^ 10) * (k : ℝ) ^ (5 / 4 : ℝ) * m ^ (-(1 / 256 : ℝ))
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hd' : 0 ≤ d := by dsimp [d]; positivity
  have hXerr : ∀ᵐ o ∂P, ‖X o - L (V o)‖ ≤ b * ‖X' o‖ := by
    exact ae_of_all _ fun o => H (X o) (X' o) (V o) (spin_support (hX o))
      (spin_pairing_agree (hX o) (hX' o)) (spin_profile_pairing (hX o) (hV o) hg)
  have hYerr : ∀ᵐ o ∂P', ‖Y o - L (V' o)‖ ≤ b * ‖Y' o‖ := by
    filter_upwards [limit_support hd hY, limit_pairing_agree hY hY',
      limit_profile_pairing hd hY hV' hg] with o hs he hp
    exact H (Y o) (Y' o) (V' o) hs he hp
  have hc' : CoupledWithin (P.map fun o => (D o, V o)) (P'.map fun o => (E o, V' o)) d := by
    apply hc.mono_cost
    dsimp [d, m, fieldMin]
    simp [mul_pow, sq_abs]
  have hcouple := reconstruction_coupling D E X Y X' Y' V V' L hCF hL hb hCS.le hCY.le hd'
    hXm hYm hVm hVm' hXerr hYerr hX'bound hY'bound hc'
  apply hcouple.mono_cost
  apply pow_le_pow_left₀ (by positivity) _ 2
  let z := m ^ (-(min 1 ε / 16384))
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have ht : b ≤ CF * z := mul_le_mul_of_nonneg_left (tail_factor hm hε) hCF0.le
  have hp : d ≤ |CP| * CF * CF ^ (5 / 4 : ℝ) * z := by
    dsimp [d]
    calc
      _ = |CP| * CF * (Λ ^ 10 * (k : ℝ) ^ (5 / 4 : ℝ) * m ^ (-(1 / 256 : ℝ))) := by ring
      _ ≤ |CP| * CF * (CF ^ (5 / 4 : ℝ) * z) :=
        mul_le_mul_of_nonneg_left (mode_factor (ε := ε) hm hCF k hk) (by positivity)
      _ = _ := by ring
  change b * Real.sqrt CS + CF * d + b * Real.sqrt CY ≤ C * z
  calc
    _ ≤ (CF * z) * Real.sqrt CS + CF * (|CP| * CF * CF ^ (5 / 4 : ℝ) * z) +
          (CF * z) * Real.sqrt CY := by
      gcongr
    _ ≤ C * z := by
      dsimp [C]
      nlinarith

end SigmaModel
