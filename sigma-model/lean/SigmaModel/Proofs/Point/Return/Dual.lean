module

public import SigmaModel.Proofs.Point.Return.Pairing
public import SigmaModel.Proofs.Field.Dual.Conditional
public import SigmaModel.Proofs.Bg.Forms.GradientFibre.KernelLimits
public import SigmaModel.Proofs.Bg.Laws.Tower.Tower

/-! # PointReturnDual (L7589–L7594). -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.PointReturn

open FormCalc Bg

variable {n R : ℕ} {β s : ℝ} {Q : Finset (Site R R)}
local notation "Ω" => Config (Site R R) n

private theorem ae_memLp_glue {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {μ : Measure Ω}
    (hn : 0 < n) (hμ : μ.bind (condUpdate β Q) = μ)
    (f : Ω → E) (hf : Measurable f) (hL : MemLp f 2 μ) :
    ∀ᵐ η ∂μ, MemLp (fun q => f (glue Q q η)) 2 (condLaw β Q η) := by
  obtain ⟨K, _, hKe⟩ := CondUpdateKernel.proof n R R hn β Q
  have hK : K ∘ₘ μ = μ := by
    change μ.bind (fun η => K η) = μ
    simpa only [hKe] using hμ
  filter_upwards [ae_memLp_two_kernel K hf (hK.symm ▸ hL)] with η hη
  rw [hKe, condUpdate] at hη
  exact hη.comp_of_map (continuous_glue Q η).measurable.aemeasurable

private theorem scalar_pairing {ι : Type} [Fintype ι] {ν : Measure (Config ι n)}
    [IsFiniteMeasure ν] (hβ : 0 < β) (e : Config ι n → ℝ) (he : MemLp e 2 ν)
    (G : LocalFun ι n) (hG : ∫ q, ‖G.val q‖ ^ 2 ∂ν ≤ 1) :
    ENNReal.ofReal ‖∫ q, (e q : ℂ) * G.val q ∂ν‖ ≤ eLpNorm e 2 ν := by
  let v (q : Config ι n) : EuclideanSpace ℂ Unit := WithLp.toLp 2 fun _ => (e q : ℂ)
  have hv : MemLp v 2 ν := MemLp.of_eval_piLp fun _ => he.ofReal
  have h := PointDual.pairing_le ν β 0 hβ hv (fun _ : Unit => G)
  have heq : eLpNorm v 2 ν = eLpNorm e 2 ν := by
    apply eLpNorm_congr_norm_ae hv.aestronglyMeasurable he.aestronglyMeasurable
    filter_upwards [] with q
    simp [v, PiLp.norm_eq_of_L2, Real.sqrt_sq_eq_abs]
  rw [heq] at h
  have henergy : pointTestEnergy ν β 0 (fun _ : Unit => G) ≤ 1 := by
    simpa [pointTestEnergy] using hG
  have h' : pointTestPairing ν v (fun _ : Unit => G) ≤ eLpNorm e 2 ν := by
    refine h.trans ?_
    apply mul_le_of_le_one_right'
    simpa only [← ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (Real.sqrt_le_one.mpr henergy)
  simpa [pointTestPairing, v, Complex.star_def] using h'

private theorem dual_test_bound [NeZero R] (hn : 0 < n) (hβ : 0 < β) (hs : 0 < s)
    (f e : Ω → ℝ) (V : Ω → Site R R → Amb n) (η : Ω)
    (he : MemLp (fun q => e (glue Q q η)) 2 (condLaw β Q η))
    (hV : MemLp (fun q => V (glue Q q η)) 2 (condLaw β Q η))
    (hw : ∀ G : LocalFun Q n,
      (∫ q, (f (glue Q q η) : ℂ) * G.val q ∂condLaw β Q η) =
        (∫ q, ∑ x : Q, ∑ k, (V (glue Q q η) x k : ℂ) * G.grad q x k ∂condLaw β Q η) -
        ∫ q, (e (glue Q q η) : ℂ) * G.val q ∂condLaw β Q η)
    (G : Unit → LocalFun Q n)
    (hG : pointTestEnergy (condLaw β Q η) β s G ≤ 1) :
    pointTestPairing (condLaw β Q η)
      (fun q => (WithLp.toLp 2 fun _ : Unit => (f (glue Q q η) : ℂ) :
        EuclideanSpace ℂ Unit)) G ≤
      ENNReal.ofReal (β.sqrt / s) *
        ENNReal.ofReal (pointProjectionNorm β Q (fun q => oneArr fun x k => V q x k) η) +
        eLpNorm (fun q => e (glue Q q η)) 2 (condLaw β Q η) := by
  classical
  let ν := condLaw β Q η
  have : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw hn β Q η
  let U := fun q : Ω => oneArr fun x k => V q x k
  let W := boxArr Q U η
  have hW : MemLp (fun q => arr (W q)) 2 ν := by
    apply MemLp.of_eval_piLp
    intro I
    simpa [arr, W, boxArr, U, oneArr] using
      (memLp_piLp_iff.mp ((memLp_pi_iff.mp hV) (I 0).1.val)) (I 0).2
  let a := ∫ q, ‖(G ()).val q‖ ^ 2 ∂ν
  let b := ∫ q, ∑ x, ‖(G ()).grad q x‖ ^ 2 ∂ν
  have ha : 0 ≤ a := integral_nonneg fun _ => sq_nonneg _
  have hb : 0 ≤ b := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hab : a + s ^ 2 / β * b ≤ 1 := by simpa [pointTestEnergy, a, b] using hG
  have ha₁ : a ≤ 1 := by nlinarith [show 0 ≤ s ^ 2 / β * b by positivity]
  have hb₁ : b.sqrt ≤ β.sqrt / s := by
    apply (le_of_sq_le_sq _ (by positivity))
    rw [Real.sq_sqrt hb, div_pow, Real.sq_sqrt hβ.le, le_div_iff₀ (by positivity)]
    have h' : s ^ 2 / β * b ≤ 1 := by linarith
    have hh := (div_le_iff₀ hβ).mp (show (s ^ 2 * b) / β ≤ 1 by
      convert h' using 1; ring)
    nlinarith
  have hp := projectedGradient_pairing W hW (G ())
  have hp' : ‖∫ q, ∑ x : Q, ∑ k, (V (glue Q q η) x k : ℂ) *
      (G ()).grad q x k ∂ν‖ ≤ pointProjectionNorm β Q U η * (β.sqrt / s) := by
    exact hp.trans (mul_le_mul_of_nonneg_left hb₁ (norm_nonneg _))
  have he' := scalar_pairing hβ _ he (G ()) ha₁
  unfold pointTestPairing
  simp only [Fintype.sum_unique, Complex.star_def, Complex.conj_ofReal]
  rw [hw (G ())]
  refine (ENNReal.ofReal_le_ofReal (norm_sub_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), mul_comm (β.sqrt / s)]
  exact add_le_add (ENNReal.ofReal_le_ofReal hp') he'

private theorem exterior_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {c : ℝ} (hc : 0 < c)
    (D E : X → ℝ≥0∞) (P : X → ℝ) (hP₀ : ∀ x, 0 ≤ P x)
    (hD : AEStronglyMeasurable D μ)
    (hpoint : ∀ᵐ x ∂μ, D x ≤ ENNReal.ofReal c * ENNReal.ofReal (P x) + E x) :
    eLpNorm D p μ ≤ ENNReal.ofReal c * eLpNorm P p μ + eLpNorm E p μ := by
  by_cases hP : AEStronglyMeasurable P μ
  · let w := fun x => ENNReal.ofReal (c * P x)
    have hwm : AEStronglyMeasurable w μ := by
      exact (Measurable.aestronglyMeasurable
        ((measurable_const.mul hP.measurable_mk).ennreal_ofReal)).congr
        (hP.ae_eq_mk.mono fun _ hx => congrArg (fun t => ENNReal.ofReal (c * t)) hx.symm)
    have h1 : eLpNorm D p μ ≤ eLpNorm (w + E) p μ := by
      apply eLpNorm_mono_enorm_ae hD
      filter_upwards [hpoint] with x hx
      simpa [w, ENNReal.ofReal_mul hc.le] using hx
    have h3 : eLpNorm w p μ ≤ ENNReal.ofReal c * eLpNorm P p μ := by
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _ hwm
      filter_upwards [] with x
      simp [w, ENNReal.ofReal_mul hc.le, Real.enorm_eq_ofReal (hP₀ x)]
    exact h1.trans ((eLpNorm_add_le hp).trans (add_le_add h3 le_rfl))
  · rw [eLpNorm_of_not_aestronglyMeasurable hP, ENNReal.mul_top
      (by positivity : ENNReal.ofReal c ≠ 0), top_add]
    exact le_top

end SigmaModel.PointReturn

namespace SigmaModel

open FormCalc Bg

theorem PointReturnDual.proof : PointReturnDual.Stmt := by
  intro n R _ hn _ β p s hβ hp hs μ Q f e V hf he hV _ heL hVL hw U v e₂
  have hinv := (Bg.TorusDisintegration.proof n (by omega) β R R).2 Q
  have hηe := PointReturn.ae_memLp_glue (μ := μ) (by omega) hinv e he heL
  have hηV := PointReturn.ae_memLp_glue (μ := μ) (by omega) hinv V hV hVL
  have hpoint : ∀ᵐ η ∂μ, pointDual β s Q v η ≤
      ENNReal.ofReal (β.sqrt / s) * ENNReal.ofReal (pointProjectionNorm β Q U η) + e₂ η := by
    filter_upwards [hηe, hηV, hw] with η he' hV' hw'
    classical
    unfold pointDual
    dsimp only
    split_ifs
    · apply iSup_le
      intro G
      apply iSup_le
      intro hG
      exact PointReturn.dual_test_bound (by omega) hβ hs f e V η he' hV' hw' G hG
    · exact zero_le
  have hv : Measurable v := (PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun _ => Complex.continuous_ofReal.measurable.comp hf)
  obtain ⟨A, _, hA⟩ := PointDual.proof n R R (by omega) Unit β s hβ hs Q
  have hm : AEStronglyMeasurable (pointDual β s Q v) μ := (hA v hv).1.aestronglyMeasurable
  exact PointReturn.exterior_bound (ENNReal.one_le_ofReal.mpr (by linarith))
    (div_pos (Real.sqrt_pos.2 hβ) hs) _ _ _ (fun _ => norm_nonneg _) hm hpoint

end SigmaModel
