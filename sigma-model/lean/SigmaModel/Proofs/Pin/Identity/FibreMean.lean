module

public import SigmaModel.Defs.FormCalc.Basic
public import SigmaModel.Proofs.Bg.Laws.Tower.Fubini
public import SigmaModel.Proofs.Bg.Laws.Tower.Tower
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Separation of conditional fibre means by smooth exterior multipliers, L4710. -/

public section

open MeasureTheory ProbabilityTheory
namespace SigmaModel.PinIdentity

open FormCalc Bg

/-- Smooth ambient scalar tests separate integrable scalar fields on a finite spin product. -/
theorem ae_zero_of_smooth_tests {G : Type*} [Fintype G] {n : ℕ}
    (μ : Measure (Config G n)) [IsFiniteMeasure μ] (f : Config G n → ℝ)
    (hf : Integrable f μ) (hm : Measurable f)
    (h : ∀ φ : (G → Amb n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ →
      HasCompactSupport φ → (∫ q, φ (ambient q) * f q ∂μ) = 0) :
    f =ᵐ[μ] 0 := by
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hc : Continuous (ambient : Config G n → G → Amb n) := by
    unfold ambient
    fun_prop
  have hi : Function.Injective (ambient : Config G n → G → Amb n) := by
    intro x y h
    funext i
    exact Subtype.ext (congrFun h i)
  have he := (hc.isClosedEmbedding hi).measurableEmbedding
  obtain ⟨F, hF, heF⟩ := he.exists_measurable_extend hm (fun _ => ⟨0⟩)
  let ν := μ.map ambient
  have hFi : Integrable F ν := he.integrable_map_iff.mpr (by
    rw [heF]; exact hf)
  have hzero : ∀ᵐ u ∂ν, F u = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hFi.locallyIntegrable
    intro φ hφ hs
    rw [he.integral_map]
    change (∫ q, φ (ambient q) * F (ambient q) ∂μ) = 0
    exact (integral_congr_ae (Filter.Eventually.of_forall fun q =>
      congrArg (φ (ambient q) * ·) (congrFun heF q))).trans (h φ hφ hs)
  filter_upwards [he.ae_map_iff.mp hzero] with q hq
  exact (congrFun heF q).symm.trans hq

variable {n t w : ℕ} [NeZero t] [NeZero w]

/-- A conditional scalar mean vanishes almost surely if its full-law pairings against
smooth compactly supported functions of the exterior vanish. -/
theorem ae_cond_mean_zero (hn : 0 < n) (β : ℝ) (Q : Finset (Site t w))
    (F : Config (Site t w) n → ℝ) (hF : Integrable F (torusLaw β t w n))
    (h : ∀ φ : ({x : Site t w // x ∉ Q} → Amb n) → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      (∫ q, φ (ambient (exterior Q q)) * F q ∂torusLaw β t w n) = 0) :
    ∀ᵐ η ∂torusLaw β t w n, (∫ q, F (glue Q q η) ∂condLaw β Q η) = 0 := by
  classical
  let Ω := Config (Site t w) n
  let E := {x : Site t w // x ∉ Q}
  let μ := torusLaw β t w n
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw hn β t w
  have hbind := (Bg.TorusDisintegration.proof n hn β t w).2 Q
  let F' := hF.aestronglyMeasurable.mk F
  have hm : Measurable F' := hF.aestronglyMeasurable.measurable_mk
  have hEq : F =ᵐ[μ] F' := hF.aestronglyMeasurable.ae_eq_mk
  have hF' : Integrable F' μ := hF.congr hEq
  have hAE : ∀ᵐ η ∂μ, ∫ q, F (glue Q q η) ∂condLaw β Q η =
      ∫ q, F' (glue Q q η) ∂condLaw β Q η := by
    have hzero := Bg.CondLawFubini.proof n t w hn β μ Q hbind ℝ
      (fun q => |F q - F' q|) (hF.sub hF').abs
    have h0 : (∫ q, |F q - F' q| ∂μ) = 0 :=
      integral_eq_zero_of_ae (hEq.mono fun q hq => by simp [hq])
    have hp : ∀ᵐ η ∂μ, (∫ q, |F (glue Q q η) - F' (glue Q q η)| ∂condLaw β Q η) = 0 := by
      apply (integral_eq_zero_iff_of_nonneg_ae
        (.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) hzero.2.1).mp
      exact hzero.2.2.trans h0
    filter_upwards [hp, hzero.1] with η hη hi
    apply integral_congr_ae
    have he := (integral_eq_zero_iff_of_nonneg_ae
      (.of_forall fun _ => abs_nonneg _) hi).mp hη
    exact he.mono fun q hq => sub_eq_zero.mp (abs_eq_zero.mp hq)
  obtain ⟨κ, hκ, heκ⟩ := Bg.CondLawKernel.proof n t w hn β Q
  let : IsMarkovKernel κ := hκ
  have hExt : Measurable (exterior Q : Ω → Config E n) :=
    Measurable.of_eval fun x => measurable_pi_apply x.val
  obtain ⟨η0⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  let extend (e : Config E n) : Ω :=
    fun x => if hx : x ∈ Q then η0 x else e ⟨x, hx⟩
  have hextend : Measurable extend := by
    apply Measurable.of_eval
    intro x
    unfold extend
    split <;> fun_prop
  let d (e : Config E n) := ∫ q, F' (glue Q q (extend e)) ∂κ e
  have hd : Measurable d := by
    have hglue : Measurable (fun z : Config E n × Config Q n => glue Q z.2 (extend z.1)) :=
      (Bg.LawKernel.continuous_glue_joint Q).measurable.comp
        ((hextend.comp measurable_fst).prodMk measurable_snd)
    exact ((hm.comp hglue).stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  have hde (η : Ω) : d (exterior Q η) = ∫ q, F' (glue Q q η) ∂condLaw β Q η := by
    unfold d
    rw [heκ]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro q
    apply congrArg F'
    funext x
    by_cases hx : x ∈ Q
    · simp [glue, hx]
    · simp [glue, extend, hx, exterior]
  have hdi : Integrable d (μ.map (exterior Q)) := by
    apply (integrable_map_measure hd.aestronglyMeasurable hExt.aemeasurable).mpr
    exact (Bg.CondLawFubini.proof n t w hn β μ Q hbind ℝ F' hF').2.1.congr
      (.of_forall fun η => (hde η).symm)
  have hz : d =ᵐ[μ.map (exterior Q)] 0 := by
    apply ae_zero_of_smooth_tests _ _ hdi hd
    intro φ hφ hs
    have hc : Continuous (fun q : Ω => φ (ambient (exterior Q q))) := by
      apply hφ.continuous.comp
      unfold ambient exterior
      fun_prop
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    have hi : Integrable (fun q : Ω => φ (ambient (exterior Q q)) * F' q) μ :=
      hF'.bdd_mul hc.aestronglyMeasurable (.of_forall fun q => hC q trivial)
    rw [integral_map hExt.aemeasurable]
    · have he := (Bg.CondLawFubini.proof n t w hn β μ Q hbind ℝ _ hi).2.2
      have hinner (η : Ω) : (∫ q, φ (ambient (exterior Q (glue Q q η))) *
          F' (glue Q q η) ∂condLaw β Q η) = φ (ambient (exterior Q η)) * d (exterior Q η) := by
        have hg (q : Config Q n) : exterior Q (glue Q q η) = exterior Q η := by
          funext x
          exact glue_of_notMem q η x.property
        simp_rw [hg]
        rw [integral_const_mul, hde]
      refine (integral_congr_ae (.of_forall hinner)).symm.trans (he.trans ?_)
      exact (integral_congr_ae (hEq.mono fun q hq => by rw [← hq])).trans (h φ hφ hs)
    · exact (hφ.continuous.comp (by unfold ambient; fun_prop : Continuous
        (ambient : Config E n → E → Amb n))).measurable.mul hd |>.aestronglyMeasurable
  filter_upwards [ae_of_ae_map hExt.aemeasurable hz, hAE] with η hη he
  exact he.trans ((hde η).symm.trans hη)

end SigmaModel.PinIdentity
