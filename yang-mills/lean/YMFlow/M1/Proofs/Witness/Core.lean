module

public import YMFlow.M1.Proofs.Witness.Dens
public import YMFlow.M1.Proofs.Witness.GauApprox
public import YMFlow.M1.Proofs.Witness.Embed

/-!
# Witness: the two halves of the proof (note:2063-2067)

`coreA`: the covariance of `H, H_v` under `p` is at least `a/2` if it is at least `a` under `p_k`
and `|p - p_k| < a/24`. `coreB`: the gauge invariant continuous approximation `Ĥ` of `H` in `L¹`
has covariance at least `a/4` under `p`, if `p ≤ M₀` and `H, H_v` have covariance at least `a/2`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Witness

open MeasureTheory ProbabilityTheory YMFlow YMFlow.InfVol

variable {N : ℕ}

/-- The measure with density `p` with respect to the product Haar measure on `SU(N)^Y`. -/
def dens (N : ℕ) (Y : Finset (Link ℤ)) (p : (↥Y → SU N) → ℝ) : Measure (↥Y → SU N) :=
  (haarY N Y).withDensity fun u => ENNReal.ofReal (p u)

theorem measurable_lift (Y Y₀ : Finset (Link ℤ)) (ι : ↥Y₀ → ↥Y) {F : (↥Y₀ → SU N) → ℝ}
    (hF : Measurable F) : Measurable fun u : ↥Y → SU N => F (u ∘ ι) :=
  hF.comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _)

theorem coreA {β : ℝ} {L : ℕ+} {μ : ProbabilityMeasure (Field ℤ (SU N))} {Y₀ Y : Finset (Link ℤ)}
    {v : Pt ℤ} {a M₀ : ℝ} {ι₁ ι₂ : ↥Y₀ → ↥Y}
    (h₁ : ∀ W : Field ℤ (SU N), restr Y W ∘ ι₁ = restr Y₀ W)
    (h₂ : ∀ W : Field ℤ (SU N), restr Y W ∘ ι₂ = restr Y₀ (translate v W)) (ha : 0 < a)
    {p pk : (↥Y → SU N) → ℝ} (hpm : Measurable p) (hpkm : Measurable pk)
    (hpb : ∀ u, 0 ≤ p u ∧ p u ≤ M₀)
    (hpmap : (μ : Measure (Field ℤ (SU N))).map (restr Y) = dens N Y p)
    (hpkmap : (periodicWilson N β L : Measure (Field ℤ (SU N))).map (restr Y) = dens N Y pk)
    (hunif : ∀ u, dist (p u) (pk u) < a / 24)
    {Hk : (↥Y₀ → SU N) → ℝ} (hHm : Measurable Hk) (hHb : ∀ u, 0 ≤ Hk u ∧ Hk u ≤ 2)
    (hcov : a ≤ covariance (fun U => Hk (restr Y₀ (periodic L U)))
      (fun U => Hk (restr Y₀ (translate v (periodic L U)))) (wilsonLaw L β)) :
    a / 2 ≤ ∫ u, Hk (u ∘ ι₁) * Hk (u ∘ ι₂) ∂dens N Y p -
      (∫ u, Hk (u ∘ ι₁) ∂dens N Y p) * ∫ u, Hk (u ∘ ι₂) ∂dens N Y p := by
  haveI := isProbabilityMeasure_wilsonLaw N L β
  haveI hP : IsProbabilityMeasure (dens N Y p) := by
    rw [← hpmap]; exact Measure.isProbabilityMeasure_map (measurable_restr Y).aemeasurable
  haveI hQ : IsProbabilityMeasure (dens N Y pk) := by
    rw [← hpkmap]; exact Measure.isProbabilityMeasure_map (measurable_restr Y).aemeasurable
  haveI := isProbabilityMeasure_haarSU N
  have hδ0 : 0 < a / 24 := by positivity
  have hf := measurable_lift Y Y₀ ι₁ hHm
  have hg := measurable_lift Y Y₀ ι₂ hHm
  have hf2 : ∀ u, 0 ≤ Hk (u ∘ ι₁) ∧ Hk (u ∘ ι₁) ≤ 2 := fun u => hHb _
  have hg2 : ∀ u, 0 ≤ Hk (u ∘ ι₂) ∧ Hk (u ∘ ι₂) ≤ 2 := fun u => hHb _
  have hT : ∀ (c : ℝ) (F : (↥Y → SU N) → ℝ), Measurable F → (∀ u, 0 ≤ F u ∧ F u ≤ c) →
      |∫ u, F u ∂dens N Y p - ∫ u, F u ∂dens N Y pk| ≤ c * (a / 24) := by
    intro c F hF hF2
    refine transfer_bound (M := M₀ + a / 24) hpm hpkm (fun u => ?_) (fun u => ?_) (fun u => ?_)
      hF hF2
    · rw [abs_of_nonneg (hpb u).1]; linarith [(hpb u).2]
    · have h1 := hunif u
      rw [Real.dist_eq, abs_lt] at h1
      rw [abs_le]; constructor <;> linarith [(hpb u).1, (hpb u).2]
    · have h1 := hunif u
      rw [Real.dist_eq] at h1
      rw [max_eq_left (hpb u).1]
      have h2 := abs_lt.1 h1
      rw [abs_le]
      rcases le_total 0 (pk u) with h0 | h0
      · rw [max_eq_left h0]; constructor <;> linarith
      · rw [max_eq_right h0]; constructor <;> linarith [(hpb u).1]
  have h12 := cov_transfer hT hf hg hf2 hg2
  have hQint : ∀ F : (↥Y → SU N) → ℝ, Measurable F →
      ∫ u, F u ∂dens N Y pk = ∫ U, F (restr Y (periodic L U)) ∂wilsonLaw L β := by
    intro F hF
    rw [← hpkmap]
    show ∫ u, F u ∂(((wilsonLaw L β).map fun U => periodic L U).map (restr Y)) = _
    rw [integral_map (measurable_restr Y).aemeasurable hF.aestronglyMeasurable,
      integral_map (μ := wilsonLaw L β) (φ := fun U => periodic L U)
        (measurable_periodic L).aemeasurable
        (f := fun x : Field ℤ (SU N) => F (restr Y x))
        (hF.comp (measurable_restr Y)).aestronglyMeasurable]
  have hbd : ∀ u, |Hk u| ≤ 2 := fun u => by rw [abs_of_nonneg (hHb u).1]; exact (hHb u).2
  have hRm : Measurable fun U : Field (Torus L) (SU N) => restr Y (periodic L U) :=
    (measurable_restr Y).comp (measurable_periodic L)
  have hfe : (fun U : Field (Torus L) (SU N) => Hk (restr Y₀ (periodic L U))) =
      fun U => (fun u : ↥Y → SU N => Hk (u ∘ ι₁)) (restr Y (periodic L U)) := by
    funext U; simp only [h₁]
  have hge : (fun U : Field (Torus L) (SU N) => Hk (restr Y₀ (translate v (periodic L U)))) =
      fun U => (fun u : ↥Y → SU N => Hk (u ∘ ι₂)) (restr Y (periodic L U)) := by
    funext U; simp only [h₂]
  rw [hfe, hge] at hcov
  replace hcov := le_of_le_of_eq hcov
    (covariance_bdd (hf.comp hRm) (hg.comp hRm) (fun U => hbd _) (fun U => hbd _))
  have e1 := hQint _ (hf.mul hg)
  have e2 := hQint _ hf
  have e3 := hQint _ hg
  simp only [Pi.mul_apply] at e1
  simp only [← e1, ← e2, ← e3] at hcov
  linarith

theorem coreB (hL : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hR : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N)
    {μ : ProbabilityMeasure (Field ℤ (SU N))} {Y₀ Y : Finset (Link ℤ)} {v : Pt ℤ} {a M₀ : ℝ}
    {ι₁ ι₂ : ↥Y₀ → ↥Y} (hi₁ : Function.Injective ι₁) (hi₂ : Function.Injective ι₂)
    (h₁ : ∀ W : Field ℤ (SU N), restr Y W ∘ ι₁ = restr Y₀ W)
    (h₂ : ∀ W : Field ℤ (SU N), restr Y W ∘ ι₂ = restr Y₀ (translate v W)) (ha : 0 < a)
    (hM0 : 0 < M₀) {p : (↥Y → SU N) → ℝ} (hpm : Measurable p) (hpb : ∀ u, 0 ≤ p u ∧ p u ≤ M₀)
    (hpmap : (μ : Measure (Field ℤ (SU N))).map (restr Y) = dens N Y p)
    {Hk : (↥Y₀ → SU N) → ℝ} (hHm : Measurable Hk) (hHb : ∀ u, 0 ≤ Hk u ∧ Hk u ≤ 2)
    (hHg : GaugeInvY Y₀ Hk)
    (hP : a / 2 ≤ ∫ u, Hk (u ∘ ι₁) * Hk (u ∘ ι₂) ∂dens N Y p -
      (∫ u, Hk (u ∘ ι₁) ∂dens N Y p) * ∫ u, Hk (u ∘ ι₂) ∂dens N Y p) :
    ∃ Hh : Field ℤ (SU N) → ℝ, Continuous Hh ∧ GaugeInv Hh ∧ DependsOn Hh (Y₀ : Set (Link ℤ)) ∧
      (∀ U, 0 ≤ Hh U ∧ Hh U ≤ 2) ∧
      a / 4 ≤ covariance Hh (fun U => Hh (translate v U)) (μ : Measure (Field ℤ (SU N))) := by
  haveI := isProbabilityMeasure_haarSU N
  haveI hP' : IsProbabilityMeasure (dens N Y p) := by
    rw [← hpmap]; exact Measure.isProbabilityMeasure_map (measurable_restr Y).aemeasurable
  have hδ : 0 < a / (32 * M₀) := by positivity
  obtain ⟨Hh, hc, hg, hb, hL1⟩ := exists_gauge_approx hL hR hHm hHb hHg hδ
  have hHhm : Measurable Hh := hc.measurable
  have hψ : ∀ ι : ↥Y₀ → ↥Y, Function.Injective ι →
      ∫ u, |Hh (u ∘ ι) - Hk (u ∘ ι)| ∂dens N Y p ≤ a / 32 := by
    intro ι hι
    have h := marginal_L1 (N := N) ι hι hpm hpb (ψ := fun w => |Hh w - Hk w|)
      (hHhm.sub hHm).abs (C := 2) (fun w => ⟨abs_nonneg _, abs_le.2 ⟨by linarith [hb w, hHb w],
        by linarith [hb w, hHb w]⟩⟩)
    refine le_trans h ?_
    calc M₀ * ∫ u, |Hh u - Hk u| ∂haarY N Y₀ ≤ M₀ * (a / (32 * M₀)) :=
          mul_le_mul_of_nonneg_left hL1 hM0.le
      _ = a / 32 := by field_simp
  have hf := measurable_lift Y Y₀ ι₁ hHm
  have hg' := measurable_lift Y Y₀ ι₂ hHm
  have hf' := measurable_lift Y Y₀ ι₁ hHhm
  have hg'' := measurable_lift Y Y₀ ι₂ hHhm
  have hpert := cov_perturb (P := dens N Y p) (η := a / 32) hf hg' hf' hg''
    (fun u => hHb _) (fun u => hHb _) (fun u => hb _) (fun u => hb _)
    (hψ ι₁ hi₁) (hψ ι₂ hi₂)
  have hμint : ∀ F : (↥Y → SU N) → ℝ, Measurable F →
      ∫ U, F (restr Y U) ∂(μ : Measure (Field ℤ (SU N))) = ∫ u, F u ∂dens N Y p := fun F hF => by
    rw [← hpmap]; exact (integral_map (measurable_restr Y).aemeasurable hF.aestronglyMeasurable).symm
  have hbd : ∀ u, |Hh u| ≤ 2 := fun u => by rw [abs_of_nonneg (hb u).1]; exact (hb u).2
  refine ⟨fun U => Hh (restr Y₀ U), hc.comp (continuous_pi fun e => continuous_apply e.1),
    fun g U => hg g (restr Y₀ U), fun U U' h => ?_, fun U => hb _, ?_⟩
  · show Hh (restr Y₀ U) = Hh (restr Y₀ U')
    congr 1; funext e; exact h e.1 e.2
  · have hfe : (fun U : Field ℤ (SU N) => Hh (restr Y₀ U)) =
        fun U => (fun u : ↥Y → SU N => Hh (u ∘ ι₁)) (restr Y U) := by
      funext U; simp only [h₁]
    have hge : (fun U : Field ℤ (SU N) => Hh (restr Y₀ (translate v U))) =
        fun U => (fun u : ↥Y → SU N => Hh (u ∘ ι₂)) (restr Y U) := by
      funext U; simp only [h₂]
    show a / 4 ≤ covariance (fun U : Field ℤ (SU N) => Hh (restr Y₀ U))
      (fun U : Field ℤ (SU N) => Hh (restr Y₀ (translate v U))) (μ : Measure (Field ℤ (SU N)))
    rw [hfe, hge]
    have hRm := measurable_restr (N := N) Y
    have key := covariance_bdd (P := (μ : Measure (Field ℤ (SU N)))) (hf'.comp hRm) (hg''.comp hRm)
      (fun U => hbd _) (fun U => hbd _)
    refine le_of_le_of_eq ?_ key.symm
    have e1 := hμint _ (hf'.mul hg'')
    have e2 := hμint _ hf'
    have e3 := hμint _ hg''
    simp only [Pi.mul_apply] at e1
    simp only [Function.comp_apply, e1, e2, e3]
    linarith

end YMFlow.M1.Witness
