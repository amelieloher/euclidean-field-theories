module

public import SigmaModel.Proofs.Bg.Forms.Smoothing.Area
public import SigmaModel.Proofs.Bg.Forms.Smoothing.Weighted

/-! `FormSmoothing` (L228–L238, L4827–L4840 and L5735). The area averages preserve both
graphs. The bounded change in the adjoint gives two strongly convergent correction terms. -/

public section

open MeasureTheory Filter SigmaModel.FormCalc
open scoped Topology

namespace SigmaModel.Bg

open FormSmoothing

theorem FormSmoothing.proof : FormSmoothing.Stmt := by
  intro 𝕜 _ ι _ n hn U hU ν
  let μ := area ι n
  let b : C(Config ι n, ℝ) :=
    ⟨fun q => Real.exp (-U (ambient q)),
      Real.continuous_exp.comp (hU.continuous.comp Codifferential.continuous_ambient).neg⟩
  have hν : ν = μ.withDensity (fun q => ENNReal.ofReal (b q)) := by
    simp [ν, μ, expLaw, b]
  let : IsFiniteMeasure μ := Codifferential.finite_expLaw continuous_const
  let : IsFiniteMeasure ν := Codifferential.finite_expLaw hU.continuous
  obtain ⟨c, d, hc, hd, hle, hge⟩ := continuous_density_bounds μ b (fun q => Real.exp_pos _)
  rw [← hν] at hle hge
  obtain ⟨A, hSmooth, hStrong, hGraphs⟩ := exists_area_averages 𝕜 ι n hn
  let J (p : ℕ) : FormSp 𝕜 μ p →L[𝕜] FormSp 𝕜 ν p := reclass hc hle
  let K (p : ℕ) : FormSp 𝕜 ν p →L[𝕜] FormSp 𝕜 μ p := reclass hd hge
  let M (p k : ℕ) := (J p).comp ((A p k).comp (K p))
  refine ⟨M, ?_, ?_, ?_⟩
  · intro p k v
    obtain ⟨a, ha⟩ := hSmooth p k (K p v)
    refine ⟨a, ?_⟩
    change J p (A p k (K p v)) = cls ν a.val
    rw [ha]
    have haμ := ((SmoothFormClass.proof 𝕜 ι n p a 0).2.2 μ).1
    exact eq_of_isClass ((reclass_ae hc hle (cls μ a.val)).trans
      ((Measure.absolutelyContinuous_of_le_smul hle).ae_eq haμ))
      (((SmoothFormClass.proof 𝕜 ι n p a 0).2.2 ν).1)
  · intro p v
    have h : Tendsto (fun k => M p k v) atTop (𝓝 (J p (K p v))) :=
      (J p).continuous.continuousAt.tendsto.comp (hStrong p (K p v))
    have he : J p (K p v) = v := reclass_back hd hge hc hle _
    rwa [he] at h
  · intro p w v t
    constructor
    · intro h k
      exact reclass_graph hc hle w
        ((hGraphs p w (K p v) (K (p + 1) t)).1 (reclass_graph hd hge w h) k)
    · intro h
      obtain ⟨B, hB⟩ := weighted_adjoint_change (𝕜 := 𝕜) (p := p) hU hν hc hle hge w
      let v₀ := K p (v - B t)
      let t₀ := K (p + 1) t
      have hv₀ : J p v₀ = v - B t := reclass_back hd hge hc hle _
      have ht₀ : J (p + 1) t₀ = t := reclass_back hd hge hc hle _
      have h₀ : GraphAdjoint (extGraph 𝕜 μ w p) t₀ v₀ := by
        apply (hB t₀ v₀).mpr
        change GraphAdjoint (extGraph 𝕜 ν w p) (J (p + 1) t₀)
          (J p v₀ + B (J (p + 1) t₀))
        rwa [hv₀, ht₀, sub_add_cancel]
      refine ⟨fun k => J p (A p k v₀) + B (J (p + 1) (A (p + 1) k t₀)), ?_, ?_⟩
      · intro k
        exact (hB _ _).mp ((hGraphs p w v₀ t₀).2 h₀ k)
      · have hv := (J p).continuous.continuousAt.tendsto.comp (hStrong p v₀)
        have ht := (B.comp (J (p + 1))).continuous.continuousAt.tendsto.comp
          (hStrong (p + 1) t₀)
        have hl := hv.add ht
        change Tendsto _ atTop (𝓝 (J p v₀ + B (J (p + 1) t₀))) at hl
        rwa [hv₀, ht₀, sub_add_cancel] at hl

end SigmaModel.Bg
