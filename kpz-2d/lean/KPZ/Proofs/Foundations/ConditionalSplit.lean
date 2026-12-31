module

public import KPZ.Statements.Foundations.ConditionalSplit
import KPZ.Proofs.Foundations.ConditionalSplit.Bridge
import KPZ.Proofs.Foundations.ConditionalSplit.Joint
import KPZ.Proofs.Foundations.ConditionalSplit.Mass
import KPZ.Proofs.Foundations.ConditionalSplit.Normalize
import KPZ.Proofs.Foundations.ConditionalSplit.Regional
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable

/-! # The conditional split after removal

The density of the position at (a), given the later position and the
retained information, is the normalized product in Step 2 of the proof of Proposition 10.5.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations

open ConditionalSplitProof Measurability

private theorem integrate_sampled {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {l : ℝ≥0∞} {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace l → Ω → ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hξ : Measurable (Function.uncurry ξ))
    {J : Set ℝ} (hJ : MeasurableSet J) {s u : ℝ} (hsub : J ⊆ Icc s u)
    (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν]
    (hae : ∀ᵐ ω ∂P, mass η d v ξ J s u ν ω ≠ 0 ∧ mass η d v ξ J s u ν ω ≠ ⊤) :
    let L := sampledLaw η d v P ξ J s u ν
    IsProbabilityMeasure L ∧ ∀ (F : Ω × Path → ℝ≥0∞), Measurable F →
      (∫⁻ q, F q ∂L) =
        ∫⁻ ω, (mass η d v ξ J s u ν ω)⁻¹ *
          (∫⁻ X, F (ω, X) * ENNReal.ofReal (weight η d v ξ J X ω) ∂(bridgeKernel s u ∘ₖ ν) ω) ∂P := by
  intro L
  let M := mass η d v ξ J s u ν
  let V (q : Path × Ω) := ENNReal.ofReal (weight η d v ξ J q.1 q.2)
  let W := V ∘ (Prod.swap : Ω × Path → Path × Ω)
  have hM : Measurable M := measurable_mass_removed hd hv hl hξ hJ s u ν
  have hV : Measurable V := (measurable_weight η hd hv hl hξ hJ
    ((Metric.isBounded_Icc s u).subset hsub)).ennreal_ofReal
  have hW : Measurable W := hV.comp measurable_swap
  have hMW : Measurable (fun q : Ω × Path => (M q.1)⁻¹ * W q) :=
    (hM.inv.comp measurable_fst).mul hW
  have hInt (F : Ω × Path → ℝ≥0∞) (hF : Measurable F) :
      (∫⁻ q, F q ∂L) = ∫⁻ ω, (M ω)⁻¹ *
        (∫⁻ X, F (ω, X) * W (ω, X) ∂(bridgeKernel s u ∘ₖ ν) ω) ∂P := by
    have hm : Measurable (fun q => (M q.1)⁻¹ * W q * F q) := hMW.mul hF
    have hL : L = (P ⊗ₘ (bridgeKernel s u ∘ₖ ν)).withDensity
        (fun q => (M q.1)⁻¹ * W q) := by
      dsimp only [L, sampledLaw]
      rw [inter_eq_left.mpr hsub]
      rfl
    rw [hL]
    rw [lintegral_withDensity_eq_lintegral_mul _ hMW hF]
    change (∫⁻ q, (M q.1)⁻¹ * W q * F q ∂P ⊗ₘ (bridgeKernel s u ∘ₖ ν)) = _
    rw [Measure.lintegral_compProd hm]
    apply lintegral_congr
    intro ω
    have hsec : Measurable (fun X => F (ω, X) * W (ω, X)) :=
      (hF.mul hW).comp (measurable_prodMk_left (x := ω))
    rw [← lintegral_const_mul _ hsec]
    exact lintegral_congr fun X => by ac_rfl
  refine ⟨⟨?_⟩, hInt⟩
  have hone := hInt 1 measurable_one
  simp only [Pi.one_apply, lintegral_const, one_mul] at hone
  rw [hone]
  have hnorm : (fun ω => (M ω)⁻¹ *
      (∫⁻ X, W (ω, X) ∂(bridgeKernel s u ∘ₖ ν) ω)) =ᵐ[P] 1 := by
    filter_upwards [hae] with ω ⟨h0, ht⟩
    change (M ω)⁻¹ * (∫⁻ X, W (ω, X) ∂(bridgeKernel s u ∘ₖ ν) ω) = 1
    have hsec : Measurable (fun X => W (ω, X)) :=
      hW.comp (measurable_prodMk_left (x := ω))
    have hmw : M ω = ∫⁻ X, W (ω, X) ∂(bridgeKernel s u ∘ₖ ν) ω :=
      mass_as_mixture s u ν hsub ω hsec
    rw [← hmw, ENNReal.inv_mul_cancel h0 ht]
  rw [lintegral_congr_ae hnorm]
  simp

public theorem sampledLawRemovedSplit : SampledLawRemovedSplit.Stmt := by
  intro η l hlt Ω mΩ P _ ξ hξ d v hd hv hdl s a r t b hs ha hr hb y H hH hp ν hν hνeq J L later ρ D
  let := hν
  let u := t + b
  let I₁ := Icc s (a - 1)
  let I₂ := Icc (a + 1) (r - 1)
  let I₃ := Icc r t
  have ht : t < u := lt_add_of_pos_right _ hb
  have har : a < r := by linarith
  have hsa : s < a := by linarith
  have hsu := hsa.trans (har.trans (hr.trans_lt ht))
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hJ : MeasurableSet J := (measurableSet_Icc.union measurableSet_Icc).union measurableSet_Icc
  have hsub : J ⊆ Icc s u := by
    refine union_subset (union_subset (Icc_subset_Icc le_rfl (by linarith))
      (Icc_subset_Icc (by linarith) (by linarith))) (Icc_subset_Icc (by linarith) ht.le)
  have h₁ : I₁ ⊆ J := subset_union_left.trans subset_union_left
  have h₂ : I₂ ⊆ J := subset_union_right.trans subset_union_left
  have hmass := ae_mass_removed (η := η) hξ hd hv hdl hlt hsu hJ hsub y H hp ν hνeq
  obtain ⟨hprob, hL⟩ := integrate_sampled (η := η) hd hv hl hξ.measurable_uncurry hJ hsub ν hmass
  let : IsProbabilityMeasure L := hprob
  let M := mass η d v ξ J s u ν
  let N (ω : Ω) := ENNReal.ofReal (Real.exp (-smoothedHeight (u - s) (H ω) y))
  let T (q : (Plane × Plane) × Ω) := transitionKernel η d v ξ I₃ r u q.1.1 q.1.2 q.2
  let eT (q : Ω × Plane) := ((q.2, y), q.1)
  let C (q : Ω × Plane) := (M q.1)⁻¹ * N q.1 * T (eT q)
  have hM : Measurable M := measurable_mass_removed hd hv hl hξ.measurable_uncurry hJ s u ν
  let e (ω : Ω) : (ℝ × Height) × Plane := ((u - s, H ω), y)
  have he : Measurable e := (measurable_const.prodMk hH).prodMk measurable_const
  have hN : Measurable N := (maximiserMeasurable.1.comp he).neg.exp.ennreal_ofReal
  have htail : Measurable T := measurable_transition (η := η) hd hv hl hξ.measurable_uncurry r u
    (I := I₃) measurableSet_Icc
  have heT : Measurable eT := (measurable_snd.prodMk measurable_const).prodMk measurable_fst
  have hC : Measurable C := ((hM.inv.comp measurable_fst).mul (hN.comp measurable_fst)).mul
    (htail.comp heT)
  let U (p : Height × Ω) := flow η d v ξ s (a - 1) p.1 p.2
  let eF (ω : Ω) := (H ω, ω)
  let F := U ∘ eF
  have hU : Measurable U := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ s (a - 1) hs.le).1
  have heF : Measurable eF := hH.prodMk measurable_id
  have hF : Measurable F := hU.comp heF
  let K (q : (Plane × Plane) × Ω) := transitionKernel η d v ξ I₂ a r q.1.1 q.1.2 q.2
  have hmid : Measurable K :=
    measurable_transition (η := η) hd hv hl hξ.measurable_uncurry a r (I := I₂) measurableSet_Icc
  have hρ : Measurable (Function.uncurry ρ) := measurable_split_density (F := F) (K := K) hF hmid
  have hlater : Measurable later := measurable_fst.prodMk
    ((ContinuousMap.measurable_eval r).comp measurable_snd)
  let early (q : Ω × Path) := q.2 a
  have hearly : Measurable early := (ContinuousMap.measurable_eval a).comp measurable_snd
  have hsec := ae_split_sections (η := η) hξ hd hv hdl hlt hs ha hr ht y H hH hp ν hνeq
  have htest (f : Plane → ℝ≥0∞) (g : Ω × Plane → ℝ≥0∞)
      (hf : Measurable f) (hg : Measurable g) :
      (∫⁻ q, f (early q) * g (later q) ∂L) =
        ∫⁻ q, C q * (∫⁻ x, ρ q x * f x) * g q ∂P.prod (volume : Measure Plane) := by
    have hme : Measurable (fun q : Ω × Plane => C q * (∫⁻ x, ρ q x * f x) * g q) :=
      (hC.mul ((hρ.mul (hf.comp measurable_snd)).lintegral_prod_right')).mul hg
    let test (q : Ω × Path) := f (early q) * g (later q)
    have htst : Measurable test := (hf.comp hearly).mul (hg.comp hlater)
    have htestL : (∫⁻ q, test q ∂L) = ∫⁻ ω, (M ω)⁻¹ *
        (∫⁻ X, test (ω, X) * ENNReal.ofReal (weight η d v ξ J X ω)
          ∂(bridgeKernel s u ∘ₖ ν) ω) ∂P := hL test htst
    change (∫⁻ q, test q ∂L) = _
    rw [htestL, lintegral_prod _ hme.aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [hsec] with ω hω
    have hgω : Measurable (fun z => g (ω, z)) := hg.comp (measurable_prodMk_left (x := ω))
    change (M ω)⁻¹ * (∫⁻ X, f (X a) * g (ω, X r) *
      ENNReal.ofReal (weight η d v ξ J X ω) ∂(bridgeKernel s u ∘ₖ ν) ω) = _
    rw [hω f (fun z => g (ω, z)) hf hgω, ← mul_assoc]
    have hm : Measurable (fun z => transitionKernel η d v ξ I₃ r u z y ω *
        (∫⁻ x, ρ (ω, z) x * f x) * g (ω, z)) := by
      let eω (z : Plane) := ((z, y), ω)
      have heω : Measurable eω := (measurable_id.prodMk measurable_const).prodMk measurable_const
      have hk : Measurable (T ∘ eω) := htail.comp heω
      have hdens : Measurable (fun p : Plane × Plane => ρ (ω, p.1) p.2 * f p.2) :=
        (hρ.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).mul
          (hf.comp measurable_snd)
      exact (hk.mul hdens.lintegral_prod_right').mul hgω
    change ((M ω)⁻¹ * N ω) * (∫⁻ z, transitionKernel η d v ξ I₃ r u z y ω *
        (∫⁻ x, ρ (ω, z) x * f x) * g (ω, z)) = _
    rw [← lintegral_const_mul _ hm]
    exact lintegral_congr fun z => by dsimp only [C, T, eT]; ac_rfl
  obtain ⟨κ, hκ, hκeq⟩ := exists_normalized_kernel (volume : Measure Plane) 0 hρ
  obtain ⟨hac, hD, hcond⟩ := conditional_identity L (P.prod (volume : Measure Plane))
    (volume : Measure Plane) hlater hearly hC hρ htest κ hκeq
  obtain ⟨ρret, hρret, hret⟩ := regional_split_density (η := η) hξ hd hv hdl hlt hs ha h₁ h₂ H hH hp
  let m := (MeasurableSpace.comap H inferInstance ⊔ noiseSigma ξ (J ×ˢ univ)).prod
    (inferInstance : MeasurableSpace Plane)
  obtain ⟨κret, hκret, hκreteq⟩ :=
    @exists_normalized_kernel (Ω × Plane) Plane m _ volume _ 0 ρret hρret
  refine ⟨hprob, κ, κret, hκ, hκret, hκeq, ?_, hcond⟩
  filter_upwards [hD, hac.ae_le hret] with q hq heq
  have hdq : (∫⁻ x, ρret q x) = D q := lintegral_congr_ae heq
  refine ⟨hq.1, hq.2, ?_⟩
  rw [hκreteq q (hdq.symm ▸ hq.1) (hdq.symm ▸ hq.2), hκeq q hq.1 hq.2,
    hdq, withDensity_congr_ae heq]

end KPZ.Foundations
