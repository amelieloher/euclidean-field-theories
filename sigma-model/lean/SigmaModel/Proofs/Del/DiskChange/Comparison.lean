module

public import SigmaModel.Proofs.Del.DiskChange.Children
public import SigmaModel.Statements.Del.Balls
import SigmaModel.Proofs.Hist.ObservationKernel.Tools

/-!
# Assembly of p.del.disk
Two fields with the recovered microscopic histories. P2:L4529-4532.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace SigmaModel.DelDiskChange

theorem bounded_smooth {R : ℕ} [NeZero R] {f : Spins R 3 → ℂ}
    (hf : ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q, ‖f q‖ ≤ K := by
  have h := HistoryObservationKernel.continuousOn_of_normalizedExtension hf.continuousOn
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn h
  exact ⟨max K 0,le_max_right _ _,fun q => (hK q (Set.mem_univ q)).trans (le_max_left _ _)⟩

/-- A bound of a real second moment gives the bound of the extended one. -/
theorem bias_lintegral {R : ℕ} {ν : Measure (Spins R 3)} [IsFiniteMeasure ν]
    {m F : Spins R 3 → ℂ} (hm : Measurable m) (hF : AEMeasurable F ν) {K : ℝ}
    (h1 : ∀ q, ‖m q‖ ≤ K) (h2 : ∀ᵐ q ∂ν, ‖F q‖ ≤ K) {B : ℝ} (h : ∫ q, ‖m q-F q‖^2 ∂ν ≤ B) :
    ∫⁻ q, ENNReal.ofReal (‖m q-F q‖^2) ∂ν ≤ ENNReal.ofReal B := by
  rw [← ofReal_integral_eq_lintegral_ofReal ?_ (Filter.Eventually.of_forall fun q => by
    positivity)]
  · exact ENNReal.ofReal_le_ofReal h
  · refine Integrable.of_bound ((hm.aemeasurable.sub hF).norm.pow_const 2).aestronglyMeasurable
      ((K+K)^2) ?_
    filter_upwards [h2] with q hq
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (h1 q) hq)) 2

/-- The three terms of the comparison, abstractly. -/
theorem recovered_pair {R : ℕ} [NeZero R] {Γ : Type*} [MeasurableSpace Γ]
    (κ : Kernel (Spins R 3) Γ) [IsMarkovKernel κ] (ρ : Spins R 3 → Γ → Spins R 3)
    (hρ : Measurable (Function.uncurry ρ)) (f F : Spins R 3 → ℂ) (hf : Measurable f)
    {K : ℝ} (hK : ∀ q, ‖f q‖ ≤ K)
    (ν : Measure (Spins R 3 × Spins R 3)) [IsFiniteMeasure ν] {ν₁ ν₂ μ₁ μ₂ : Measure (Spins R 3)}
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (h1 : ν.map Prod.fst ≤ ν₁) (h2 : ν.map Prod.snd ≤ ν₂)
    (hF1 : AEMeasurable F ν₁) (hF2 : AEMeasurable F ν₂)
    (hK1 : ∀ᵐ q ∂ν₁, ‖F q‖ ≤ K) (hK2 : ∀ᵐ q ∂ν₂, ‖F q‖ ≤ K)
    (hκ : ∀ᵐ z ∂ν, κ z.1 = κ z.2) (S : Set (Spins R 3 × Spins R 3)) (hS : MeasurableSet S)
    (hrec : ∀ᵐ z ∂ν, ∀ᵐ γ ∂κ z.1, (ρ z.1 γ,ρ z.2 γ) ∈ S)
    (hm1 : ∀ B, MeasurableSet B → ∫⁻ q, κ q {γ | ρ q γ ∈ B} ∂ν₁ ≤ 2*μ₁ B)
    (hm2 : ∀ B, MeasurableSet B → ∫⁻ q, κ q {γ | ρ q γ ∈ B} ∂ν₂ ≤ 2*μ₂ B)
    {B₁ : ℝ} (hb1 : ∫ q, ‖(∫ γ, f (ρ q γ) ∂κ q)-F q‖^2 ∂ν₁ ≤ B₁)
    (hb2 : ∫ q, ‖(∫ γ, f (ρ q γ) ∂κ q)-F q‖^2 ∂ν₂ ≤ B₁) :
    ∃ Θ : Measure (Spins R 3 × Spins R 3),
      Θ.map Prod.fst ≤ ENNReal.ofReal 2 • μ₁ ∧ Θ.map Prod.snd ≤ ENNReal.ofReal 2 • μ₂ ∧
      (∀ᵐ z ∂Θ, z ∈ S) ∧
      pairCost F ν ≤ 3*(ENNReal.ofReal B₁+pairCost f Θ+ENNReal.ofReal B₁) := by
  let κ' : Kernel (Spins R 3 × Spins R 3) Γ := κ.comap Prod.fst measurable_fst
  have hκ'0 : ∀ z, κ' z = κ z.1 := fun z => Kernel.comap_apply _ _ _
  let G : (Spins R 3 × Spins R 3) × Γ → Spins R 3 × Spins R 3 :=
    fun w => (ρ w.1.1 w.2,ρ w.1.2 w.2)
  have hG : Measurable G := by
    refine Measurable.prodMk ?_ ?_
    · exact hρ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    · exact hρ.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hsec : ∀ q, Measurable (ρ q) := fun q => hρ.comp (measurable_const.prodMk measurable_id)
  have hm : Measurable fun q => ∫ γ, f (ρ q γ) ∂κ q := by
    have h : StronglyMeasurable (Function.uncurry fun q γ => f (ρ q γ)) :=
      (hf.comp hρ).stronglyMeasurable
    exact (h.integral_kernel_prod_right' (κ := κ)).measurable
  have hmb : ∀ q, ‖∫ γ, f (ρ q γ) ∂κ q‖ ≤ K := by
    intro q
    refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun γ =>
      hK (ρ q γ))).trans ?_
    simp
  have hset : ∀ B : Set (Spins R 3), MeasurableSet B →
      Measurable fun q => κ q {γ | ρ q γ ∈ B} := fun B hB =>
    Kernel.measurable_kernel_prodMk_left (κ := κ) (hρ hB)
  refine ⟨(ν ⊗ₘ κ').map G,?_,?_,?_,?_⟩
  · rw [Measure.map_map measurable_fst hG]
    refine Measure.le_iff.2 fun B hB => ?_
    rw [Measure.map_apply (measurable_fst.comp hG) hB,
      Measure.compProd_apply ((measurable_fst.comp hG) hB),Measure.smul_apply]
    calc _ = ∫⁻ z, κ z.1 {γ | ρ z.1 γ ∈ B} ∂ν := lintegral_congr fun z => by rw [hκ'0]; rfl
      _ = ∫⁻ q, κ q {γ | ρ q γ ∈ B} ∂ν.map Prod.fst :=
        (lintegral_map (hset B hB) measurable_fst).symm
      _ ≤ ∫⁻ q, κ q {γ | ρ q γ ∈ B} ∂ν₁ := lintegral_mono' h1 le_rfl
      _ ≤ _ := (hm1 B hB).trans (by simp)
  · rw [Measure.map_map measurable_snd hG]
    refine Measure.le_iff.2 fun B hB => ?_
    rw [Measure.map_apply (measurable_snd.comp hG) hB,
      Measure.compProd_apply ((measurable_snd.comp hG) hB),Measure.smul_apply]
    calc _ = ∫⁻ z, κ z.2 {γ | ρ z.2 γ ∈ B} ∂ν := by
          refine lintegral_congr_ae ?_
          filter_upwards [hκ] with z hz
          rw [hκ'0,hz]; rfl
      _ = ∫⁻ q, κ q {γ | ρ q γ ∈ B} ∂ν.map Prod.snd :=
        (lintegral_map (hset B hB) measurable_snd).symm
      _ ≤ ∫⁻ q, κ q {γ | ρ q γ ∈ B} ∂ν₂ := lintegral_mono' h2 le_rfl
      _ ≤ _ := (hm2 B hB).trans (by simp)
  · refine (ae_map_iff hG.aemeasurable hS).2 ?_
    refine (Measure.ae_compProd_iff (hG hS)).2 ?_
    filter_upwards [hrec] with z hz
    rw [hκ'0]
    exact hz
  · have hc : pairCost f ((ν ⊗ₘ κ').map G) =
        ∫⁻ z, ∫⁻ γ, ENNReal.ofReal (‖f (ρ z.1 γ)-f (ρ z.2 γ)‖^2) ∂κ z.1 ∂ν := by
      have hM : Measurable fun z : Spins R 3 × Spins R 3 =>
          ENNReal.ofReal (‖f z.1-f z.2‖^2) := by fun_prop
      unfold pairCost
      rw [lintegral_map hM hG]
      refine (Measure.lintegral_compProd (hM.comp hG)).trans (lintegral_congr fun z => ?_)
      rw [hκ'0]
      rfl
    have t1 : ∫⁻ z, ENNReal.ofReal (‖(∫ γ, f (ρ z.1 γ) ∂κ z.1)-F z.1‖^2) ∂ν ≤
        ENNReal.ofReal B₁ := by
      have h := bias_lintegral hm hF1 hmb hK1 hb1
      refine le_trans ?_ h
      refine le_trans (le_of_eq ?_) (lintegral_mono' h1 le_rfl)
      refine (lintegral_map' (g := Prod.fst) (f := fun q => ENNReal.ofReal
        (‖(∫ γ, f (ρ q γ) ∂κ q)-F q‖^2)) ?_ measurable_fst.aemeasurable).symm
      exact ((hm.aemeasurable.sub (hF1.mono_measure h1)).norm.pow_const 2).ennreal_ofReal
    have t2 : ∫⁻ z, ENNReal.ofReal (‖(∫ γ, f (ρ z.2 γ) ∂κ z.2)-F z.2‖^2) ∂ν ≤
        ENNReal.ofReal B₁ := by
      have h := bias_lintegral hm hF2 hmb hK2 hb2
      refine le_trans ?_ h
      refine le_trans (le_of_eq ?_) (lintegral_mono' h2 le_rfl)
      refine (lintegral_map' (g := Prod.snd) (f := fun q => ENNReal.ofReal
        (‖(∫ γ, f (ρ q γ) ∂κ q)-F q‖^2)) ?_ measurable_snd.aemeasurable).symm
      exact ((hm.aemeasurable.sub (hF2.mono_measure h2)).norm.pow_const 2).ennreal_ofReal
    have t3 : ∫⁻ z, ENNReal.ofReal (‖(∫ γ, f (ρ z.1 γ) ∂κ z.1)-
        ∫ γ, f (ρ z.2 γ) ∂κ z.2‖^2) ∂ν ≤ pairCost f ((ν ⊗ₘ κ').map G) := by
      rw [hc]
      refine lintegral_mono_ae ?_
      filter_upwards [hκ] with z hz
      have hi : ∀ q, Integrable (fun γ => f (ρ q γ)) (κ z.1) := fun q =>
        Integrable.of_bound (hf.comp (hsec q)).aestronglyMeasurable K
          (Filter.Eventually.of_forall fun γ => hK _)
      rw [← hz,← integral_sub (hi _) (hi _)]
      exact jensen_sq _ ((hf.comp (hsec _)).sub (hf.comp (hsec _)))
    have a1 : AEMeasurable (fun z : Spins R 3 × Spins R 3 =>
        ENNReal.ofReal (‖(∫ γ, f (ρ z.1 γ) ∂κ z.1)-F z.1‖^2)) ν := by
      have h3 : AEMeasurable (fun q => ENNReal.ofReal
        (‖(∫ γ, f (ρ q γ) ∂κ q)-F q‖^2)) (ν.map Prod.fst) :=
        ((hm.aemeasurable.sub (hF1.mono_measure h1)).norm.pow_const 2).ennreal_ofReal
      exact h3.comp_measurable measurable_fst
    have a3 : Measurable fun z : Spins R 3 × Spins R 3 => ENNReal.ofReal
        (‖(∫ γ, f (ρ z.1 γ) ∂κ z.1)-∫ γ, f (ρ z.2 γ) ∂κ z.2‖^2) :=
      (((hm.comp measurable_fst).sub (hm.comp measurable_snd)).norm.pow_const 2).ennreal_ofReal
    unfold pairCost
    calc ∫⁻ z, ENNReal.ofReal (‖F z.1-F z.2‖^2) ∂ν
        ≤ ∫⁻ z, 3*(ENNReal.ofReal (‖(∫ γ, f (ρ z.1 γ) ∂κ z.1)-F z.1‖^2)+
            ENNReal.ofReal (‖(∫ γ, f (ρ z.1 γ) ∂κ z.1)-∫ γ, f (ρ z.2 γ) ∂κ z.2‖^2)+
            ENNReal.ofReal (‖(∫ γ, f (ρ z.2 γ) ∂κ z.2)-F z.2‖^2)) ∂ν := by
          refine lintegral_mono fun z => ?_
          have h := three_sq (-((∫ γ, f (ρ z.1 γ) ∂κ z.1)-F z.1))
            ((∫ γ, f (ρ z.1 γ) ∂κ z.1)-∫ γ, f (ρ z.2 γ) ∂κ z.2)
            ((∫ γ, f (ρ z.2 γ) ∂κ z.2)-F z.2)
          rw [norm_neg] at h
          refine le_trans (le_of_eq ?_) h
          congr 3
          ring
      _ = 3*(∫⁻ z, ENNReal.ofReal (‖(∫ γ, f (ρ z.1 γ) ∂κ z.1)-F z.1‖^2) ∂ν+
            ∫⁻ z, ENNReal.ofReal (‖(∫ γ, f (ρ z.1 γ) ∂κ z.1)-
              ∫ γ, f (ρ z.2 γ) ∂κ z.2‖^2) ∂ν+
            ∫⁻ z, ENNReal.ofReal (‖(∫ γ, f (ρ z.2 γ) ∂κ z.2)-F z.2‖^2) ∂ν) := by
          rw [lintegral_const_mul' _ _ (by norm_num)]
          congr 1
          refine (lintegral_add_left' (a1.add a3.aemeasurable) _).trans ?_
          congr 1
          exact lintegral_add_left' a1 _
      _ ≤ _ := mul_le_mul_right (add_le_add (add_le_add t1 t3) t2) _

end SigmaModel.DelDiskChange
