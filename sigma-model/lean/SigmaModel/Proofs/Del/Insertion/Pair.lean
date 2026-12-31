module

public import SigmaModel.Proofs.Del.DiskChange.Comparison

/-!
# The comparison of two insertions through a paired kernel
The measure part of the last step of p.del.insert. P2:L4040-4066.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open SigmaModel.DelDiskChange
open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace SigmaModel.DelInsertion

/-- P2:L4064. -/
theorem sq_split (u v w : ℂ) : ENNReal.ofReal (‖u+v+w‖^2) ≤
    ENNReal.ofReal (3/2)*ENNReal.ofReal (‖u‖^2)+6*ENNReal.ofReal (‖v‖^2)+
      6*ENNReal.ofReal (‖w‖^2) := by
  have h : ‖u+v+w‖^2 ≤ 3/2*‖u‖^2+6*‖v‖^2+6*‖w‖^2 := by
    have h1 : ‖u+v+w‖ ≤ ‖u‖+‖v‖+‖w‖ := norm_add₃_le
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine h2.trans ?_
    nlinarith [sq_nonneg (‖u‖-2*(‖v‖+‖w‖)),sq_nonneg (‖v‖-‖w‖)]
  refine (ENNReal.ofReal_le_ofReal h).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_mul (by norm_num),
    show ENNReal.ofReal 6 = 6 by norm_num]

theorem kernel_pair {Ω : Type*} [MeasurableSpace Ω] {R : ℕ} [NeZero R]
    (μ' : Measure Ω) (μ : Measure (Spins R 3)) (Pi : Kernel Ω (Spins R 3))
    (hPi : μ'.bind Pi = μ) (I : Set Ω) (T : Ω → Ω) (hT : Measurable T)
    (κ : Kernel (Ω × Ω) (Spins R 3 × Spins R 3)) [IsMarkovKernel κ]
    (I' : Set (Spins R 3)) (hI' : MeasurableSet I') (S : Spins R 3 → Spins R 3)
    (hS : Measurable S) {c₁ c₂ c₃ c₄ : ℝ≥0∞} (hc₁ : c₁ ≠ ⊤) (hc₂ : c₂ ≠ ⊤)
    (h1 : ∀ᵐ V ∂μ'.restrict I, (κ (V,T V)).map Prod.fst ≤ c₁ • Pi V)
    (h2 : ∀ᵐ V ∂μ'.restrict I, (κ (V,T V)).map Prod.snd ≤ c₂ • Pi (T V))
    (h3 : (μ'.restrict I).map T ≤ c₃ • μ') (h4 : (μ.restrict I').map S ≤ c₄ • μ)
    (Gd : Set (Spins R 3)) (hGd : MeasurableSet Gd) (hGdμ : ∀ᵐ x ∂μ, x ∈ Gd)
    (Sc : Set (Spins R 3 × Spins R 3)) (hSc : MeasurableSet Sc)
    (h5 : ∀ᵐ V ∂μ'.restrict I, ∀ᵐ z ∂κ (V,T V),
      z.1 ∈ Gd → z.2 ∈ Gd → z.1 ∈ I' ∧ (S z.1,z.2) ∈ Sc)
    (F' : Ω → ℂ) (F : Spins R 3 → ℂ) (hF : Measurable F) {M : ℝ} (hM : ∀ x, ‖F x‖ ≤ M)
    (E : Ω → ℝ≥0∞) (hE : AEMeasurable E μ')
    (h6 : ∀ᵐ V ∂μ'.restrict I, ENNReal.ofReal
      (‖F' V-F' (T V)-∫ z, (F z.1-F z.2) ∂κ (V,T V)‖^2) ≤ E V+E (T V)) :
    ∃ ρ : Measure (Spins R 3 × Spins R 3),
      ρ.map Prod.fst ≤ (c₁*c₄) • μ ∧ ρ.map Prod.snd ≤ (c₂*c₃) • μ ∧ (∀ᵐ z ∂ρ, z ∈ Sc) ∧
      ∫⁻ V in I, ENNReal.ofReal (‖F' (T V)-F' V‖^2) ∂μ' ≤
        ENNReal.ofReal (3/2)*(c₁*∫⁻ x in I', ENNReal.ofReal (‖F (S x)-F x‖^2) ∂μ)+
          6*pairCost F ρ+6*((1+c₃)*∫⁻ V, E V ∂μ') := by
  let θ : Ω → Ω × Ω := fun V => (V,T V)
  have hθ : Measurable θ := measurable_id.prodMk hT
  let κ' : Kernel Ω (Spins R 3 × Spins R 3) := κ.comap θ hθ
  have hκ0 : ∀ V, κ' V = κ (V,T V) := fun V => Kernel.comap_apply _ _ _
  set ν := μ'.restrict I with hν
  let Λ := ν.bind κ'
  have happ : ∀ B, MeasurableSet B → Λ B = ∫⁻ V, κ (V,T V) B ∂ν := by
    intro B hB
    rw [Measure.bind_apply hB κ'.measurable.aemeasurable]
    exact lintegral_congr fun V => by rw [hκ0]
  have hint : ∀ h : Spins R 3 × Spins R 3 → ℝ≥0∞, Measurable h →
      ∫⁻ z, h z ∂Λ = ∫⁻ V, ∫⁻ z, h z ∂κ (V,T V) ∂ν := by
    intro h hh
    rw [Measure.lintegral_bind κ'.measurable.aemeasurable hh.aemeasurable]
    exact lintegral_congr fun V => by rw [hκ0]
  have hbind : ∀ B, MeasurableSet B → ∫⁻ V, Pi V B ∂μ' = μ B := by
    intro B hB
    rw [← hPi,Measure.bind_apply hB Pi.measurable.aemeasurable]
  have m1 : Λ.map Prod.fst ≤ c₁ • μ := by
    refine Measure.le_iff.2 fun B hB => ?_
    rw [Measure.map_apply measurable_fst hB,happ _ (measurable_fst hB),Measure.smul_apply,
      smul_eq_mul,← hbind B hB,← lintegral_const_mul' _ _ hc₁]
    refine (lintegral_mono_ae ?_).trans (lintegral_mono' Measure.restrict_le_self le_rfl)
    filter_upwards [h1] with V hV
    rw [← Measure.map_apply measurable_fst hB]
    exact hV B
  have m2 : Λ.map Prod.snd ≤ (c₂*c₃) • μ := by
    refine Measure.le_iff.2 fun B hB => ?_
    rw [Measure.map_apply measurable_snd hB,happ _ (measurable_snd hB),Measure.smul_apply,
      smul_eq_mul,← hbind B hB]
    calc ∫⁻ V, κ (V,T V) (Prod.snd ⁻¹' B) ∂ν ≤ ∫⁻ V, c₂*Pi (T V) B ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [h2] with V hV
          rw [← Measure.map_apply measurable_snd hB]
          exact hV B
      _ = c₂*∫⁻ W, Pi W B ∂ν.map T := by
          rw [lintegral_const_mul' _ _ hc₂,lintegral_map (Pi.measurable_coe hB) hT]
      _ ≤ c₂*∫⁻ W, Pi W B ∂(c₃ • μ') := mul_le_mul_right (lintegral_mono' h3 le_rfl) _
      _ = _ := by rw [lintegral_smul_measure,smul_eq_mul,mul_assoc]
  have a1 : ∀ᵐ z ∂Λ, z.1 ∈ Gd := ae_of_ae_map measurable_fst.aemeasurable
    (ae_mono m1 (Measure.ae_smul_measure hGdμ _))
  have a2 : ∀ᵐ z ∂Λ, z.2 ∈ Gd := ae_of_ae_map measurable_snd.aemeasurable
    (ae_mono m2 (Measure.ae_smul_measure hGdμ _))
  have hG : Measurable fun z : Spins R 3 × Spins R 3 => (S z.1,z.2) :=
    (hS.comp measurable_fst).prodMk measurable_snd
  have a3 : ∀ᵐ z ∂Λ, z.1 ∈ I' ∧ (S z.1,z.2) ∈ Sc := by
    let P : Set (Spins R 3 × Spins R 3) := {z | z.1 ∈ Gd → z.2 ∈ Gd →
      z.1 ∈ I' ∧ (S z.1,z.2) ∈ Sc}
    have hP : MeasurableSet P := (measurable_fst hGd).imp ((measurable_snd hGd).imp
      ((measurable_fst hI').inter (hG hSc)))
    have h7 : ∀ᵐ z ∂Λ, z ∈ P := by
      rw [ae_iff]
      change Λ Pᶜ = 0
      rw [happ _ hP.compl,lintegral_eq_zero_iff' ?_]
      · filter_upwards [h5] with V hV
        exact hV
      · have h8 := κ'.measurable_coe hP.compl
        simp only [hκ0] at h8
        exact h8.aemeasurable
    filter_upwards [a1,a2,h7] with z b1 b2 b3
    exact b3 b1 b2
  refine ⟨Λ.map fun z => (S z.1,z.2),?_,?_,?_,?_⟩
  · rw [Measure.map_map measurable_fst hG]
    refine Measure.le_iff.2 fun B hB => ?_
    rw [Measure.map_apply (measurable_fst.comp hG) hB]
    calc Λ (Prod.fst ∘ (fun z : Spins R 3 × Spins R 3 => (S z.1,z.2)) ⁻¹' B)
        ≤ Λ (Prod.fst ⁻¹' (S ⁻¹' B ∩ I')) := by
          refine measure_mono_ae ?_
          filter_upwards [a3] with z hz hzB
          exact ⟨hzB,hz.1⟩
      _ ≤ c₁*μ (S ⁻¹' B ∩ I') := by
          rw [← Measure.map_apply measurable_fst ((hS hB).inter hI')]
          exact m1 _
      _ = c₁*((μ.restrict I').map S) B := by
          rw [Measure.map_apply hS hB,Measure.restrict_apply (hS hB)]
      _ ≤ c₁*((c₄ • μ) B) := mul_le_mul_right (h4 B) _
      _ = _ := by rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,mul_assoc]
  · rw [Measure.map_map measurable_snd hG]
    exact m2
  · refine (ae_map_iff hG.aemeasurable hSc).2 ?_
    filter_upwards [a3] with z hz using hz.2
  · let k₁ : Spins R 3 → ℝ≥0∞ := fun x => ENNReal.ofReal (‖F (S x)-F x‖^2)
    have hk₁ : Measurable k₁ := (((hF.comp hS).sub hF).norm.pow_const 2).ennreal_ofReal
    let k₂ : Spins R 3 × Spins R 3 → ℝ≥0∞ := fun z => ENNReal.ofReal (‖F (S z.1)-F z.2‖^2)
    have hk₂ : Measurable k₂ := (((hF.comp (hS.comp measurable_fst)).sub
      (hF.comp measurable_snd)).norm.pow_const 2).ennreal_ofReal
    have point : ∀ᵐ V ∂ν, ENNReal.ofReal (‖F' (T V)-F' V‖^2) ≤
        ENNReal.ofReal (3/2)*(∫⁻ z, k₁ z.1 ∂κ (V,T V))+6*(∫⁻ z, k₂ z ∂κ (V,T V))+
          6*(E V+E (T V)) := by
      filter_upwards [h6] with V hV
      have hi : ∀ g : Spins R 3 × Spins R 3 → Spins R 3, Measurable g →
          Integrable (fun z => F (g z)) (κ (V,T V)) := fun g hg =>
        Integrable.of_bound (hF.comp hg).aestronglyMeasurable M
          (Filter.Eventually.of_forall fun z => hM _)
      have i1 := hi _ measurable_fst
      have i2 := hi _ measurable_snd
      have i3 : Integrable (fun z : Spins R 3 × Spins R 3 => F (S z.1)) (κ (V,T V)) :=
        hi _ (hS.comp measurable_fst)
      have hsum : F' (T V)-F' V = (∫ z, (F (S z.1)-F z.1) ∂κ (V,T V))+
          (∫ z, (F z.2-F (S z.1)) ∂κ (V,T V))+
          (-(F' V-F' (T V)-∫ z, (F z.1-F z.2) ∂κ (V,T V))) := by
        rw [integral_sub i3 i1,integral_sub i2 i3,integral_sub i1 i2]
        ring
      rw [hsum]
      refine (sq_split _ _ _).trans ?_
      refine add_le_add (add_le_add (mul_le_mul_right ?_ _) (mul_le_mul_right ?_ _))
        (mul_le_mul_right ?_ _)
      · exact jensen_sq _ ((hF.comp (hS.comp measurable_fst)).sub (hF.comp measurable_fst))
      · refine (jensen_sq _ ((hF.comp measurable_snd).sub
          (hF.comp (hS.comp measurable_fst)))).trans (le_of_eq ?_)
        exact lintegral_congr fun z => by simp only [k₂]; rw [← norm_neg]; congr 3; simp
      · rw [norm_neg]; exact hV
    have e1 : AEMeasurable E (ν.map T) := (hE.smul_measure c₃).mono_measure h3
    have e2 : AEMeasurable E ν := hE.mono_measure Measure.restrict_le_self
    have e3 : AEMeasurable (fun V => E (T V)) ν := e1.comp_measurable hT
    have q1 : Measurable fun V => ∫⁻ z, k₁ z.1 ∂κ (V,T V) :=
      ((hk₁.comp measurable_fst).lintegral_kernel (κ := κ)).comp hθ
    have q2 : Measurable fun V => ∫⁻ z, k₂ z ∂κ (V,T V) :=
      (hk₂.lintegral_kernel (κ := κ)).comp hθ
    refine (lintegral_mono_ae point).trans ?_
    refine (lintegral_add_left ((q1.const_mul _).add (q2.const_mul _)) _).trans_le ?_
    refine (add_le_add_left (lintegral_add_left (q1.const_mul _) _).le _).trans ?_
    rw [lintegral_const_mul _ q1,lintegral_const_mul _ q2,
      lintegral_const_mul' _ _ (by norm_num : (6:ℝ≥0∞) ≠ ⊤),lintegral_add_left' e2]
    refine add_le_add (add_le_add (mul_le_mul_right ?_ _) (mul_le_mul_right ?_ _))
      (mul_le_mul_right ?_ _)
    · refine (hint (fun z => k₁ z.1) (hk₁.comp measurable_fst)).symm.le.trans ?_
      calc ∫⁻ z, k₁ z.1 ∂Λ ≤ ∫⁻ z, I'.indicator k₁ z.1 ∂Λ := by
            refine lintegral_mono_ae ?_
            filter_upwards [a3] with z hz
            rw [Set.indicator_of_mem hz.1]
        _ = ∫⁻ x, I'.indicator k₁ x ∂Λ.map Prod.fst :=
            (lintegral_map (hk₁.indicator hI') measurable_fst).symm
        _ ≤ ∫⁻ x, I'.indicator k₁ x ∂(c₁ • μ) := lintegral_mono' m1 le_rfl
        _ = _ := by rw [lintegral_smul_measure,lintegral_indicator hI',smul_eq_mul]
    · rw [← hint _ hk₂]
      unfold pairCost
      have hM' : Measurable fun z : Spins R 3 × Spins R 3 =>
          ENNReal.ofReal (‖F z.1-F z.2‖^2) := by fun_prop
      rw [lintegral_map hM' hG]
    · rw [add_mul,one_mul]
      refine add_le_add (lintegral_mono' Measure.restrict_le_self le_rfl) ?_
      calc ∫⁻ V, E (T V) ∂ν = ∫⁻ W, E W ∂ν.map T := (lintegral_map' e1 hT.aemeasurable).symm
        _ ≤ ∫⁻ W, E W ∂(c₃ • μ') := lintegral_mono' h3 le_rfl
        _ = _ := by rw [lintegral_smul_measure,smul_eq_mul]

end SigmaModel.DelInsertion
