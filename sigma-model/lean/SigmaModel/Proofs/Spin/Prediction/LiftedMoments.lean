module

public import SigmaModel.Proofs.Spin.Prediction.Tail
public import SigmaModel.Proofs.Spin.Prediction.Paths

/-!
# Lifted marginal estimates
L3535–L3539. The estimates on a rectangular period pass to the lifted
window, including when the output function is read through projection.
-/

public section

namespace SigmaModel.SpinPredictionBounds

open MeasureTheory
open scoped ENNReal NNReal

theorem lift_measurePreserving {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) (S : Finset Lattice) (μ : Measure (Config G n)) :
    MeasurePreserving (spinRestrict T S) μ (μ.map (spinRestrict T S)) := by
  exact ⟨Measurable.of_eval fun _ => measurable_pi_apply _, rfl⟩

theorem lp_lift {G E : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    [NormedAddCommGroup E] (T : Periods G) (S : Finset Lattice)
    (μ : Measure (Config G n)) (p : ℝ≥0) (F : Config S n → E) (A : ℝ)
    (hF : SpinLpLe (μ.map (spinRestrict T S)) p F A) :
    SpinLpLe μ p (fun v => F (spinRestrict T S v)) A := by
  refine ⟨hF.1.comp_measurable (lift_measurePreserving T S μ).measurable,?_⟩
  change eLpNorm (F ∘ spinRestrict T S) _ μ ≤ _
  rw [eLpNorm_comp_measurePreserving hF.1.aestronglyMeasurable
    (lift_measurePreserving T S μ)]
  exact hF.2

theorem lifted_chords (Kc : ℝ) (hKc : 1 ≤ Kc) (M : ℝ) :
    ∃ b₀ : ℝ, 1 < b₀ ∧
    ∀ {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
      (T : Periods G) (b : ℝ) (μ : Measure (Config G n)) [IsProbabilityMeasure μ],
      b₀ ≤ b →
      (∀ x : Lattice, ∀ d : Fin 2, ∀ p : ℕ, Even p → 2 ≤ p →
        (p:ℝ) ≤ Real.log b ^ (3/2:ℝ) →
        eLpNorm (fun v => (v (T.proj (x+unitStep d)) : Amb n)-v (T.proj x))
          (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (Kc*(Real.sqrt p+1)*spinNoise b)) →
      ∀ o : Lattice,
      let S := spinWindow o (spinRadius 1 b)
      let ν := μ.map (spinRestrict T S)
      ν {v | ¬ spinGood b 1 v} ≤ ENNReal.ofReal (b^(-M)) ∧
      ∀ (p : ℕ), Even p → 2 ≤ p → (p:ℝ) ≤ Real.log b ^ (3/2:ℝ) →
      ∀ (Y y : S), SpinLpLe ν p (fun v => (v y : Amb n)-v Y)
        (2*Kc*(Real.sqrt p+1)*spinNoise b*euclNorm (y.1-Y.1)) := by
  obtain ⟨c,C,b₁,hc,hC,hb₁,hbond⟩ := bond_tail Kc hKc
  obtain ⟨b₂,hb₂,htail⟩ := window_tail hc hC M
  refine ⟨max b₁ b₂,hb₁.trans_le (le_max_left _ _),?_⟩
  intro G _ _ n T b μ _ hb hch o S ν
  let f := fun x : Lattice => fun v : Config G n => (v (T.proj x) : Amb n)
  have hf (x : Lattice) : StronglyMeasurable (f x) :=
    (continuous_subtype_val.comp (continuous_apply _)).stronglyMeasurable
  have hmp := lift_measurePreserving T S μ
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hmp.measurable.aemeasurable).2 inferInstance
  have hpair (Y y : S) : Continuous (fun v : Config S n => (v y : Amb n)-v Y) := by fun_prop
  have hnorm (Y y : S) (p : ℝ≥0∞) :
      eLpNorm (fun v : Config S n => (v y : Amb n)-v Y) p ν =
      eLpNorm (f y.1-f Y.1) p μ := by
    symm
    exact eLpNorm_comp_measurePreserving (hpair Y y).stronglyMeasurable.aestronglyMeasurable hmp
  refine ⟨htail b ((le_max_right _ _).trans hb) o ν ?_,?_⟩
  · intro e he
    have he' := (Finset.mem_filter.mp he).2
    obtain ⟨d,hd⟩ := he'
    exact hbond ν b _ ((le_max_left _ _).trans hb)
      (hpair e.1 e.2).stronglyMeasurable (fun p hp h₂ hmax => by
        rw [hnorm]
        change eLpNorm (fun v => (v (T.proj e.2.1) : Amb n)-v (T.proj e.1.1)) _ μ ≤ _
        rw [hd]
        exact hch e.1.1 d p hp h₂ hmax)
  · intro p hp h₂ hmax Y y
    refine ⟨(hpair Y y).stronglyMeasurable,?_⟩
    have hp' : 1 ≤ (p : ℝ≥0) := by exact_mod_cast (show 1 ≤ p by omega)
    have h := spatial_path_moment μ (p:ℝ≥0) hp' f hf
      (Kc*(Real.sqrt p+1)*spinNoise b) (by unfold spinNoise; positivity)
      (fun x d => by
        change eLpNorm (fun v => (v (T.proj (x+unitStep d)) : Amb n)-v (T.proj x)) _ μ ≤ _
        simpa only [ENNReal.coe_natCast, ENNReal.ofReal_natCast] using hch x d p hp h₂ hmax)
      Y.1 y.1
    rw [hnorm]
    exact h.trans_eq (by congr 1; ring)

end SigmaModel.SpinPredictionBounds
