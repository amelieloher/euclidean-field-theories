module

public import SigmaModel.Defs.FormCalc.Laws
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
import SigmaModel.Proofs.Bg.Forms.Codifferential.Rotation

/-!
# Separate exponential laws
Product law for TwoRotations and RotationScore at L4836 and L5924–L5927.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FormCalc.TwoRotations

variable {ι κ₁ κ₂ : Type} [Fintype ι] [Fintype κ₁] [Fintype κ₂] {n : ℕ}

/-- The sites of two complementary regions form a disjoint sum. -/
noncomputable def sitesEquiv (s₁ : κ₁ → ι) (s₂ : κ₂ → ι)
    (h₁ : Function.Injective s₁) (h₂ : Function.Injective s₂)
    (h : IsCompl (Set.range s₁) (Set.range s₂)) : κ₁ ⊕ κ₂ ≃ ι :=
  Equiv.ofBijective (Sum.elim s₁ s₂) (by
    constructor
    · intro a b hab
      cases a <;> cases b
      · exact congrArg Sum.inl (h₁ hab)
      · exact False.elim (Set.disjoint_left.mp h.disjoint ⟨_, rfl⟩ ⟨_, hab.symm⟩)
      · exact False.elim (Set.disjoint_left.mp h.disjoint ⟨_, hab.symm⟩ ⟨_, rfl⟩)
      · exact congrArg Sum.inr (h₂ hab)
    · intro i
      have hi : i ∈ Set.range s₁ ∪ Set.range s₂ := by
        change i ∈ Set.range s₁ ⊔ Set.range s₂
        rw [h.sup_eq_top]
        trivial
      rcases hi with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact ⟨Sum.inl a, rfl⟩
      · exact ⟨Sum.inr b, rfl⟩)

/-- Restriction to both regions identifies their product area with the full product area. -/
theorem area_split (s₁ : κ₁ → ι) (s₂ : κ₂ → ι)
    (h₁ : Function.Injective s₁) (h₂ : Function.Injective s₂)
    (h : IsCompl (Set.range s₁) (Set.range s₂)) :
    MeasurePreserving (fun q : Config ι n => (q ∘ s₁, q ∘ s₂))
      (productUnif ι n) ((productUnif κ₁ n).prod (productUnif κ₂ n)) := by
  let e := sitesEquiv s₁ s₂ h₁ h₂ h
  let F : ι → Type := fun _ => Sph n
  let _ : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  let he := (measurePreserving_piCongrLeft (fun _ : ι => sphUnif n) e).symm
  let hp := measurePreserving_sumPiEquivProdPi (X := fun _ : κ₁ ⊕ κ₂ => Sph n)
    (fun _ => sphUnif n)
  exact hp.comp he

/-- The law of the two restrictions, for additive potentials. -/
theorem expLaw_split (s₁ : κ₁ → ι) (s₂ : κ₂ → ι)
    (h₁ : Function.Injective s₁) (h₂ : Function.Injective s₂)
    (h : IsCompl (Set.range s₁) (Set.range s₂))
    (U₁ : (κ₁ → Amb n) → ℝ) (U₂ : (κ₂ → Amb n) → ℝ)
    (hu₁ : Continuous U₁) (hu₂ : Continuous U₂) :
    MeasurePreserving (fun q : Config ι n => (q ∘ s₁, q ∘ s₂))
      (expLaw fun u : ι → Amb n => U₁ (u ∘ s₁) + U₂ (u ∘ s₂))
      ((expLaw U₁).prod (expLaw U₂)) := by
  let r : Config ι n → Config κ₁ n × Config κ₂ n := fun q => (q ∘ s₁, q ∘ s₂)
  let f : Config κ₁ n → ℝ≥0∞ := fun q => ENNReal.ofReal (Real.exp (-U₁ (ambient q)))
  let g : Config κ₂ n → ℝ≥0∞ := fun q => ENNReal.ofReal (Real.exp (-U₂ (ambient q)))
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.comp (hu₁.comp Bg.Codifferential.continuous_ambient).neg).measurable
  have hg : Measurable g := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.comp (hu₂.comp Bg.Codifferential.continuous_ambient).neg).measurable
  have hr := area_split (n := n) s₁ s₂ h₁ h₂ h
  have hd : (fun q : Config ι n =>
      ENNReal.ofReal (Real.exp (-(U₁ (ambient q ∘ s₁) + U₂ (ambient q ∘ s₂))))) =
      fun q => f (r q).1 * g (r q).2 := by
    funext q
    simp only [f, g, r, neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    rfl
  let _ : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  let _ : IsFiniteMeasure (productUnif κ₁ n) := by unfold productUnif; infer_instance
  let _ : IsFiniteMeasure (productUnif κ₂ n) := by unfold productUnif; infer_instance
  let _ := Bg.Codifferential.finite_expLaw hu₁
  let _ := Bg.Codifferential.finite_expLaw hu₂
  refine ⟨hr.measurable, ?_⟩
  change (Measure.map r ((productUnif ι n).withDensity _)) =
    ((productUnif κ₁ n).withDensity f).prod ((productUnif κ₂ n).withDensity g)
  rw [hd, prod_withDensity hf hg]
  ext S hS
  rw [Measure.map_apply hr.measurable hS, withDensity_apply _ (hr.measurable hS),
    withDensity_apply _ hS]
  rw [← hr.map_eq]
  rw [← lintegral_indicator (hr.measurable hS), ← lintegral_indicator hS]
  have hm : Measurable (fun a : Config κ₁ n × Config κ₂ n => f a.1 * g a.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  rw [lintegral_map (hm.indicator hS) hr.measurable]
  apply lintegral_congr
  intro q
  by_cases hq : r q ∈ S <;> simp [Set.indicator, r] at hq ⊢ <;> simp [hq]

/-- Sums of coordinate slots over complementary sets of sites. -/
theorem sum_slots {R : Type*} [AddCommMonoid R] (s₁ : κ₁ → ι) (s₂ : κ₂ → ι)
    (h₁ : Function.Injective s₁) (h₂ : Function.Injective s₂)
    (h : IsCompl (Set.range s₁) (Set.range s₂)) (f : ι × Fin n → R) :
    ∑ c, f c = (∑ c : κ₁ × Fin n, f (s₁ c.1, c.2)) +
      ∑ c : κ₂ × Fin n, f (s₂ c.1, c.2) := by
  let e := (Equiv.sumProdDistrib κ₁ κ₂ (Fin n)).symm.trans
    ((sitesEquiv s₁ s₂ h₁ h₂ h).prodCongr (Equiv.refl (Fin n)))
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  rfl

end SigmaModel.FormCalc.TwoRotations
