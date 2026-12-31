module

public import SigmaModel.Proofs.Bg.Forms.CostSmooth.Smooth
public import SigmaModel.Proofs.Bg.Forms.Laws.LawInstances
public import SigmaModel.Proofs.Loc.ActionDerivative.CompactIntegral
public import SigmaModel.Proofs.Loc.ActionDerivative.Branches
public import SigmaModel.Proofs.Bg.Sphere.Group.Uniform

/-! Ambient exterior fields and normalized smooth exponential laws for CostSmooth (L5869). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.Bg.CostSmooth

open FormCalc

variable {ι Θ : Type} [Fintype ι] {n : ℕ}

@[expose] noncomputable def partition (U : (ι → Amb n) → ℝ) : ℝ :=
  ∫ q, Real.exp (-U (ambient q)) ∂productUnif ι n

theorem partition_pos (hn : 0 < n) {U : (ι → Amb n) → ℝ} (hU : Continuous U) :
    0 < partition U := by
  let := isProbabilityMeasure_sphUnif hn
  have : IsProbabilityMeasure (productUnif ι n) := by unfold productUnif; infer_instance
  exact LocDerivative.integral_pos_compact _
    (Real.continuous_exp.comp (hU.comp Codifferential.continuous_ambient).neg)
    (fun _ => Real.exp_pos _)

theorem expLaw_mass (hn : 0 < n) {U : (ι → Amb n) → ℝ} (hU : Continuous U) :
    expLaw U Set.univ = ENNReal.ofReal (partition U) := by
  let := isProbabilityMeasure_sphUnif hn
  have : IsProbabilityMeasure (productUnif ι n) := by unfold productUnif; infer_instance
  have hc : Continuous (fun q : Config ι n => Real.exp (-U (ambient q))) :=
    Real.continuous_exp.comp (hU.comp Codifferential.continuous_ambient).neg
  have hi := hc.integrable_of_hasCompactSupport (μ := productUnif ι n)
    (HasCompactSupport.of_compactSpace _)
  rw [expLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, partition,
    ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => (Real.exp_pos _).le)]

theorem partition_add_const (U : (ι → Amb n) → ℝ) (c : ℝ) :
    partition (fun u => U u + c) = Real.exp (-c) * partition U := by
  unfold partition
  simp_rw [neg_add, Real.exp_add, mul_comm (Real.exp (-_)) (Real.exp (-c))]
  rw [integral_const_mul]

@[expose] noncomputable def normalizedPotential (U : (ι → Amb n) → ℝ) : (ι → Amb n) → ℝ :=
  fun u => U u + Real.log (partition U)

theorem normalizedLaw_probability (hn : 0 < n) {U : (ι → Amb n) → ℝ}
    (hU : Continuous U) : IsProbabilityMeasure (expLaw (normalizedPotential U)) := by
  refine ⟨?_⟩
  unfold normalizedPotential
  rw [expLaw_mass hn (U := fun u => U u + Real.log (partition U))
    (hU.add continuous_const), partition_add_const, Real.exp_neg,
    Real.exp_log (partition_pos hn hU),
    inv_mul_cancel₀ (partition_pos hn hU).ne', ENNReal.ofReal_one]

theorem normalizedPotential_smooth [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [FiniteDimensional ℝ Θ] (hn : 0 < n) (U : Θ → (ι → Amb n) → ℝ)
    (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun z : Θ × (ι → Amb n) => U z.1 z.2)) :
    ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun z : Θ × (ι → Amb n) => normalizedPotential (U z.1) z.2) := by
  let := isProbabilityMeasure_sphUnif hn
  have : IsProbabilityMeasure (productUnif ι n) := by unfold productUnif; infer_instance
  have hs : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun θ => partition (U θ)) :=
    (LocDerivative.compact_integral (productUnif ι n) hU.neg.exp
      Codifferential.continuous_ambient).1
  have hlog := hs.log (fun θ => (partition_pos hn
    (hU.continuous.comp (continuous_const.prodMk continuous_id))).ne')
  exact hU.add (hlog.comp contDiff_fst)

theorem condLaw_normalizedPotential (hn : 0 < n) {t w : ℕ} (β : ℝ)
    (Q : Finset (Site t w)) (η : Config (Site t w) n) :
    condLaw β Q η = expLaw (normalizedPotential
      (pairPotential β (bondCount (Subtype.val : Q → Site t w)) (exteriorField Q η))) := by
  let U := pairPotential β (bondCount (Subtype.val : Q → Site t w)) (exteriorField Q η)
  have hU : Continuous U := by unfold U pairPotential; fun_prop
  obtain ⟨c, hc⟩ := (LawInstances.proof n t w hn β).1 Q η
  have he : condLaw β Q η = expLaw (fun u => U u + c) := by
    simpa [U, withDensity_one] using hc (fun _ => 0) continuous_const
  have := isProbabilityMeasure_condLaw hn β Q η
  have hm := measure_univ (μ := condLaw β Q η)
  rw [he, expLaw_mass hn (U := fun u => U u + c) (hU.add continuous_const),
    partition_add_const] at hm
  have hp := partition_pos hn hU
  have hreal : Real.exp (-c) * partition U = 1 := by
    have h := congrArg ENNReal.toReal hm
    simpa [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le hp.le)] using h
  have hec : partition U = Real.exp c := by
    rw [Real.exp_neg, inv_mul_eq_div, div_eq_iff (Real.exp_pos _).ne'] at hreal
    simpa using hreal
  change condLaw β Q η = expLaw (fun u => U u + Real.log (partition U))
  rw [he, hec, Real.log_exp]

variable {t w : ℕ}

/-- The ambient exterior field, read from a finite set containing the outer neighbours. -/
noncomputable def ambientExterior (Q X : Finset (Site t w)) (u : X → Amb n) : Q → Amb n :=
  fun x => ∑ i : Fin 2,
    ((if (x : Site t w) + step t w i ∈ Q then 0 else
        if h : (x : Site t w) + step t w i ∈ X then u ⟨_, h⟩ else 0) +
      (if (x : Site t w) - step t w i ∈ Q then 0 else
        if h : (x : Site t w) - step t w i ∈ X then u ⟨_, h⟩ else 0))

theorem ambientExterior_forward_mem (Q : Finset (Site t w)) (x : Q) (i : Fin 2)
    (h : (x : Site t w) + step t w i ∉ Q) :
    (x : Site t w) + step t w i ∈ exteriorNeighbours Q :=
  ⟨h, x, x.property, i, Or.inl rfl⟩

theorem ambientExterior_backward_mem (Q : Finset (Site t w)) (x : Q) (i : Fin 2)
    (h : (x : Site t w) - step t w i ∉ Q) :
    (x : Site t w) - step t w i ∈ exteriorNeighbours Q :=
  ⟨h, x, x.property, i, Or.inr (sub_add_cancel _ _).symm⟩

theorem ambientExterior_agrees (Q X : Finset (Site t w))
    (hX : exteriorNeighbours Q ⊆ (X : Set (Site t w))) (η : Config (Site t w) n) :
    ambientExterior Q X (fun x => (η x : Amb n)) = exteriorField Q η := by
  funext x
  unfold ambientExterior exteriorField
  apply Finset.sum_congr rfl
  intro i _
  have hpX (h : (x : Site t w) + step t w i ∉ Q) :
      (x : Site t w) + step t w i ∈ X := hX (ambientExterior_forward_mem Q x i h)
  have hmX (h : (x : Site t w) - step t w i ∉ Q) :
      (x : Site t w) - step t w i ∈ X := hX (ambientExterior_backward_mem Q x i h)
  by_cases hp : (x : Site t w) + step t w i ∈ Q <;>
    by_cases hm : (x : Site t w) - step t w i ∈ Q <;> simp [hp, hm, hpX, hmX]

theorem ambientExterior_local (Q X : Finset (Site t w)) (u v : X → Amb n)
    (h : ∀ x : X, (x : Site t w) ∈ exteriorNeighbours Q → u x = v x) :
    ambientExterior Q X u = ambientExterior Q X v := by
  funext x
  unfold ambientExterior
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  · split
    · rfl
    · rename_i hx
      split
      · exact h _ (ambientExterior_forward_mem Q x i hx)
      · rfl
  · split
    · rfl
    · rename_i hx
      split
      · exact h _ (ambientExterior_backward_mem Q x i hx)
      · rfl

theorem ambientExterior_rotate (Q X : Finset (Site t w)) (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (u : X → Amb n) :
    ambientExterior Q X (fun x => g (u x)) = fun x => g (ambientExterior Q X u x) := by
  funext x
  unfold ambientExterior
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_add]
  congr 1 <;> split <;> simp only [map_zero] <;> split <;> simp

theorem ambientExterior_smooth (Q X : Finset (Site t w)) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (ambientExterior Q X : (X → Amb n) → Q → Amb n) := by
  apply contDiff_pi.2
  intro x
  unfold ambientExterior
  apply ContDiff.sum
  intro i _
  apply ContDiff.add
  · split
    · exact contDiff_const
    · split
      · exact contDiff_apply ℝ (Amb n) _
      · exact contDiff_const
  · split
    · exact contDiff_const
    · split
      · exact contDiff_apply ℝ (Amb n) _
      · exact contDiff_const

theorem pairPotential_joint_smooth (β : ℝ) (c : ι → ι → ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun z : (ι → Amb n) × (ι → Amb n) => pairPotential β c z.1 z.2) := by
  have h₁ (x : ι) : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun z : (ι → Amb n) × (ι → Amb n) => z.1 x) :=
    (contDiff_apply ℝ (Amb n) x).comp contDiff_fst
  have h₂ (x : ι) : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun z : (ι → Amb n) × (ι → Amb n) => z.2 x) :=
    (contDiff_apply ℝ (Amb n) x).comp contDiff_snd
  have hb (x y : ι) := (h₂ x).inner ℝ (h₂ y)
  have hg (x : ι) := (h₁ x).inner ℝ (h₂ x)
  unfold pairPotential
  fun_prop

theorem pairPotential_rotate (β : ℝ) (c : ι → ι → ℝ) (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (v u : ι → Amb n) :
    pairPotential β c (fun x => g (v x)) (fun x => g (u x)) = pairPotential β c v u := by
  simp [pairPotential, LinearIsometryEquiv.inner_map_map]

end SigmaModel.Bg.CostSmooth
