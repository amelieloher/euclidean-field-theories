module

public import KPZ.Defs.SHF.FreeEnergy
public import KPZ.Statements.Foundations.Products
public import KPZ.Statements.Sec08.Removal
public import KPZ.Proofs.SHF.Fluctuations.DiskMass.Basic
import KPZ.Proofs.SHF.Fluctuations.DiskMass.Split
import KPZ.Proofs.SHF.Fluctuations.DiskMass.Compose
import KPZ.Proofs.SHF.Fluctuations.DiskMass.HeatStart

/-!
# Step 2 of the proof of Lemma 6.2 of the SHF paper: the removed sets

Source: `paper-shf/sections/06-fluctuations.tex:122`: "We remove the noise during `(1/2, 3/2)`, the
middle half of `[0,2]`, and then during `(T-1,T)`, the middle half of `[T-3/2,T+1/2]`. ... The
noise that remains acts during `[0,1/2] ∪ [3/2,T-1]`."

* `remSet1 T = [0,T] ∖ middleHalf 0 2`, `remSet2 T = remSet1 T ∖ middleHalf (T-3/2) (T+1/2)`.
* `isActiveSet_Icc`, `isActiveSet_remSet1`: the sets of Lemma 6.1.
* `remSet2_inter_start`: on `[0,1/2]` the noise of `remSet2 T` is on (up to a null set).
* `lintegral_remSet2`: `∫ Π^{remSet2 T}_{1/2,T+1}(z,y) dy = ∫ Π^{[3/2,T-1]}_{1/2,T}(z,y') dy'`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SHF.DiskMassProof

/-- `[0,T]` with the noise of `(1/2, 3/2)` removed. -/
@[expose] def remSet1 (T : ℝ) : Set ℝ := Icc 0 T \ middleHalf 0 2

/-- `[0,T]` with the noise of `(1/2, 3/2)` and of `(T-1, T)` removed. -/
@[expose] def remSet2 (T : ℝ) : Set ℝ := remSet1 T \ middleHalf (T - 3 / 2) (T + 1 / 2)

theorem measurableSet_remSet1 (T : ℝ) : MeasurableSet (remSet1 T) :=
  measurableSet_Icc.diff measurableSet_Icc

theorem measurableSet_remSet2 (T : ℝ) : MeasurableSet (remSet2 T) :=
  (measurableSet_remSet1 T).diff measurableSet_Icc

theorem remSet1_eq {T : ℝ} (hT : 1 / 2 ≤ T) : remSet1 T = Ico 0 (1 / 2) ∪ Ioc (3 / 2) T := by
  ext u
  simp only [remSet1, middleHalf, mem_sdiff, mem_Icc, mem_union, mem_Ico, mem_Ioc]
  constructor
  · rintro ⟨⟨h0, hu0⟩, h1⟩
    by_cases hu : u < 1 / 2
    · exact Or.inl ⟨h0, hu⟩
    · refine Or.inr ⟨?_, hu0⟩
      by_contra hc
      exact h1 ⟨by linarith, by linarith⟩
  · rintro (⟨h0, hu⟩ | ⟨hu, hT⟩)
    · exact ⟨⟨h0, by linarith⟩, fun h => by linarith [h.1]⟩
    · exact ⟨⟨by linarith, hT⟩, fun h => by linarith [h.2]⟩

theorem isActiveSet_Icc (a b : ℝ) : IsActiveSet (Icc a b) := by
  classical
  refine ⟨{Icc a b}, ?_, by simp⟩
  intro K hK
  rw [Finset.mem_singleton] at hK
  subst hK
  exact ⟨ordConnected_Icc, Metric.isBounded_Icc a b⟩

theorem isActiveSet_remSet1 {T : ℝ} (hT : 1 / 2 ≤ T) : IsActiveSet (remSet1 T) := by
  classical
  refine ⟨{Ico 0 (1 / 2), Ioc (3 / 2) T}, ?_, ?_⟩
  · intro K hK
    simp only [Finset.mem_insert, Finset.mem_singleton] at hK
    rcases hK with rfl | rfl
    · exact ⟨ordConnected_Ico, Metric.isBounded_Ico _ _⟩
    · exact ⟨ordConnected_Ioc, Metric.isBounded_Ioc _ _⟩
  · rw [remSet1_eq hT]
    simp

theorem remSet2_inter_start {T : ℝ} (hT : 3 ≤ T) :
    remSet2 T ∩ Icc 0 (1 / 2) =ᵐ[volume] Icc 0 (1 / 2) ∩ Icc 0 (1 / 2) := by
  have h : remSet2 T ∩ Icc 0 (1 / 2) = Ico 0 (1 / 2) := by
    ext u
    simp only [remSet2, remSet1, middleHalf, mem_sdiff, mem_Icc, mem_inter_iff, mem_Ico]
    constructor
    · rintro ⟨⟨⟨⟨h0, _⟩, h1⟩, _⟩, _, hu⟩
      refine ⟨h0, ?_⟩
      by_contra hc
      exact h1 ⟨by linarith, by linarith⟩
    · rintro ⟨h0, hu⟩
      exact ⟨⟨⟨⟨h0, by linarith⟩, fun h => by linarith [h.1]⟩, fun h => by linarith [h.1]⟩,
        h0, hu.le⟩
  rw [h, inter_self]
  exact Ico_ae_eq_Icc

theorem remSet2_inter_end (T : ℝ) :
    (remSet2 T ∩ Icc (1 / 2) T) ∩ Icc (1 / 2) T = Ioo (3 / 2) (T - 1) := by
  ext u
  simp only [remSet2, remSet1, middleHalf, mem_sdiff, mem_Icc, mem_inter_iff, mem_Ioo]
  constructor
  · rintro ⟨⟨⟨⟨⟨_, hT'⟩, h1⟩, h2⟩, hu, _⟩, _⟩
    constructor
    · by_contra hc
      exact h1 ⟨by linarith, by linarith⟩
    · by_contra hc
      exact h2 ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨⟨⟨⟨by linarith, by linarith⟩, fun h => by linarith [h.2]⟩,
      fun h => by linarith [h.1]⟩, by linarith, by linarith⟩, by linarith, by linarith⟩

section Kernel

variable (η : Mollifier) {d v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- **The function `Π`**: `∫ Π^{remSet2 T}_{1/2,T+1}(z,y) dy = ∫ Π^{[3/2,T-1]}_{1/2,T}(z,y') dy'`. -/
theorem lintegral_remSet2 (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) {T : ℝ}
    (hT : 3 ≤ T) (z : Plane) (ω : Ω) :
    ∫⁻ y, transitionKernel η d v ξ (remSet2 T) (1 / 2) (T + 1) z y ω =
      ∫⁻ y, transitionKernel η d v ξ (Icc (3 / 2) (T - 1)) (1 / 2) T z y ω := by
  set J := remSet2 T ∩ Icc (1 / 2) T with hJ
  have hJm : MeasurableSet J := (measurableSet_remSet2 T).inter measurableSet_Icc
  have hsub : remSet2 T ⊆ Icc 0 T := fun u hu => hu.1.1
  have e1 : ∀ y, transitionKernel η d v ξ (remSet2 T) (1 / 2) (T + 1) z y ω =
      transitionKernel η d v ξ J (1 / 2) (T + 1) z y ω := by
    intro y
    refine transitionKernel_congr_ae η hd hv (measurableSet_remSet2 T) hJm ?_ z y ω
    have : remSet2 T ∩ Icc (1 / 2) (T + 1) = J ∩ Icc (1 / 2) (T + 1) := by
      ext u
      simp only [hJ, mem_inter_iff, mem_Icc]
      constructor
      · rintro ⟨hu, h1, h2⟩
        exact ⟨⟨hu, h1, (hsub hu).2⟩, h1, h2⟩
      · rintro ⟨⟨hu, _⟩, h⟩
        exact ⟨hu, h⟩
    rw [this]
  have e2 : ∀ y, transitionKernel η d v ξ J (1 / 2) T z y ω =
      transitionKernel η d v ξ (Icc (3 / 2) (T - 1)) (1 / 2) T z y ω := by
    intro y
    refine transitionKernel_congr_ae η hd hv hJm measurableSet_Icc ?_ z y ω
    rw [hJ, remSet2_inter_end T,
      inter_eq_left.2 (Icc_subset_Icc (by norm_num) (by linarith) : Icc (3 / 2) (T - 1) ⊆ _)]
    exact Ioo_ae_eq_Icc
  simp_rw [e1, ← e2]
  have hT2 : (1 / 2 : ℝ) < T := by linarith
  exact lintegral_transitionKernel_split_right η hd hv ENNReal.zero_lt_top hξ.measurable_uncurry
    hJm hT2 (by linarith : T < T + 1) inter_subset_right z ω
    ((measurable_transitionKernel η hξ hd hv hJm hT2 ω).comp
      (f := fun y : Plane => (z, y)) (measurable_const.prodMk measurable_id))

end Kernel

end KPZ.SHF.DiskMassProof
