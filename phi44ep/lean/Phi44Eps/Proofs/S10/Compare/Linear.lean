module

public import Phi44Eps.Proofs.S10.Compare.Norms
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Phi44Eps.Proofs.S10.Calculus.Contact
import Phi44Eps.Proofs.S10.Calculus.Gauss
import Phi44Eps.Proofs.S10.Calculus.Join
import Phi44Eps.Proofs.S10.Calculus.JoinForm
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals

/-!
# Differences of contacts and joins

Paper `paper/phi44eps.tex`, lines 3571 and 3680–3690. The contact is linear and the join is bilinear, and both commute with an orthogonal map of `ℝ³`, because `K` is invariant. So Lemma 10.6 (i) bounds the differences.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Compare

open KernelNorm LatticeOps

variable {m m' n : ℕ}

/-- The contact with the density `k` of `K`. -/
@[expose] noncomputable def contact (μ : SignedMeasure (Fin (m + 2) → Space)) : SignedMeasure (Fin m → Space) := signedConfigTrace (spaceHeatKernel 1) μ

private theorem integral_contact (μ : SignedMeasure (Fin (m + 2) → Space)) {f : (Fin m → Space) → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ z, |f z| ≤ B) :
    ∫ᵛ z, f z ∂•(contact μ) = ∫ᵛ z, spaceHeatKernel 1 (z (Fin.natAdd m 0) - z (Fin.natAdd m 1)) * f (fun i => z (Fin.castAdd 2 i)) ∂•μ :=
  integral_trace continuous_heatKernel.measurable (fun z => (heatKernel_pos z).le) heatKernel_le_one μ hf hB

private theorem contact_test {f : (Fin m → Space) → ℝ} (hf : Measurable f) (hB : ∀ z, |f z| ≤ 1) :
    (Measurable fun z : Fin (m + 2) → Space => spaceHeatKernel 1 (z (Fin.natAdd m 0) - z (Fin.natAdd m 1)) * f (fun i => z (Fin.castAdd 2 i))) ∧
      ∀ z : Fin (m + 2) → Space, |spaceHeatKernel 1 (z (Fin.natAdd m 0) - z (Fin.natAdd m 1)) * f (fun i => z (Fin.castAdd 2 i))| ≤ 1 := by
  refine ⟨(continuous_heatKernel.measurable.comp (by fun_prop)).mul (hf.comp (by fun_prop)), fun z => ?_⟩
  rw [abs_mul, abs_of_pos (heatKernel_pos _)]
  exact (mul_le_mul (heatKernel_le_one _) (hB _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem contact_sub (μ ν : SignedMeasure (Fin (m + 2) → Space)) : contact μ - contact ν = contact (μ - ν) := by
  refine ext_integral fun f hf hB => ?_
  obtain ⟨h1, h2⟩ := contact_test hf hB
  rw [integral_sub_bdd _ _ hf hB, integral_contact _ hf hB, integral_contact _ hf hB, integral_contact _ hf hB, integral_sub_bdd _ _ h1 h2]

private theorem kernel_rotate (O : Space ≃ₗᵢ[ℝ] Space) (z : Space) : spaceHeatKernel 1 (O z) = spaceHeatKernel 1 z := by simp only [spaceHeatKernel, O.norm_map]

theorem contact_rotate (O : Space ≃ₗᵢ[ℝ] Space) (μ : SignedMeasure (Fin (m + 2) → Space)) : contact (μ.map (rotateConfig O)) = (contact μ).map (rotateConfig O) := by
  refine ext_integral fun f hf hB => ?_
  obtain ⟨h1, h2⟩ := contact_test hf hB
  have hr := measurable_rotateConfig (m := m) O
  rw [integral_contact _ hf hB, integral_map_bdd _ (measurable_rotateConfig O) h1 h2, integral_map_bdd _ hr hf hB,
    integral_contact _ (f := fun z => f (rotateConfig O z)) (hf.comp hr) fun _ => hB _]
  congr 1
  funext z
  simp only [rotateConfig, ← map_sub, kernel_rotate]
  rfl

theorem exists_contact_le (m : ℕ) (hm : 1 ≤ m) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ μ : SignedMeasure (Fin (m + 2) → Space), configNorm (contact μ) ≤ C * configNorm μ := by
  obtain ⟨C, hC⟩ := kernelCalculusContact m hm
  exact ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, hC⟩

/-! ### The join -/

/-- The join with the law `K`. -/
@[expose] noncomputable def join (B : Finset (Fin n)) (μ : SignedMeasure (Fin m → Space)) (μ' : SignedMeasure (Fin m' → Space)) : SignedMeasure (Fin n → Space) := signedJoin heatLaw B μ μ'

theorem heatLaw_rotate (O : Space ≃ₗᵢ[ℝ] Space) : MeasurePreserving O heatLaw heatLaw := by
  refine ⟨O.continuous.measurable, Measure.ext fun s hs => ?_⟩
  have hO : Measurable O := O.continuous.measurable
  rw [Measure.map_apply hO hs, heatLaw, withDensity_apply _ (hO hs), withDensity_apply _ hs]
  refine Eq.trans ?_ (O.measurePreserving.setLIntegral_comp_preimage_emb O.toHomeomorph.measurableEmbedding (fun z => ENNReal.ofReal (spaceHeatKernel 1 z)) s)
  simp only [kernel_rotate]

private theorem join_test (B : Finset (Fin n)) {f : (Fin n → Space) → ℝ} (hf : Measurable f) (hB : ∀ z, |f z| ≤ 1) :
    (Measurable fun p : (Fin m → Space) × (Fin m' → Space) => ∫ v, f (joinPoints B p.1 p.2 v) ∂heatLaw) ∧
      ∀ p : (Fin m → Space) × (Fin m' → Space), |∫ v, f (joinPoints B p.1 p.2 v) ∂heatLaw| ≤ 1 * heatLaw.real Set.univ := by
  have := isFiniteMeasure_heatLaw
  have hs : StronglyMeasurable fun p : ((Fin m → Space) × (Fin m' → Space)) × Space => f (joinPoints B p.1.1 p.1.2 p.2) := (hf.comp (measurable_joinPoints B)).stronglyMeasurable
  refine ⟨hs.integral_prod_right'.measurable, fun p => ?_⟩
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun v => hB _)

theorem join_sub_left (B : Finset (Fin n)) (μ ν : SignedMeasure (Fin m → Space)) (ρ : SignedMeasure (Fin m' → Space)) : join B μ ρ - join B ν ρ = join B (μ - ν) ρ := by
  have := isFiniteMeasure_heatLaw
  refine ext_integral fun f hf hB => ?_
  obtain ⟨h1, h2⟩ := join_test (m := m) (m' := m') B hf hB
  obtain ⟨K, hK⟩ := exists_bound_inner ρ h2
  simp only [join]
  rw [integral_sub_bdd _ _ hf hB, integral_join _ _ _ _ hf hB, integral_join _ _ _ _ hf hB, integral_join _ _ _ _ hf hB, integral_prod_bdd _ _ h1 h2, integral_prod_bdd _ _ h1 h2,
    integral_prod_bdd _ _ h1 h2, integral_sub_bdd _ _ (measurable_inner ρ h1) hK]

theorem join_sub_right (B : Finset (Fin n)) (μ : SignedMeasure (Fin m → Space)) (ρ ρ' : SignedMeasure (Fin m' → Space)) : join B μ ρ - join B μ ρ' = join B μ (ρ - ρ') := by
  have := isFiniteMeasure_heatLaw
  refine ext_integral fun f hf hB => ?_
  obtain ⟨h1, h2⟩ := join_test (m := m) (m' := m') B hf hB
  have h1' : Measurable fun p : (Fin m' → Space) × (Fin m → Space) => ∫ v, f (joinPoints B p.2 p.1 v) ∂heatLaw := h1.comp measurable_swap
  obtain ⟨K, hK⟩ := exists_bound_inner μ (g := fun p : (Fin m' → Space) × (Fin m → Space) => ∫ v, f (joinPoints B p.2 p.1 v) ∂heatLaw) fun p => h2 (p.2, p.1)
  simp only [join]
  rw [integral_sub_bdd _ _ hf hB, integral_join _ _ _ _ hf hB, integral_join _ _ _ _ hf hB, integral_join _ _ _ _ hf hB, integral_prod_symm_bdd _ _ h1 h2, integral_prod_symm_bdd _ _ h1 h2,
    integral_prod_symm_bdd _ _ h1 h2]
  exact (integral_sub_bdd ρ ρ' (measurable_inner μ h1') hK).symm

private theorem joinPoints_rotate (O : Space ≃ₗᵢ[ℝ] Space) (B : Finset (Fin n)) (z : Fin m → Space) (z' : Fin m' → Space) (v : Space) :
    joinPoints B (rotateConfig O z) (rotateConfig O z') (O v) = rotateConfig O (joinPoints B z z' v) := by
  have h {k : ℕ} (z : Fin k → Space) (j : ℕ) : pointAt (rotateConfig O z) j = O (pointAt z j) := by
    unfold pointAt
    split_ifs <;> simp [rotateConfig]
  funext i
  simp only [joinPoints, h, rotateConfig]
  split_ifs <;> simp

theorem join_rotate (O : Space ≃ₗᵢ[ℝ] Space) (B : Finset (Fin n)) (μ : SignedMeasure (Fin m → Space)) (μ' : SignedMeasure (Fin m' → Space)) :
    join B (μ.map (rotateConfig O)) (μ'.map (rotateConfig O)) = (join B μ μ').map (rotateConfig O) := by
  have := isFiniteMeasure_heatLaw
  refine ext_integral fun f hf hB => ?_
  obtain ⟨h1, h2⟩ := join_test (m := m) (m' := m') B hf hB
  have hr := measurable_rotateConfig (m := n) O
  have hrm := measurable_rotateConfig (m := m) O
  have hrm' := measurable_rotateConfig (m := m') O
  obtain ⟨g1, g2⟩ := join_test (m := m) (m' := m') B (f := fun z => f (rotateConfig O z)) (hf.comp hr) fun _ => hB _
  obtain ⟨K, hK⟩ := exists_bound_inner (μ'.map (rotateConfig O)) h2
  simp only [join]
  rw [integral_map_bdd _ hr hf hB, integral_join _ _ _ _ hf hB, integral_join _ _ _ _ (f := fun z => f (rotateConfig O z)) (hf.comp hr) fun _ => hB _, integral_prod_bdd _ _ h1 h2,
    integral_prod_bdd _ _ g1 g2, integral_map_bdd _ hrm (measurable_inner _ h1) hK]
  congr 1
  funext z
  rw [integral_map_bdd _ hrm' (f := fun y => ∫ v, f (joinPoints B (rotateConfig O z) y v) ∂heatLaw) (h1.comp measurable_prodMk_left) fun y => h2 (_, y)]
  congr 1
  funext z'
  dsimp only
  rw [← (heatLaw_rotate O).integral_comp O.toHomeomorph.measurableEmbedding]
  simp only [joinPoints_rotate]

/-- The bound of a join, and of the difference of two joins. -/
theorem exists_join_sub (n : ℕ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ B : Finset (Fin n), B.Nonempty → Bᶜ.Nonempty → ∀ m m' : ℕ, #B + 1 = m → #Bᶜ + 1 = m' →
    ∀ (μ ν : SignedMeasure (Fin m → Space)) (μ' ν' : SignedMeasure (Fin m' → Space)),
      configNorm (join B μ μ') ≤ C * (configNorm μ * configNorm μ') ∧
      configNorm (join B μ μ' - join B ν ν') ≤ C * (configNorm (μ - ν) * configNorm μ' + configNorm ν * configNorm (μ' - ν')) := by
  obtain ⟨C, hC⟩ := kernelCalculusJoin n
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun B hB hB' m m' hm hm' μ ν μ' ν' => ⟨hC B hB hB' m m' hm hm' _ _, ?_⟩⟩
  have hn : 1 ≤ n := by obtain ⟨i, -⟩ := hB; have := i.isLt; omega
  refine (configNorm_triangle hn _ (join B ν μ') _).trans ?_
  rw [join_sub_left, join_sub_right, mul_add]
  exact add_le_add (hC B hB hB' m m' hm hm' _ _) (hC B hB hB' m m' hm hm' _ _)

end Phi44Eps.Proofs.Compare
