module

public import Phi44Eps.Proofs.S10.LatticeOperations.Atoms
public import Phi44Eps.Proofs.S10.LateLaw.Kit
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals

/-!
# Measures that depend continuously on the length

Paper `paper/phi44eps.tex`, lines 3561–3565. The coefficients and the forcing of (e.fix.evolution) are continuous in the length, against bounded continuous test functions. A family of measures `Moves` at the length `R`
if near `R` it consists of atoms whose weights are `Dominated` and whose points are continuous; this is stable under images and convolutions, and it gives the weak continuity `WeakAt`, which is stable under linear operations.
-/

public section

open Finset MeasureTheory Filter
open scoped Topology

namespace Phi44Eps.Proofs.Compare

open LatticeOps LateFixed

theorem integral_add_bdd {X : Type*} [MeasurableSpace X] (μ ν : SignedMeasure X) {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    ∫ᵛ x, f x ∂•(μ + ν) = ∫ᵛ x, f x ∂•μ + ∫ᵛ x, f x ∂•ν :=
  VectorMeasure.integral_add_vectorMeasure (integrable_bdd μ hf hB) (integrable_bdd ν hf hB)

theorem integral_smul_signed {X : Type*} [MeasurableSpace X] (c : ℝ) (μ : SignedMeasure X) (f : X → ℝ) : ∫ᵛ x, f x ∂•(c • μ) = c * ∫ᵛ x, f x ∂•μ :=
  VectorMeasure.integral_smul_vectorMeasure _ _

variable {X Y : Type*} [MeasurableSpace X] [TopologicalSpace X] [MeasurableSpace Y] [TopologicalSpace Y] {R : ℝ}

/-- Near `R` the measures consist of atoms with dominated weights and continuous points. -/
@[expose] def Moves (R : ℝ) (ν : ℝ → SignedMeasure X) : Prop :=
  ∃ (ι : Type) (w : ℝ → ι → ℝ) (p : ℝ → ι → X), Dominated R w ∧ (∀ i, ContinuousAt (fun r => p r i) R) ∧ ∀ᶠ r in 𝓝 R, ν r = atoms (w r) (p r)

/-- The integrals of bounded continuous functions are continuous at `R`. -/
@[expose] def WeakAt (R : ℝ) (ν : ℝ → SignedMeasure X) : Prop := ∀ F : X → ℝ, Continuous F → (∃ A : ℝ, ∀ x, |F x| ≤ A) → ContinuousAt (fun r => ∫ᵛ x, F x ∂•(ν r)) R

theorem Dominated.eventually_summable {ι : Type*} {w : ℝ → ι → ℝ} (h : Dominated R w) : ∀ᶠ r in 𝓝 R, Summable fun i => |w r i| := by
  obtain ⟨-, M, hM, h⟩ := h
  exact h.mono fun r h => Summable.of_nonneg_of_le (fun _ => abs_nonneg _) h hM

theorem tendsto_scale (N R : ℝ) : Tendsto (fun r => N * r) (𝓝 R) (𝓝 (N * R)) := (continuous_const.mul continuous_id).tendsto R

theorem Dominated.scale {ι : Type*} {N : ℝ} {w : ℝ → ι → ℝ} (h : Dominated (N * R) w) : Dominated R fun r => w (N * r) := by
  obtain ⟨hc, M, hM, h⟩ := h
  exact ⟨fun x => (hc x).tendsto.comp (tendsto_scale N R), M, hM, (tendsto_scale N R).eventually h⟩

theorem Moves.scale {N : ℝ} {ν : ℝ → SignedMeasure X} (h : Moves (N * R) ν) : Moves R fun r => ν (N * r) := by
  obtain ⟨ι, w, p, hw, hp, h⟩ := h
  exact ⟨ι, fun r => w (N * r), fun r => p (N * r), Dominated.scale hw, fun i => (hp i).tendsto.comp (tendsto_scale N R), (tendsto_scale N R).eventually h⟩

theorem Moves.congr {ν ν' : ℝ → SignedMeasure X} (h : Moves R ν) (he : ∀ᶠ r in 𝓝 R, ν' r = ν r) : Moves R ν' := by
  obtain ⟨ι, w, p, hw, hp, h⟩ := h
  exact ⟨ι, w, p, hw, hp, by filter_upwards [h, he] with r h he; rw [he, h]⟩

theorem Moves.map [MeasurableSingletonClass X] [MeasurableSingletonClass Y] {ν : ℝ → SignedMeasure X} (h : Moves R ν) {φ : X → Y} (hφ : Continuous φ) (hm : Measurable φ) :
    Moves R fun r => (ν r).map φ := by
  obtain ⟨ι, w, p, hw, hp, h⟩ := h
  refine ⟨ι, w, fun r i => φ (p r i), hw, fun i => hφ.continuousAt.comp (hp i), ?_⟩
  filter_upwards [h, Dominated.eventually_summable hw] with r h hs
  rw [h, atoms_map hs _ hm]

theorem Moves.conv [MeasurableSingletonClass X] [Add X] [ContinuousAdd X] [MeasurableAdd₂ X] {ν ρ : ℝ → SignedMeasure X} (h : Moves R ν) (h' : Moves R ρ) :
    Moves R fun r => signedConv (ν r) (ρ r) := by
  obtain ⟨ι, w, p, hw, hp, h⟩ := h
  obtain ⟨κ, w', p', hw', hp', h'⟩ := h'
  refine ⟨ι × κ, fun r k => w r k.1 * w' r k.2, fun r k => p r k.1 + p' r k.2, hw.prod hw', fun k => (hp k.1).add (hp' k.2), ?_⟩
  filter_upwards [h, h', Dominated.eventually_summable hw, Dominated.eventually_summable hw'] with r h h' hs hs'
  rw [h, h', atoms_conv hs hs']

theorem Moves.smul [MeasurableSingletonClass X] {ν : ℝ → SignedMeasure X} (h : Moves R ν) {φ : ℝ → ℝ} (hφ : ContinuousAt φ R) : Moves R fun r => φ r • ν r := by
  obtain ⟨ι, w, p, hw, hp, h⟩ := h
  refine ⟨ι, fun r i => φ r * w r i, p, hw.smul hφ, hp, ?_⟩
  filter_upwards [h, Dominated.eventually_summable hw, Dominated.eventually_summable (hw.smul hφ)] with r h hs hs'
  refine ext_integral fun f hf hB => ?_
  rw [h, VectorMeasure.integral_smul_vectorMeasure _ _, integral_atoms hs _ hf hB, integral_atoms hs' _ hf hB, smul_eq_mul, ← tsum_mul_left]
  exact tsum_congr fun i => (mul_assoc _ _ _).symm

variable [OpensMeasurableSpace X] [MeasurableSingletonClass X]

theorem Moves.weakAt {ν : ℝ → SignedMeasure X} (h : Moves R ν) : WeakAt R ν := by
  obtain ⟨ι, w, p, hw, hp, h⟩ := h
  rintro F hF ⟨A, hA⟩
  have h1 : Dominated R fun r i => w r i * F (p r i) := hw.mul_bounded (fun i => ContinuousAt.comp (g := F) hF.continuousAt (hp i)) (C := A) (Eventually.of_forall fun r i => hA _)
  refine h1.continuousAt.congr ?_
  filter_upwards [h, Dominated.eventually_summable hw] with r h hs
  rw [h, integral_atoms hs _ hF.measurable hA]

omit [MeasurableSingletonClass X] in
theorem WeakAt.sub {ν ρ : ℝ → SignedMeasure X} (h : WeakAt R ν) (h' : WeakAt R ρ) : WeakAt R fun r => ν r - ρ r := fun F hF hb => by
  obtain ⟨A, hA⟩ := hb
  simp only [integral_sub_bdd _ _ hF.measurable hA]
  exact (h F hF ⟨A, hA⟩).sub (h' F hF ⟨A, hA⟩)

omit [MeasurableSingletonClass X] in
theorem WeakAt.add {ν ρ : ℝ → SignedMeasure X} (h : WeakAt R ν) (h' : WeakAt R ρ) : WeakAt R fun r => ν r + ρ r := fun F hF hb => by
  obtain ⟨A, hA⟩ := hb
  simp only [integral_add_bdd _ _ hF.measurable hA]
  exact (h F hF ⟨A, hA⟩).add (h' F hF ⟨A, hA⟩)

omit [MeasurableSingletonClass X] [OpensMeasurableSpace X] in
theorem WeakAt.smul {ν : ℝ → SignedMeasure X} (h : WeakAt R ν) {φ : ℝ → ℝ} (hφ : ContinuousAt φ R) : WeakAt R fun r => φ r • ν r := fun F hF hb => by
  simp only [integral_smul_signed]
  exact hφ.mul (h F hF hb)

omit [MeasurableSingletonClass X] in
theorem WeakAt.sum {κ : Type*} (s : Finset κ) {ν : κ → ℝ → SignedMeasure X} (h : ∀ k ∈ s, WeakAt R (ν k)) : WeakAt R fun r => ∑ k ∈ s, ν k r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro F _ _
    simp only [sum_empty]
    exact continuousAt_const
  | insert k s hk ih =>
    simp only [sum_insert hk]
    exact (h k (mem_insert_self k s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

end Phi44Eps.Proofs.Compare
