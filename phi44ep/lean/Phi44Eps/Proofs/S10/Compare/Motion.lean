module

public import Phi44Eps.Proofs.S10.Compare.Moves
public import Phi44Eps.Defs.S10.SignedConfigurations
import Phi44Eps.Proofs.S10.Calculus.TreeMass
import Phi44Eps.Proofs.S10.LateLaw.Continuity
import Phi44Eps.Proofs.S10.LatticeOperations.Atoms
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals

/-!
# Sums, trees and joins of moving atoms

Paper `paper/phi44eps.tex`, lines 3556–3572. The families of measures of the class `Moves` (atoms with dominated weights, at points that are continuous in the length) are closed under sums, under the law of points on a tree, and under the join with the lattice heat law.
-/

public section

open Filter MeasureTheory Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Compare

open LatticeOps LateFixed

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [MeasurableSingletonClass X] {R : ℝ}

theorem Moves.add {ν ρ : ℝ → SignedMeasure X} (h : Moves R ν) (h' : Moves R ρ) : Moves R fun r => ν r + ρ r := by
  obtain ⟨ι, w, p, hw, hp, h⟩ := h
  obtain ⟨κ, w', p', hw', hp', h'⟩ := h'
  have hs {f : ι → ℝ} {f' : κ → ℝ} (a : Summable f) (b : Summable f') : Summable (Sum.elim f f') := Summable.sum _ a b
  refine ⟨ι ⊕ κ, fun r => Sum.elim (w r) (w' r), fun r => Sum.elim (p r) (p' r), ?_, ?_, ?_⟩
  · obtain ⟨c, M, hM, b⟩ := hw
    obtain ⟨c', M', hM', b'⟩ := hw'
    refine ⟨fun x => ?_, Sum.elim M M', hs hM hM', ?_⟩
    · rcases x with x | x
      exacts [c x, c' x]
    · filter_upwards [b, b'] with r b b' x
      rcases x with x | x
      exacts [b x, b' x]
  · rintro (x | x)
    exacts [hp x, hp' x]
  · filter_upwards [h, h', Dominated.eventually_summable hw, Dominated.eventually_summable hw'] with r h h' s s'
    have s2 : Summable fun k : ι ⊕ κ => |Sum.elim (w r) (w' r) k| := (hs s s').congr fun k => by rcases k with k | k <;> rfl
    refine ext_integral fun f hf hB => ?_
    rw [integral_add_bdd _ _ hf hB, h, h', integral_atoms s _ hf hB, integral_atoms s' _ hf hB, integral_atoms s2 _ hf hB]
    have h1 := (summable_mul_bdd s (g := fun i => f (p r i)) fun _ => hB _).of_abs
    have h2 := (summable_mul_bdd s' (g := fun i => f (p' r i)) fun _ => hB _).of_abs
    exact ((h1.hasSum.sum h2.hasSum (f := fun k : ι ⊕ κ => Sum.elim (w r) (w' r) k * f (Sum.elim (p r) (p' r) k)))).tsum_eq.symm

theorem Moves.sub {ν ρ : ℝ → SignedMeasure X} (h : Moves R ν) (h' : Moves R ρ) : Moves R fun r => ν r - ρ r :=
  (h.add (h'.smul (φ := fun _ => -1) continuousAt_const)).congr (Eventually.of_forall fun r => VectorMeasure.ext fun s _ => by
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring)

theorem Moves.const_atom (a : X) : Moves R fun _ => (VectorMeasure.dirac a 1 : SignedMeasure X) := by
  refine ⟨Unit, fun _ _ => 1, fun _ _ => a, ⟨fun _ => continuousAt_const, fun _ => 1, Summable.of_finite, Eventually.of_forall fun _ _ => by rw [abs_one]⟩, fun _ => continuousAt_const,
    Eventually.of_forall fun _ => ?_⟩
  refine ext_integral fun f hf hB => ?_
  rw [integral_atoms Summable.of_finite _ hf hB, tsum_fintype, VectorMeasure.integral_dirac]
  simp

theorem Moves.zero : Moves R fun _ => (0 : SignedMeasure X) := by
  refine ⟨Empty, fun _ _ => 0, fun _ k => k.elim, ⟨fun k => k.elim, fun _ => 0, Summable.of_finite, Eventually.of_forall fun _ k => k.elim⟩, fun k => k.elim, Eventually.of_forall fun _ => ?_⟩
  refine ext_integral fun f hf hB => ?_
  rw [integral_atoms Summable.of_finite _ hf hB, VectorMeasure.integral_zero_vectorMeasure, tsum_empty]

theorem Moves.sum {κ : Type*} (s : Finset κ) {ν : κ → ℝ → SignedMeasure X} (h : ∀ k ∈ s, Moves R (ν k)) : Moves R fun r => ∑ k ∈ s, ν k r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using Moves.zero
  | insert k s hk ih =>
    simp only [sum_insert hk]
    exact (h k (mem_insert_self k s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

variable {m : ℕ}

theorem continuous_edgeShift (I : Finset (Fin m)) : Continuous (edgeShift I : Space → Fin m → Space) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i ∈ I
  · simp only [edgeShift, hi, ite_true]
    exact continuous_id
  · simpa only [edgeShift, hi, ite_false] using continuous_const

theorem Moves.edge {η : ℝ → SignedMeasure Space} (h : Moves R η) (I : Finset (Fin m)) : Moves R fun r => (η r).map (edgeShift I) := h.map (continuous_edgeShift I) (measurable_edgeShift I)

theorem Moves.tree {n : ℕ} (I : Fin n → Finset (Fin m)) {η : Fin n → ℝ → SignedMeasure Space} (h : ∀ e, Moves R (η e)) : Moves R fun r => treeMeasure I fun e => η e r := by
  induction n with
  | zero =>
    have h0 (r : ℝ) : treeMeasure I (fun e => η e r) = VectorMeasure.dirac 0 1 := by simp [treeMeasure]
    simp only [h0]
    exact Moves.const_atom 0
  | succ n ih =>
    simp only [KernelNorm.treeMeasure_succ]
    exact ((h 0).edge (I 0)).conv (ih (fun e => I e.succ) fun e => h e.succ)

theorem Moves.join {n l l' : ℕ} (hR : 0 < R) (B : Finset (Fin n)) {μ : ℝ → SignedMeasure (Fin l → Space)} {μ' : ℝ → SignedMeasure (Fin l' → Space)} (h : Moves R μ) (h' : Moves R μ') :
    Moves R fun r => signedJoin (latticeHeatLaw r) B (μ r) (μ' r) := by
  obtain ⟨ι, w, p, hw, hp, h⟩ := h
  obtain ⟨κ, w', p', hw', hp', h'⟩ := h'
  refine ⟨Site × (ι × κ), fun r k => smoothingKernel r k.1 * (w r k.2.1 * w' r k.2.2), fun r k => joinPoints B (p r k.2.1) (p' r k.2.2) (scaledSite r k.1), (kernel_dominated hR).prod (hw.prod hw'), fun k => ?_, ?_⟩
  · have h1 : ContinuousAt (fun r => scaledSite r k.1) R := (continuousAt_inv₀ hR.ne').smul continuousAt_const
    have h2 := continuousAt_pi.1 (hp k.2.1)
    have h3 := continuousAt_pi.1 (hp' k.2.2)
    have hq {l : ℕ} {q : ℝ → Fin l → Space} (hq : ∀ i, ContinuousAt (fun r => q r i) R) (i : ℕ) : ContinuousAt (fun r => pointAt (q r) i) R := by
      by_cases hi : i < l
      · simp only [pointAt, hi, dite_true]
        exact hq _
      · simp only [pointAt, hi, dite_false]
        exact continuousAt_const
    refine continuousAt_pi.2 fun i => ?_
    by_cases hi : i ∈ B
    · simp only [joinPoints, hi, ite_true]
      exact (hq h2 _).sub (hq h2 _)
    · simp only [joinPoints, hi, ite_false]
      exact h1.add ((hq h3 _).sub (hq h3 _))
  · filter_upwards [h, h', Dominated.eventually_summable hw, Dominated.eventually_summable hw'] with r h h' s s'
    rw [h, h', atoms_join r B s s']

end Phi44Eps.Proofs.Compare
