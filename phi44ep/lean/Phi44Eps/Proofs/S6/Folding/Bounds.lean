module

public import Phi44Eps.Proofs.S6.Folding.Mass
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The probability that a site is connected to a tie (paper, Step 3 of Lemma 6.7, lines 1515–1519)

`sum_erase_le` replaces the mean number of edges: the mass of the sets `ω ∋ p` for which `ω ∖ {p}` has a property `Q` is at most the sum over the `ω` with the property `Q`
of the mass of the part `y_p` of the exponent. For a tie it gives the derivative of the paper, for a bond the expectation `E[σ(u)σ(v̄)]`.
-/

@[expose] public noncomputable section

open Finset

namespace Phi44Eps.Proofs.Fold

open Signs

variable {V : Type*} [Fintype V] [DecidableEq V] {J : Matrix V V ℝ} {τ : V → V} {P : Finset V}

private theorem sum_insert_split {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι) (f : Finset ι → ℝ) :
    ∑ ω, f ω = ∑ ω ∈ (univ.erase p).powerset, (f ω + f (insert p ω)) := by
  rw [sum_add_distrib, ← sum_powerset_insert (notMem_erase p univ), insert_erase (mem_univ p), powerset_univ]

theorem mass_add (ω : Finset (V × V)) (f g : (V → ℤˣ) → ℝ) : mass J τ P ω (f + g) = mass J τ P ω f + mass J τ P ω g := by
  simp only [mass, Pi.add_apply, mul_add, sum_add_distrib]

theorem mass_const_mul (ω : Finset (V × V)) (c : ℝ) (f : (V → ℤˣ) → ℝ) : mass J τ P ω (fun s => c * f s) = c * mass J τ P ω f := by
  simp only [mass, mul_sum]
  exact sum_congr rfl fun s _ => by ring

/-- **Removal of one edge** (line 1517). -/
theorem sum_erase_le (hJ : IsFerromagnetic J) (h : IsFolding J τ P) (p : V × V) (Q : Finset (V × V) → Prop)
    [DecidablePred Q] (hQ : ∀ ω, Q ω → Q (insert p ω)) :
    ∑ ω, (if p ∈ ω ∧ Q (ω.erase p) then mass J τ P ω 1 else 0) ≤ ∑ ω, if Q ω then mass J τ P ω (edgeEnergy J τ P p) else 0 := by
  have hnn (ω) : 0 ≤ mass J τ P ω (edgeEnergy J τ P p) := mass_nonneg hJ h ω (edgeEnergy_mem hJ h p)
  rw [sum_insert_split p, sum_insert_split p]
  refine sum_le_sum fun ω hω => ?_
  have hp : p ∉ ω := fun hc => notMem_erase p univ (mem_powerset.1 hω hc)
  simp only [hp, false_and, ite_false, zero_add, mem_insert_self, true_and, erase_insert hp]
  by_cases hq : Q ω
  · simp only [hq, hQ ω hq, ite_true]
    have key : 0 ≤ mass J τ P ω (fun s => edgeEnergy J τ P p s * Real.exp (edgeEnergy J τ P p s) - (Real.exp (edgeEnergy J τ P p s) - 1)) :=
      mass_nonneg hJ h ω (mul_exp_sub_mem (edgeEnergy_mem hJ h p))
    have heq : mass J τ P ω (fun s => edgeEnergy J τ P p s * Real.exp (edgeEnergy J τ P p s) - (Real.exp (edgeEnergy J τ P p s) - 1)) =
        mass J τ P ω (edgeEnergy J τ P p) + mass J τ P (insert p ω) (edgeEnergy J τ P p) - mass J τ P (insert p ω) 1 := by
      simp only [mass, edgeWeight, prod_insert hp, ← sum_add_distrib, ← sum_sub_distrib, Pi.one_apply]
      exact sum_congr rfl fun s _ => by ring
    linarith
  · simp only [hq, ite_false, zero_add]
    split_ifs
    · exact hnn _
    · exact le_rfl

/-- The partition function. -/
def partition (J : Matrix V V ℝ) : ℝ := ∑ s, signWeight 1 J 0 s

theorem partition_pos : 0 < partition J := sum_signWeight_pos 1 J 0

theorem partition_mul (F : (V → ℝ) → ℝ) : partition J * ferroExpect ⊤ 1 J 0 F = ∑ s, signWeight 1 J 0 s * F (signField 1 s) := by
  rw [partition, ← ferroPartition_top_toReal, partition_mul_ferroExpect_top]

theorem sum_mass_two (hJ : J.IsSymm) (h : IsFolding J τ P) (u v : V) :
    ∑ ω, mass J τ P ω (fun s => sg u s * sg v s) = partition J * signTwoPoint J u v := by
  rw [sum_mass hJ h]
  refine Eq.trans ?_ (partition_mul fun σ => σ u * σ v).symm
  simp only [signField_one_apply, sg]

theorem mass_two_mirror (h : IsFolding J τ P) (ω : Finset (V × V)) (u v : V) :
    mass J τ P ω (fun s => sg (τ u) s * sg (τ v) s) = mass J τ P ω (fun s => sg u s * sg v s) :=
  mass_comp h ω fun s => sg u s * sg v s

/-- The bound for one ordered bond (line 1517). -/
theorem bond_bound (hJ : IsFerromagnetic J) (h : IsFolding J τ P) {u v : V} (hu : u ∈ P) (hv : v ∈ P) (huv : u ≠ v) :
    ∑ ω, (if v ∉ freeSet P τ ω then mass J τ P ω (edgeEnergy J τ P (u, v)) else 0) ≤ J u v * (partition J * signTwoPoint J u (τ v)) := by
  have hc := h.nonneg u hu v hv huv
  have hnn (ω) (a b : V) : 0 ≤ mass J τ P ω (fun s => sg a s * sg b s) := mass_nonneg hJ h ω (mul_mem (sg_mem a) (sg_mem b))
  have hm (ω) : mass J τ P ω (fun s => sg (τ u) s * sg v s) = mass J τ P ω (fun s => sg u s * sg (τ v) s) := by
    rw [← mass_two_mirror h ω (τ u) v, h.involutive u]
  have hle (ω) : (if v ∉ freeSet P τ ω then mass J τ P ω (edgeEnergy J τ P (u, v)) else 0) ≤
      foldedMatrix J τ u v * mass J τ P ω (fun s => sg u s * sg (τ v) s) := by
    split_ifs with hω
    · exact mul_nonneg hc (hnn ω _ _)
    · have he : edgeEnergy J τ P (u, v) = fun s => foldedMatrix J τ u v / 2 * ((fun s => sg u s * sg v s) + fun s => sg (τ u) s * sg (τ v) s) s := by
        funext s
        simp [edgeEnergy, hu, hv, huv]
      rw [he, mass_const_mul, mass_add, mass_mirror h hv hω, ← mass_mirror h hv hω fun s => sg (τ u) s, hm]
      linarith
  refine (sum_le_sum fun ω _ => hle ω).trans ?_
  rw [← mul_sum, sum_mass_two hJ.1 h]
  refine mul_le_mul_of_nonneg_right ?_ ?_
  · have := hJ.2 u (τ v) fun hc => h.not_mem_of_mem v hv (hc ▸ hu)
    rw [foldedMatrix]
    linarith
  · rw [← sum_mass_two hJ.1 h]
    exact sum_nonneg fun ω _ => hnn ω _ _

/-- The unnormalised expectation of `(σ(u) + σ(ū))σ(v)`. -/
theorem sum_mass_layer (hJ : J.IsSymm) (h : IsFolding J τ P) (u v : V) :
    ∑ ω, mass J τ P ω (fun s => layerSum τ u s * sg v s) = partition J * ferroExpect ⊤ 1 J 0 (fun σ => (σ u + σ (τ u)) * σ v) := by
  rw [sum_mass hJ h, partition_mul]
  simp only [signField_one_apply, layerSum, sg]

/-- The mean of the product `½ J(u,v)ψ(u)ψ(v)` (line 1515). -/
theorem tie_bound (hJ : IsFerromagnetic J) (h : IsFolding J τ P) {u v : V} (hu : u ∈ P) (hv : v ∉ P) :
    ∑ ω, mass J τ P ω (edgeEnergy J τ P (u, v)) = J u v * (partition J * ferroExpect ⊤ 1 J 0 (fun σ => (σ u + σ (τ u)) * σ v)) := by
  rw [← sum_mass_layer hJ.1 h, mul_sum]
  refine sum_congr rfl fun ω _ => ?_
  have he : edgeEnergy J τ P (u, v) = fun s => J u v / 2 * ((fun s => layerSum τ u s * sg v s) + fun s => layerSum τ u s * sg (τ v) s) s := by
    funext s
    simp only [edgeEnergy, hu, hv, and_false, ite_true, ite_false, Pi.add_apply]
    rw [← mul_add]
    rfl
  have hm : mass J τ P ω (fun s => layerSum τ u s * sg (τ v) s) = mass J τ P ω (fun s => layerSum τ u s * sg v s) := by
    rw [← mass_comp h ω fun s => layerSum τ u s * sg v s]
    refine congrArg _ (funext fun s => ?_)
    simp only [layerSum, sg, Function.comp_apply, h.involutive u]
    ring
  rw [he, mass_const_mul, mass_add, hm]
  ring

end Phi44Eps.Proofs.Fold
