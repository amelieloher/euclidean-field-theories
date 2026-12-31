module

public import SigmaModel.Statements.Stable.Cone
public import SigmaModel.Proofs.Stable.Cone.Quadratic
import Mathlib.Tactic.Linarith

/-!
# RotorCollisionLowerBound

The longitudinal contribution and the weighted singleton and edge wave expansion
in L6486–L6491.
-/

public section

open MvPolynomial

namespace SigmaModel

private theorem eval_axisDeriv_sq {V : Type*} [Fintype V] {d : ℕ}
    {G : RotorPoly V d} (hG : G.IsHomogeneous 2) :
    eval 0 ((rotorAxisDeriv d ^ 2) G) = 2 * eval (rotorAxis V d) G := by
  classical
  have hdir : (∑ i : V, Pi.single (i, (0 : Fin (d + 1))) (1 : ℝ)) = rotorAxis V d := by
    funext j
    obtain ⟨i, a⟩ := j
    by_cases ha : a = 0 <;>
      simp [Finset.sum_apply, Pi.single_apply, Prod.ext_iff, rotorAxis, ha]
  simp only [pow_two, Module.End.mul_apply, rotorAxisDeriv, LinearMap.sum_apply, map_sum,
    rotorPartial, Derivation.coeFn_coe]
  rw [Finset.sum_comm, RotorCone.sum_secondPartial hG Finset.univ (fun i => (i, 0)), hdir]

private theorem eval_bond_symm {V : Type*} {d : ℕ}
    {G : RotorPoly V d} (hG : G.IsHomogeneous 2) (i j : V) :
    eval 0 (rotorBondDeriv d i j G) = eval 0 (rotorBondDeriv d j i G) := by
  classical
  simp only [rotorBondDeriv, LinearMap.sub_apply, LinearMap.sum_apply, map_sub, map_sum,
    Module.End.mul_apply, rotorPartial, Derivation.coeFn_coe]
  rw [RotorCone.secondPartial_swap hG (i, 0) (j, 0)]
  congr 1
  exact Finset.sum_congr rfl fun a _ => RotorCone.secondPartial_swap hG (i, a.succ) (j, a.succ)

private theorem eval_wave_single {V : Type*} {d : ℕ} (G : RotorPoly V d) (i : V) :
    eval 0 (rotorWave d {i} G) = eval 0 (rotorBondDeriv d i i G) := by
  simp only [rotorWave, Finset.sum_singleton]

private theorem eval_wave_pair {V : Type*} [DecidableEq V] {d : ℕ} {G : RotorPoly V d}
    (hG : G.IsHomogeneous 2) {i j : V} (hij : i ≠ j) :
    eval 0 (rotorWave d {i, j} G) =
      eval 0 (rotorWave d {i} G) + eval 0 (rotorWave d {j} G) +
        2 * eval 0 (rotorBondDeriv d i j G) := by
  have hi : i ∉ ({j} : Finset V) := by simpa using hij
  simp only [rotorWave, Finset.sum_insert hi, Finset.sum_singleton, LinearMap.add_apply, map_add]
  rw [eval_bond_symm hG j i]
  ring

private theorem sum_incident {V : Type*} [Fintype V] [DecidableEq V] (g : SpinGraph V)
    (hg : g.Ferromagnetic) (w : V → ℝ) :
    (∑ e ∈ g.edges, g.weight e * (w e.1 + w e.2)) = ∑ i, g.incidentWeight i * w i := by
  simp only [SpinGraph.incidentWeight, Finset.sum_mul, Finset.sum_filter, ite_mul, zero_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := g.edges)]
  apply Finset.sum_congr rfl
  intro e he
  have hne := (hg e he).1
  have hsplit (i : V) :
      (if e.1 = i ∨ e.2 = i then g.weight e * w i else 0) =
        (if e.1 = i then g.weight e * w i else 0) + (if e.2 = i then g.weight e * w i else 0) := by
    by_cases h₁ : e.1 = i
    · have h₂ : e.2 ≠ i := fun h => hne (h₁.trans h.symm)
      simp [h₁, h₂]
    · simp [h₁]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

private theorem collision_expansion {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (g : SpinGraph V) (hg : g.Ferromagnetic) (N : V → ℕ) (δ t : ℝ)
    {G : RotorPoly V d} (hG : G.IsHomogeneous 2) (haxis : eval (rotorAxis V d) G = 1) :
    eval 0 (g.collisionOp d N δ t G) =
      2 * δ + (∑ i, ((N i : ℝ) - t / 2 * g.incidentWeight i) * eval 0 (rotorWave d {i} G)) +
        t / 2 * ∑ e ∈ g.edges, g.weight e * eval 0 (rotorWave d {e.1, e.2} G) := by
  let w (i : V) := eval 0 (rotorWave d {i} G)
  let wPair (e : V × V) := eval 0 (rotorWave d {e.1, e.2} G)
  have hbond :
      (∑ e ∈ g.edges, g.weight e * eval 0 (rotorBondDeriv d e.1 e.2 G)) =
        ((∑ e ∈ g.edges, g.weight e * wPair e) - ∑ i, g.incidentWeight i * w i) / 2 := by
    rw [← sum_incident g hg w, ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e he
    dsimp only [wPair, w]
    rw [eval_wave_pair hG (hg e he).1]
    ring
  simp only [SpinGraph.collisionOp, SpinGraph.deformationOp, SpinGraph.bondOp, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, map_add, map_sum, smul_eval, eval_axisDeriv_sq hG,
    haxis, mul_one]
  rw [hbond]
  simp only [← eval_wave_single G]
  change δ * 2 + t * (((∑ e ∈ g.edges, g.weight e * wPair e) -
    ∑ i, g.incidentWeight i * w i) / 2) + (∑ i, (N i : ℝ) * w i) = _
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem RotorCollisionLowerBound.proof : RotorCollisionLowerBound.Stmt := by
  intro d V _ _ g hg N δ t ht hN G hG haxis hsingle hpair
  rw [collision_expansion g hg N δ t hG haxis]
  have hvertex : ∀ i, 0 ≤ (N i : ℝ) - t / 2 * g.incidentWeight i := by
    intro i
    have hi : 0 ≤ g.incidentWeight i :=
      Finset.sum_nonneg fun e he => (hg e (Finset.mem_filter.mp he).1).2
    have hscale := mul_le_mul_of_nonneg_right ht.2 (div_nonneg hi (by norm_num : (0 : ℝ) ≤ 2))
    apply sub_nonneg.mpr
    calc
      t / 2 * g.incidentWeight i = t * (g.incidentWeight i / 2) := by ring
      _ ≤ g.incidentWeight i / 2 := by simpa only [one_mul] using hscale
      _ ≤ (N i : ℝ) := hN i
  have hs : 0 ≤ ∑ i, ((N i : ℝ) - t / 2 * g.incidentWeight i) * eval 0 (rotorWave d {i} G) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hvertex i) (hsingle i)
  have he : 0 ≤ t / 2 * ∑ e ∈ g.edges, g.weight e * eval 0 (rotorWave d {e.1, e.2} G) :=
    mul_nonneg (div_nonneg ht.1 (by norm_num))
      (Finset.sum_nonneg fun e he => mul_nonneg (hg e he).2 (hpair e he))
  linarith only [hs, he]

end SigmaModel
