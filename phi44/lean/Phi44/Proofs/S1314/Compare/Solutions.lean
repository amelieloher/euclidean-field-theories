module

public import Phi44.Proofs.S1314.Compare.Volterra
public import Phi44.Proofs.P1.Walk.Adjacency
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The jump-sum representation of the lattice and periodic first variations. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped ENNReal Matrix

namespace Phi44.Proofs.WalkComparison

open Walk (Direction step torusStep dist_add_step)

def kill {X : Type*} (a : ℝ) (V : ℝ → X → ℝ) (s : ℝ) (x : X) : ℝ :=
  a + V (max s 0) x

def rescale {X : Type*} (a : ℝ) (u : ℝ → X → ℝ) (s : ℝ) (x : X) : ℝ :=
  Real.exp ((8 - a) * s) * u s x

def delta {X : Type*} [Zero X] [DecidableEq X] (x : X) : ℝ := if x = 0 then 1 else 0

def latticeNext (x : Site) (d : Direction) : Site := x + step d

def torusNext (L : ℕ) (x : TorusSite L) (d : Direction) : TorusSite L :=
  x + torusStep L d

theorem delta_mem {X : Type*} [Zero X] [DecidableEq X] (x : X) : delta x ∈ Icc (0 : ℝ) 1 := by
  unfold delta
  split <;> simp

theorem kill_continuous {X : Type*} {a : ℝ} {V : ℝ → X → ℝ}
    (hV : ∀ x, ContinuousOn (fun s => V s x) (Ici 0)) (x : X) :
    Continuous (fun s => kill a V s x) :=
  continuous_const.add ((hV x).comp_continuous (continuous_id.max continuous_const)
    (fun s => le_max_right s 0))

theorem kill_eq {X : Type*} {a : ℝ} {V : ℝ → X → ℝ} {s : ℝ} (hs : 0 ≤ s) (x : X) :
    kill a V s x = a + V s x := by rw [kill, max_eq_left hs]

theorem kill_nonneg {X : Type*} {a lam : ℝ} {V : ℝ → X → ℝ}
    (ha : -lam ≤ a) (hV : ∀ s, 0 ≤ s → ∀ x, lam ≤ V s x)
    (s : ℝ) (hs : 0 ≤ s) (x : X) : 0 ≤ kill a V s x := by
  rw [kill_eq hs]
  linarith only [ha, hV s hs x]

private theorem rescale_deriv {X : Type*} (next : X → Direction → X)
    {V u : ℝ → X → ℝ} {a : ℝ} {s : ℝ} (hs : 0 ≤ s) (x : X)
    (hu : HasDerivWithinAt (fun r => u r x)
      (adjacent next u s x - 8 * u s x - V s x * u s x) (Ici 0) s) :
    HasDerivWithinAt (fun r => rescale a u r x)
      (adjacent next (rescale a u) s x - kill a V s x * rescale a u s x) (Ici 0) s := by
  refine ((((hasDerivAt_id s).const_mul (8 - a)).exp).hasDerivWithinAt.mul hu).congr_deriv ?_
  simp only [kill_eq hs, rescale, adjacent, id_eq, ← Finset.mul_sum]
  ring

private theorem abs_rescale_le {X : Type*} (u : ℝ → X → ℝ) (a : ℝ) {s T : ℝ}
    (hs : s ∈ Icc 0 T) (x : X) :
    |rescale a u s x| ≤ Real.exp (|8 - a| * T) * |u s x| := by
  rw [rescale, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) hs.1).trans
    (mul_le_mul_of_nonneg_left hs.2 (abs_nonneg _))

private theorem siteNorm_le_dist (x : Site) : siteNorm x ≤ (siteDistOne x 0 : ℝ) := by
  have he : (siteDistOne x 0 : ℝ) = ∑ i, |(x i : ℝ)| := by
    simp [siteDistOne, Nat.cast_sum, ← Int.cast_abs]
  rw [he, siteNorm, Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  simpa only [sq_abs] using
    Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i : Fin 4 => |(x i : ℝ)|)
      (fun i _ => abs_nonneg _)

private theorem abs_le_pathSize {u : ℝ → Field} {s T : ℝ} (hs : s ∈ Icc 0 T)
    (hsize : weightedPathSize u T < ⊤) (x : Site) :
    |u s x| ≤ ((weightedPathSize u T).toReal + 1) * Real.exp (siteDistOne x 0) := by
  have hterm : ENNReal.ofReal (Real.exp (-siteNorm x) * u s x ^ 2) ≤ weightedPathSize u T := by
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    let v (y : Site) := ENNReal.ofReal (Real.exp (-siteNorm y)) *
      ⨆ r ∈ Icc 0 T, ENNReal.ofReal (u r y ^ 2)
    have h : ENNReal.ofReal (u s x ^ 2) ≤ ⨆ r ∈ Icc 0 T, ENNReal.ofReal (u r x ^ 2) :=
      le_iSup₂_of_le s hs le_rfl
    exact (mul_le_mul_right h _).trans (show v x ≤ ∑' y, v y from ENNReal.le_tsum x)
  have he := ENNReal.toReal_mono hsize.ne hterm
  rw [ENNReal.toReal_ofReal (by positivity)] at he
  have hsq : u s x ^ 2 ≤ Real.exp (siteNorm x) * (weightedPathSize u T).toReal := by
    have hh := mul_le_mul_of_nonneg_left he (Real.exp_pos (siteNorm x)).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hh
    exact hh
  have hd : 0 ≤ (siteDistOne x 0 : ℝ) := Nat.cast_nonneg _
  have hE : 1 ≤ Real.exp (siteDistOne x 0) := Real.one_le_exp hd
  calc
    _ ≤ u s x ^ 2 + 1 := by nlinarith only [sq_nonneg (|u s x| - 1), sq_abs (u s x)]
    _ ≤ Real.exp (siteDistOne x 0) * (weightedPathSize u T).toReal + Real.exp (siteDistOne x 0) :=
      add_le_add (hsq.trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (siteNorm_le_dist x)) ENNReal.toReal_nonneg)) hE
    _ = _ := by ring

/-- Duhamel's expansion for a lattice solution with finite weighted size on bounded intervals. -/
theorem lattice_hasSum {a lam : ℝ} {V u : ℝ → Field}
    (hV : ∀ x, ContinuousOn (fun s => V s x) (Ici 0))
    (hlo : ∀ s, 0 ≤ s → ∀ x, lam ≤ V s x) (ha : -lam ≤ a)
    (hu : IsLatticeWalkSolution V u) {t : ℝ} (ht : 0 ≤ t)
    (hg : weightedPathSize u t < ⊤) (x : Site) :
    HasSum (fun n => jumpTerm latticeNext (kill a V) delta n t x) (rescale a u t x) := by
  have hi : rescale a u 0 = delta := by
    funext y
    simp [rescale, hu.1, delta, Pi.single_apply]
  have hd s (hs : 0 ≤ s) y := rescale_deriv (a := a) (V := V) latticeNext hs y
    ((hu.2 y s hs).congr_deriv (by rw [Walk.lattice_lap_step]; rfl))
  let M := Real.exp (|8 - a| * t) * ((weightedPathSize u t).toReal + 1)
  have h := jumpTerm_hasSum latticeNext (kill_continuous hV) (kill_nonneg ha hlo)
    hd (fun y => by rw [hi]; exact delta_mem y) ht (M := M) (by dsimp [M]; positivity)
    (Real.exp_pos (1 : ℝ)).le (fun y => Real.exp (siteDistOne y 0))
    (fun y d => by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      exact_mod_cast (show siteDistOne (latticeNext y d) 0 ≤ 1 + siteDistOne y 0 by
        simpa [latticeNext, add_comm] using dist_add_step y d))
    (fun s hs y => by
      refine (abs_rescale_le u a hs y).trans ?_
      calc
        _ ≤ Real.exp (|8 - a| * t) *
            (((weightedPathSize u t).toReal + 1) * Real.exp (siteDistOne y 0)) :=
          mul_le_mul_of_nonneg_left (abs_le_pathSize hs hg y) (Real.exp_pos _).le
        _ = _ := (mul_assoc _ _ _).symm) x
  rwa [hi] at h

theorem torus_hasSum {L : ℕ} [NeZero L] {a lam : ℝ} {V u : ℝ → TorusField L}
    (hV : ∀ x, ContinuousOn (fun s => V s x) (Ici 0))
    (hlo : ∀ s, 0 ≤ s → ∀ x, lam ≤ V s x) (ha : -lam ≤ a)
    (hu : IsTorusWalkSolution L V u) {t : ℝ} (ht : 0 ≤ t) (x : TorusSite L) :
    HasSum (fun n => jumpTerm (torusNext L) (kill a V) delta n t x) (rescale a u t x) := by
  classical
  have hi : rescale a u 0 = delta := by
    funext y
    simp [rescale, hu.1, delta, Pi.single_apply]
  have hd s (hs : 0 ≤ s) y := rescale_deriv (a := a) (V := V) (torusNext L) hs y
    ((hu.2 y s hs).congr_deriv (by rw [Walk.torus_lap_step]; rfl))
  have hbound y : ∃ m : ℝ, 0 ≤ m ∧ ∀ s ∈ Icc 0 t, |rescale a u s y| ≤ m := by
    obtain ⟨s, hs, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, ht⟩ (f := fun r => |rescale a u r y|)
      (fun s hs => (hd s hs.1 y).continuousWithinAt.abs.mono Icc_subset_Ici_self)
    exact ⟨_, abs_nonneg _, fun r hr => hm hr⟩
  choose m hm hml using hbound
  let M := ∑ y, m y
  have h := jumpTerm_hasSum (torusNext L) (kill_continuous hV) (kill_nonneg ha hlo)
    hd (fun y => by rw [hi]; exact delta_mem y) ht (M := M)
    (Finset.sum_nonneg fun y _ => hm y) (B := 1) zero_le_one (fun _ => 1)
    (fun _ _ => by simp)
    (fun s hs y => by
      rw [mul_one]
      exact (hml y s hs).trans (Finset.single_le_sum (fun z _ => hm z) (Finset.mem_univ y))) x
  rwa [hi] at h

end Phi44.Proofs.WalkComparison
