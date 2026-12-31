module

public import SigmaModel.Proofs.Loc.Far.ShiftedJet
public import SigmaModel.Proofs.Loc.Far.VertexBound
public import SigmaModel.Proofs.Loc.PrefixExtension.BareDensity
public import SigmaModel.Proofs.Bg.Lp.Moments.DividedDifference
import SigmaModel.Proofs.Obs.Loads.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The level-zero action has range one (LocDerivativeFar, L2876). -/

public section

namespace SigmaModel.LocFar

open Classical

private theorem bareRectangle {n : ℕ} (hn : 3 ≤ n) (X : TorusChain) (g : ℕ → StepGrid)
    (b : ℕ → ℝ) (β : ℝ) (q : Config (X.Grp 0) n) (v z : Sph n) {x y : X.Grp 0}
    (hxy : 1 < (X.per 0).graphDist x y) :
    rectangle (X.locAction g b β 0) q x y v z = 0 := by
  let T := X.per 0
  have he (q : Config (X.Grp 0) n) :
      X.locAction g b β 0 q = periodEnergy T.proj β q +
        Real.log (periodPartition T.proj n β) := by
    obtain ⟨hZ, h⟩ := LocBareDensity.proof n hn X g b β q
    have hh := congrArg Real.log h
    change Real.log (Real.exp (-periodEnergy T.proj β q)) =
      Real.log (periodPartition T.proj n β * Real.exp (-X.locAction g b β 0 q)) at hh
    rw [Real.log_exp, Real.log_mul hZ.ne' (Real.exp_pos _).ne', Real.log_exp] at hh
    linarith
  have hne : x ≠ y := by
    rintro rfl
    rw [ObsLoads.graphDist_self] at hxy
    omega
  have hb (a : X.Grp 0) (j : Fin 2) :
      rectangle (fun q : Config (X.Grp 0) n => β / 2 *
          ‖(q a : Amb n) - q (a + T.proj (Bg.latticeStep j))‖ ^ 2) q x y v z = 0 := by
    let c := a + T.proj (Bg.latticeStep j)
    have hd : T.graphDist a c ≤ 1 := by
      apply (ObsLoads.graphDist_le T (z := Bg.latticeStep j) (by simp [c])).trans
      fin_cases j <;> decide
    have hloc : DependsOn (fun q : Config (X.Grp 0) n => β / 2 *
        ‖(q a : Amb n) - q c‖ ^ 2) ({a, c} : Set (X.Grp 0)) := by
      intro p p' h
      change β / 2 * ‖(p a : Amb n) - p c‖ ^ 2 = β / 2 * ‖(p' a : Amb n) - p' c‖ ^ 2
      rw [h a (Set.mem_insert _ _), h c (Set.mem_insert_of_mem _ (Set.mem_singleton _))]
    refine rectangle_eq_zero_of_dependsOn hloc hne (not_and_or.mp fun ⟨hx, hy⟩ => ?_) q v z
    rcases Set.mem_insert_iff.mp hx with hx | hx <;>
      rcases Set.mem_insert_iff.mp hy with hy | hy
    · exact hne (hx.trans hy.symm)
    · rw [hx, Set.mem_singleton_iff.mp hy] at hxy
      exact (not_le_of_gt hxy) hd
    · rw [Set.mem_singleton_iff.mp hx, hy, ObsLoads.graphDist_symm] at hxy
      exact (not_le_of_gt hxy) hd
    · exact hne ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm)
  let E (p : Config (X.Grp 0) n) (j : Fin 2) (a : X.Grp 0) :=
    β / 2 * ‖(p a : Amb n) - p (a + T.proj (Bg.latticeStep j))‖ ^ 2
  let e (p : Config (X.Grp 0) n) := ∑ j, ∑ a, E p j a
  let d := Real.log (periodPartition T.proj n β)
  have hEq : X.locAction (n := n) g b β 0 = fun p => e p + d := funext he
  rw [hEq, rectangle_apply]
  let qx := Function.update q x v
  let qy := Function.update q y z
  let qxy := Function.update qx y z
  change e qxy + d - (e qx + d) - (e qy + d) + (e q + d) = 0
  rw [show e qxy + d - (e qx + d) - (e qy + d) + (e q + d) =
    e qxy - e qx - e qy + e q by ring]
  unfold e
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a _ => by
    have h := hb a j
    rw [rectangle_apply] at h
    exact h

/-- A word meeting two nonadjacent sites has zero mixed derivative of the bare action. -/
theorem bareWordDerivative {n : ℕ} (hn : 3 ≤ n) (X : TorusChain) (g : ℕ → StepGrid)
    (b : ℕ → ℝ) (β : ℝ) (w : LocWord (X.Grp 0) n) (hw : w.IsUnit)
    (i j : Fin w.length)
    (hd : 1 < (X.per 0).graphDist (w.get i).1 (w.get j).1)
    {B : ℝ} (hB : 0 ≤ B)
    (hjet : ∀ w' : LocWord (X.Grp 0) n, w'.length = w.length + 1 → w'.IsUnit →
      ∀ q, |locWordDeriv w' (X.locAction g b β 0) q| ≤ B)
    (q : Config (X.Grp 0) n) :
    locWordDeriv w (X.locAction g b β 0) q = 0 := by
  let U := X.locAction (n := n) g b β 0
  obtain ⟨F, hF, hU⟩ := actionExtension hn X g b β (fun _ => 0) 0 (by simp)
  obtain ⟨hf, hcube⟩ := timeDerivativeBound w hw q U F hF hU B hjet
  have hne : (w.get i).1 ≠ (w.get j).1 := by
    intro h
    rw [h, ObsLoads.graphDist_self] at hd
    omega
  have h (t : ℝ) (ht : 0 < t) : |locWordDeriv w U q| ≤ w.length * B * t := by
    have hsum := flowCubeBound w hw q i j hne ht.le
      (ε := 8 * (w.length * t)) (u := 1) (by ring_nf; exact le_rfl)
      (A := 0) le_rfl U (fun p v z _ _ _ _ => by rw [bareRectangle hn X g b β p v z hd, abs_zero])
    rw [mul_zero] at hsum
    simpa only [locWordDeriv, zero_div, add_zero] using
      derivativeBound Bg.DividedDifference.proof w.length ht hB (fun a => U (locSpinFlow w a q)) hf
        (fun a _ j => hcube a j) hsum
  by_contra hne
  have hpos : 0 < |locWordDeriv w U q| := abs_pos.mpr hne
  let t := |locWordDeriv w U q| / (1 + (w.length : ℝ) * B)
  have ht : 0 < t := div_pos hpos (by positivity)
  have h' := h t ht
  have hh : w.length * B * t < |locWordDeriv w U q| := by
    unfold t
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  exact (not_lt_of_ge h') hh

end SigmaModel.LocFar

