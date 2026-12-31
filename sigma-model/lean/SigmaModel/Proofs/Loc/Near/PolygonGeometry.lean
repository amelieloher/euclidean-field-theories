module

public import SigmaModel.Defs.Loc.Action
public import SigmaModel.Proofs.Obs.Loads.Distance
public import SigmaModel.Proofs.Loc.SiteSums.PolyMagnitude
import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry
import Mathlib.Tactic.Linarith

/-! Bounds on polygon supports for `LocDerivativeNear` (L2890 and L3008).
The coordinate-path argument is adapted from sigma-model's
`SigmaModel/Proofs/Loc/SiteSums/PolyGeometry.lean`. -/

public section

namespace SigmaModel.LocNear

open LocSiteSums

private theorem stepNorm_sqMap (g : Bool × Bool × Bool) (v : Site 0 0) :
    stepNorm (toLattice (sqMap g v)) = stepNorm (toLattice v) := by
  have hn (x : ZMod 0) : Int.natAbs (-x) = Int.natAbs x :=
    Int.natAbs_neg (x : ℤ)
  obtain ⟨a, b, c⟩ := g
  cases a <;> cases b <;> cases c <;>
    simp [sqMap, stepNorm, toLattice, coordInt, hn, Nat.add_comm]

private theorem path_base_offset {o d : Site 0 0} {e : Bond 0}
    (he : e ∈ pathBonds o d) :
    ∃ v : Site 0 0, e.1 = o + v ∧ stepNorm (toLattice v) ≤ stepNorm (toLattice d) := by
  classical
  have habs {a j : ℤ} (hj : j ∈ Finset.Ico (min 0 a) (max 0 a)) : j.natAbs ≤ a.natAbs := by
    rw [Finset.mem_Ico] at hj
    omega
  have hzero {a j : ℤ} (hj : j ∈ ({0, a} : Finset ℤ)) : j.natAbs ≤ a.natAbs := by
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simp
    · simp_all
  unfold pathBonds at he
  rcases Finset.mem_union.mp he with he | he
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨h₀, h₁⟩ := Finset.mem_product.mp hv
    refine ⟨((v.1 : ZMod 0), (v.2 : ZMod 0)), rfl, ?_⟩
    exact Nat.add_le_add (habs h₀) (hzero h₁)
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨h₀, h₁⟩ := Finset.mem_product.mp hv
    refine ⟨((v.1 : ZMod 0), (v.2 : ZMod 0)), rfl, ?_⟩
    exact Nat.add_le_add (hzero h₀) (habs h₁)

theorem polyOffset_le {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0)
    (j : Fin k) (g : Bool × Bool × Bool) :
    stepNorm (toLattice (sqMap g (r j).1)) + 1 ≤ polyRadius r ∧
      stepNorm (toLattice (sqMap g (r j).2)) + 1 ≤ polyRadius r := by
  simp only [stepNorm_sqMap]
  have hs := Finset.single_le_sum
    (f := fun j => stepNorm (toLattice (r j).1) + stepNorm (toLattice (r j).2))
    (fun j _ => Nat.zero_le _) (Finset.mem_univ j)
  unfold polyRadius
  omega

private theorem poly_bond_offset {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0)
    {sym : Finset (Bool × Bool × Bool)} {o : Site 0 0} {e : Bond 0}
    (he : e ∈ polyGraphOn sym r o) :
    ∃ v : Site 0 0, e.1 = o + v ∧ stepNorm (toLattice v) + 1 ≤ polyRadius r := by
  classical
  have hp (d : Site 0 0) (hd : stepNorm (toLattice d) + 1 ≤ polyRadius r)
      (he : e ∈ pathBonds o d) :
      ∃ v : Site 0 0, e.1 = o + v ∧ stepNorm (toLattice v) + 1 ≤ polyRadius r := by
    obtain ⟨v, hv, hn⟩ := path_base_offset he
    exact ⟨v, hv, (Nat.add_le_add_right hn 1).trans hd⟩
  have hstep (j : Fin 2) :
      stepNorm (toLattice (step 0 0 j)) = 1 ∧ stepNorm (toLattice (-step 0 0 j)) = 1 := by
    fin_cases j <;> decide
  rcases Finset.mem_union.mp he with he | he
  · obtain ⟨g, _, hg⟩ := Finset.mem_biUnion.mp he
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hg
    rcases Finset.mem_union.mp hj with hj | hj
    · exact hp _ (polyOffset_le r j g).1 hj
    · exact hp _ (polyOffset_le r j g).2 hj
  · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp he
    rcases Finset.mem_union.mp hj with hj | hj
    · exact hp _ (by rw [(hstep j).1]; unfold polyRadius; omega) hj
    · exact hp _ (by rw [(hstep j).2]; unfold polyRadius; omega) hj

private theorem plane_graphDist_le (x y : Lattice) :
    Periods.plane.graphDist x y ≤ stepNorm (y - x) :=
  ObsLoads.graphDist_le Periods.plane (z := y - x) rfl

private theorem site_cases {G : Type} [AddCommGroup G] (T : Periods G) (Y : Finset (EdgeOf G))
    (x : G) (hx : x ∈ T.sites Y) :
    ∃ e ∈ Y, x = e.1 ∨ x = T.tip e := by
  classical
  unfold Periods.sites at hx
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
    exact ⟨e, he, Or.inl rfl⟩
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
    exact ⟨e, he, Or.inr rfl⟩

open Classical in
theorem poly_diameter {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0)
    (sym : Finset (Bool × Bool × Bool)) (o : Site 0 0) (R : ℝ) (hR : 2 * (polyRadius r : ℝ) ≤ R) :
    LocWithin Periods.plane R
      (Periods.plane.sites ((polyGraphOn sym r o).image fun e => (toLattice e.1, e.2))) := by
  classical
  let Y := (polyGraphOn sym r o).image fun e => (toLattice e.1, e.2)
  have hx (x : Lattice) (hx : x ∈ Periods.plane.sites Y) :
      Periods.plane.graphDist (toLattice o) x ≤ polyRadius r := by
    obtain ⟨e', he', heq⟩ := site_cases Periods.plane Y x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
    obtain ⟨v, hv, hlen⟩ := poly_bond_offset r he
    rcases heq with rfl | rfl
    · change Periods.plane.graphDist (toLattice o) (toLattice e.1) ≤ _
      rw [hv, toLattice_add]
      refine (plane_graphDist_le _ _).trans ?_
      rw [add_sub_cancel_left]
      omega
    · have hu : Periods.plane.tip (toLattice e.1, e.2) =
          toLattice o + (toLattice v + unitStep e.2) := by
        simp [Periods.tip, Periods.step, Periods.plane, hv, toLattice_add, add_assoc]
      rw [hu]
      refine (plane_graphDist_le _ _).trans ?_
      rw [add_sub_cancel_left]
      exact (ObsLoads.stepNorm_add_le _ _).trans (by rw [ObsLoads.stepNorm_unit]; exact hlen)
  intro x hx' y hy'
  have hxy : Periods.plane.graphDist x y ≤ polyRadius r + polyRadius r := by
    refine (ObsLoads.graphDist_triangle _ x (toLattice o) y).trans ?_
    rw [ObsLoads.graphDist_symm _ x (toLattice o)]
    exact Nat.add_le_add (hx x hx') (hx y hy')
  have hxy' : (Periods.plane.graphDist x y : ℝ) ≤ 2 * (polyRadius r : ℝ) := by
    rw [two_mul]
    exact_mod_cast hxy
  exact hxy'.trans hR

@[expose] noncomputable def polyLength {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0) : ℝ :=
  ∑ i, (Real.sqrt (sqNorm (r i).1) + Real.sqrt (sqNorm (r i).2))

theorem poly_radius_length {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0) :
    (polyRadius r : ℝ) ≤ 2 + 2 * polyLength r := by
  have h (v : Site 0 0) : (stepNorm (toLattice v) : ℝ) ≤ 2 * Real.sqrt (sqNorm v) := by
    have h₁ : |(coordInt v.1 : ℝ)| ≤ Real.sqrt (sqNorm v) := by
      apply Real.abs_le_sqrt
      nlinarith [show sqNorm v = (coordInt v.1 : ℝ) ^ 2 + (coordInt v.2 : ℝ) ^ 2 from rfl]
    have h₂ : |(coordInt v.2 : ℝ)| ≤ Real.sqrt (sqNorm v) := by
      apply Real.abs_le_sqrt
      nlinarith [show sqNorm v = (coordInt v.1 : ℝ) ^ 2 + (coordInt v.2 : ℝ) ^ 2 from rfl]
    change (((coordInt v.1).natAbs + (coordInt v.2).natAbs : ℕ) : ℝ) ≤ _
    push_cast
    have c (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [c, c]
    linarith
  simp only [polyRadius, polyLength, Nat.cast_add, Nat.cast_ofNat, Nat.cast_sum, Finset.mul_sum]
  gcongr with i
  linarith [h (r i).1, h (r i).2]

theorem large_poly_length {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0)
    (sym : Finset (Bool × Bool × Bool)) (o : Site 0 0) {R : ℝ} (hR : 8 ≤ R)
    (hpoly : ¬ LocWithin Periods.plane R
      (Periods.plane.sites ((polyGraphOn sym r o).image fun e => (toLattice e.1, e.2)))) :
    R / 8 ≤ polyLength r := by
  have h := lt_of_not_ge (fun he => hpoly (poly_diameter r sym o R he))
  linarith [poly_radius_length r]

theorem polyTerm_eq_of_disjoint {G : Type} [AddCommGroup G] {n k : ℕ}
    (T : Periods G) (sym : Finset (Bool × Bool × Bool)) (r : Fin k → Site 0 0 × Site 0 0)
    (o : G) (S : Finset G) (p q : Config G n) (hp : ∀ x ∉ S, p x = q x)
    (hf : ∀ x ∈ S, polyRadius r < T.graphDist o x) :
    polyTermOn sym r (toPlane (T.lift o)) (T.extend p) =
      polyTermOn sym r (toPlane (T.lift o)) (T.extend q) := by
  let x := toPlane (T.lift o)
  have hval (v : Site 0 0) (hv : stepNorm (toLattice v) ≤ polyRadius r) :
      T.extend p (x + v) = T.extend q (x + v) := by
    rw [extend_at_offset, extend_at_offset]
    apply hp
    intro hs
    have hd : T.graphDist o (o + T.proj (toLattice v)) ≤ stepNorm (toLattice v) :=
      ObsLoads.graphDist_le T (by simp)
    exact (not_lt_of_ge (hd.trans hv)) (hf _ hs)
  have ho : T.extend p x = T.extend q x := by
    simpa using hval 0 (by change 0 ≤ polyRadius r; exact Nat.zero_le _)
  change polyTermOn sym r x (T.extend p) = polyTermOn sym r x (T.extend q)
  unfold polyTermOn
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun g _ => Finset.prod_congr rfl fun j _ => ?_
    simp only [tangAt, ho, hval _ ((polyOffset_le r j g).1.trans' (Nat.le_succ _)),
      hval _ ((polyOffset_le r j g).2.trans' (Nat.le_succ _))]
  · have hunit : unitSquare (T.extend p) x = unitSquare (T.extend q) x := by
      unfold unitSquare
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hstep : stepNorm (toLattice (step 0 0 j)) = 1 ∧
          stepNorm (toLattice (-step 0 0 j)) = 1 := by fin_cases j <;> decide
      have hr : 1 ≤ polyRadius r := by unfold polyRadius; omega
      simp only [tangAt, sub_eq_add_neg, ho, hval _ (hstep.1.trans_le hr),
        hval _ (hstep.2.trans_le hr)]
    rw [hunit]

end SigmaModel.LocNear
