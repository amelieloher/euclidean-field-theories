module

public import SigmaModel.Defs.Obs.Class
import SigmaModel.Proofs.Loc.SiteSums.Geometry
import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-! All sites read by a masked polynomial lie within its total path length (L2890). -/

public section

namespace SigmaModel.LocSiteSums

open scoped Matrix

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

@[expose] def polyRadius {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0) : ℕ :=
  2 + ∑ j, (stepNorm (toLattice (r j).1) + stepNorm (toLattice (r j).2))

private theorem polyOffset_le {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0)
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

variable {G : Type} [AddCommGroup G] (T : Periods G)

private theorem offset_dist_le (o : G) (v : Site 0 0) :
    T.graphDist o (T.proj (toLattice (toPlane (T.lift o) + v))) ≤ stepNorm (toLattice v) := by
  apply graphDist_le_of_proj
  rw [toLattice_add, toLattice_toPlane, map_add, T.proj_lift]
  abel

open Classical in
@[expose] noncomputable def maskedPoly {n k : ℕ} (sym : Finset (Bool × Bool × Bool)) (u : ℝ)
    (o : G) (r : Fin k → Site 0 0 × Site 0 0) (q : Config G n) : ℝ :=
  let b := toPlane (T.lift o)
  if IsShort u (polyGraphOn sym r b) (T.extend q) then polyTermOn sym r b (T.extend q) else 0

theorem maskedPoly_eq_of_far {n k : ℕ} (sym : Finset (Bool × Bool × Bool)) (u : ℝ)
    (o x : G) (r : Fin k → Site 0 0 × Site 0 0) {q q' : Config G n}
    (hq : Set.EqOn q q' ({x} : Set G)ᶜ) (hx : polyRadius r < T.graphDist o x) :
    maskedPoly T sym u o r q = maskedPoly T sym u o r q' := by
  classical
  let b := toPlane (T.lift o)
  have hval (v : Site 0 0) (hv : stepNorm (toLattice v) ≤ polyRadius r) :
      T.extend q (b + v) = T.extend q' (b + v) := by
    apply hq
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro he
    have hd := offset_dist_le T o v
    rw [he] at hd
    omega
  have hbase : T.extend q b = T.extend q' b := by
    simpa using hval 0 (by change 0 ≤ polyRadius r; exact Nat.zero_le _)
  have hbond (e : Bond 0) (he : e ∈ polyGraphOn sym r b) :
      bondDiff (T.extend q) e = bondDiff (T.extend q') e := by
    obtain ⟨v, hv, hn⟩ := poly_bond_offset r he
    unfold bondDiff
    have he' : e.tip = b + (v + step 0 0 e.2) := by rw [Bond.tip, hv, add_assoc]
    rw [he', hv, hval v (by omega), hval _ ?_]
    rw [toLattice_add]
    have ha := Int.natAbs_add_le (toLattice v 0) (toLattice (step 0 0 e.2) 0)
    have hb := Int.natAbs_add_le (toLattice v 1) (toLattice (step 0 0 e.2) 1)
    have hs : stepNorm (toLattice (step 0 0 e.2)) = 1 := by
      rw [toLattice_step]
      have ht (i : Fin 2) : stepNorm (unitStep i) = 1 := by fin_cases i <;> decide
      exact ht e.2
    unfold stepNorm at hs hn ⊢
    simp only [Pi.add_apply]
    omega
  have hm : IsShort u (polyGraphOn sym r b) (T.extend q) =
      IsShort u (polyGraphOn sym r b) (T.extend q') := by
    apply propext
    constructor <;> intro h e he
    · rw [← hbond e he]
      exact h e he
    · rw [hbond e he]
      exact h e he
  have hpoly : polyTermOn sym r b (T.extend q) = polyTermOn sym r b (T.extend q') := by
    unfold polyTermOn
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun g _ => Finset.prod_congr rfl fun j _ => ?_
      simp only [tangAt, hbase, hval _ ((polyOffset_le r j g).1.trans' (Nat.le_succ _)),
        hval _ ((polyOffset_le r j g).2.trans' (Nat.le_succ _))]
    · congr 1
      rw [show unitSquare (T.extend q) b = unitSquare (T.extend q') b by
        unfold unitSquare
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hstep : stepNorm (toLattice (step 0 0 j)) = 1 ∧
            stepNorm (toLattice (-step 0 0 j)) = 1 := by fin_cases j <;> decide
        have hr : 1 ≤ polyRadius r := by unfold polyRadius; omega
        simp only [tangAt, sub_eq_add_neg, hbase, hval _ (hstep.1.trans_le hr),
          hval _ (hstep.2.trans_le hr)]]
  change (if IsShort u (polyGraphOn sym r b) (T.extend q)
      then polyTermOn sym r b (T.extend q) else 0) = _
  unfold maskedPoly
  rw [hm, hpoly]

end SigmaModel.LocSiteSums
