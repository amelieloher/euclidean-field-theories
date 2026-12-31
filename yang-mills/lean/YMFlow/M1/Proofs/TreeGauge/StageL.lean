module

public import YMFlow.M1.Proofs.TreeGauge.StageZT
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc11

/-!
# TreeGauge: the transfer to the torus and the loops of the links of a cube (`TransferStmt`,
`LoopStmt`, `LoopTStmt`)
-/

public section

noncomputable section

namespace YMFlow.M1.TreeGauge

open YMFlow

variable {N : ℕ}

theorem mem_linksOf {R : Type} [CommRing R] {o : Pt R} {E : List Ent} {f : Link R × Bool}
    (h : f ∈ linksOf o E) : ∃ a ∈ E, f = ((o + cst a.1, a.2.1), a.2.2) := by
  simp only [linksOf, List.mem_map] at h
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a, ha, rfl⟩

theorem tgt_cst {R : Type} [CommRing R] (o : Pt R) (w : Pt ℤ) (k : Dir) :
    Link.tgt (o + cst w, k) = o + cst (w + unit k) := by
  simp only [Link.tgt]
  rw [cst_add, cst_unit, add_assoc]

theorem length_loopOff_le (z : Pt ℤ) (i : Dir) (B B' : ℕ) (hz : ∀ a, |z a| ≤ B)
    (hz1 : ∀ a, |(z + (unit i : Pt ℤ)) a| ≤ B') : (loopOff z i).length ≤ 4 * B + 1 + 4 * B' := by
  rw [length_loopOff]
  have h0 := Lib.Misc.natAbs_le_of_abs_le (hz 0)
  have h1 := Lib.Misc.natAbs_le_of_abs_le (hz 1)
  have h2 := Lib.Misc.natAbs_le_of_abs_le (hz 2)
  have h3 := Lib.Misc.natAbs_le_of_abs_le (hz 3)
  have g0 := Lib.Misc.natAbs_le_of_abs_le (hz1 0)
  have g1 := Lib.Misc.natAbs_le_of_abs_le (hz1 1)
  have g2 := Lib.Misc.natAbs_le_of_abs_le (hz1 2)
  have g3 := Lib.Misc.natAbs_le_of_abs_le (hz1 3)
  omega

theorem abs_of_inCube0 {r : ℕ} {z : Pt ℤ} (h : InCube 0 r z) : ∀ a, |z a| ≤ r := fun a => by
  simpa using h a

theorem inCube_of_abs {R : ℕ} (o : Pt ℤ) (w : Pt ℤ) (h : ∀ a, |w a| ≤ R) : InCube o R (o + cst w) :=
  fun a => by simpa [cst] using h a

theorem transferStmt : _root_.YMFlow.TreeGauge.TransferStmt N := by
  intro L o R U V hV z i hz hz1
  have hz' := abs_of_inCube0 hz
  have hz1' := abs_of_inCube0 hz1
  rw [loopHol_eq_lval, loopHol_eq_lval, linksOf_proj, lval_map]
  unfold lval
  congr 1
  refine List.map_congr_left fun f hf => ?_
  obtain ⟨a, ha, rfl⟩ := mem_linksOf hf
  obtain ⟨b1, b2⟩ := loopOff_bound z i R hz' hz1' a ha
  have hc1 := inCube_of_abs (R := R) o a.1 b1
  have hc2 : InCube o R (Link.tgt (o + cst a.1, a.2.1)) := by
    rw [tgt_cst]
    exact inCube_of_abs o _ b2
  simp only [hV _ hc1 hc2]

theorem loopStmt : _root_.YMFlow.TreeGauge.LoopStmt := by
  intro o R hR z i hz hz1
  have hz' := abs_of_inCube0 hz
  have hz1' := abs_of_inCube0 hz1
  refine ⟨linksOf o (loopOff z i), ?_, ?_, ?_, ?_⟩
  · simp only [linksOf, List.length_map]
    have := length_loopOff_le z i R R hz' hz1'
    omega
  · intro r hr
    have hr' := abs_of_inCube0 hr
    have hr1 : ∀ a, |(z + (unit i : Pt ℤ)) a| ≤ ((r + 1 : ℕ) : ℤ) := fun a => by
      have : |(unit i : Pt ℤ) a| ≤ 1 := by
        rw [Lib.Misc.unit_apply]
        split_ifs <;> simp
      calc |(z + (unit i : Pt ℤ)) a| ≤ |z a| + |(unit i : Pt ℤ) a| := abs_add_le _ _
        _ ≤ ((r + 1 : ℕ) : ℤ) := by
          have := hr' a
          push_cast
          linarith
    simp only [linksOf, List.length_map]
    have := length_loopOff_le z i r (r + 1) hr' hr1
    omega
  · intro f hf
    obtain ⟨a, ha, rfl⟩ := mem_linksOf hf
    obtain ⟨b1, b2⟩ := loopOff_bound z i R hz' hz1' a ha
    refine ⟨inCube_of_abs o a.1 b1, ?_, fun r hr => ?_⟩
    · show InCube o R (Link.tgt (o + cst a.1, a.2.1))
      rw [tgt_cst]
      exact inCube_of_abs o _ b2
    · have hr' := abs_of_inCube0 hr
      have hr1 : ∀ a, |(z + (unit i : Pt ℤ)) a| ≤ ((r + 1 : ℕ) : ℤ) := fun a => by
        have : |(unit i : Pt ℤ) a| ≤ 1 := by
          rw [Lib.Misc.unit_apply]
          split_ifs <;> simp
        calc |(z + (unit i : Pt ℤ)) a| ≤ |z a| + |(unit i : Pt ℤ) a| := abs_add_le _ _
          _ ≤ ((r + 1 : ℕ) : ℤ) := by
            have := hr' a
            push_cast
            linarith
      obtain ⟨c1, c2⟩ := loopOff_bound z i ((r + 1 : ℕ) : ℤ)
        (fun a => (hr' a).trans (by push_cast; linarith)) hr1 a ha
      refine ⟨inCube_of_abs o a.1 c1, ?_⟩
      show InCube o (r + 1) (Link.tgt (o + cst a.1, a.2.1))
      rw [tgt_cst]
      exact inCube_of_abs o _ c2
  · intro G _ U
    rw [loopHol_eq_lval]
    rfl

theorem natAbs_valMinAbs_le_pdist {L : ℕ+} (x o : Pt (Torus L)) (a : Dir) :
    ((x a - o a).valMinAbs).natAbs ≤ pdist x o := by
  unfold pdist
  exact Finset.le_sup (f := fun i => CoordAbs.cabs (x i - o i)) (Finset.mem_univ a)

theorem loopTStmt : _root_.YMFlow.TreeGauge.LoopTStmt N := by
  intro L o R hR1 hR e he
  obtain ⟨z, hz, hz1, h1, h2, h3⟩ := linkOfCubeT_decomp o R hR1 hR e he
  refine ⟨linksOf o (loopOff z e.2), ?_⟩
  dsimp only
  set r := pdist e.1 o with hr
  have hzr : ∀ a, |z a| ≤ r := fun a => by
    have := natAbs_valMinAbs_le_pdist e.1 o a
    rw [h2 a] at this
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this
  have hzr1 : ∀ a, |(z + (unit e.2 : Pt ℤ)) a| ≤ ((r + 1 : ℕ) : ℤ) := fun a => by
    calc |(z + (unit e.2 : Pt ℤ)) a| ≤ |z a| + |(unit e.2 : Pt ℤ) a| := abs_add_le _ _
      _ ≤ ((r + 1 : ℕ) : ℤ) := by
        have := hzr a
        have := Lib.Misc.abs_unit_le e.2 a
        push_cast
        linarith
  have hzr' : ∀ a, |z a| ≤ ((r + 1 : ℕ) : ℤ) := fun a => (hzr a).trans (by push_cast; linarith)
  refine ⟨?_, ?_, ?_⟩
  · simp only [linksOf, List.length_map]
    refine le_min ?_ ?_
    · have := length_loopOff_le z e.2 r (r + 1) hzr hzr1
      omega
    · have := length_loopOff_le z e.2 R R hz hz1
      omega
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_linksOf ha
    obtain ⟨b1, b2⟩ := loopOff_bound z e.2 R hz hz1 b hb
    obtain ⟨c1, c2⟩ := loopOff_bound z e.2 ((r + 1 : ℕ) : ℤ) hzr' hzr1 b hb
    exact ⟨linkOfCubeT_of o R b.1 b.2.1 b1 b2, linkOfCubeT_of o (r + 1) b.1 b.2.1 c1 c2⟩
  · intro U
    obtain ⟨zU, -, -, hzU, hU⟩ := key_torus o R hR1 hR U e he
    have : zU = z := hzU.symm.trans (funext h2)
    subst this
    rw [hU, loopHol_eq_lval]
    rfl

end YMFlow.M1.TreeGauge
