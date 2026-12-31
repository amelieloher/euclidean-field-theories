module

public import SigmaModel.Statements.Moves.EndpointAssembly

/-! p.cpt.moves, p.cpt.descent, l.cpt.count (P2:L1509–1536, L1583–1604). Initial assembly. -/

@[expose] public section

open MeasureTheory SigmaModel.Compact

namespace SigmaModel

/-- P2:L1509–1512, L1583–1604 at i=-1, every n≥3. -/
theorem initialMatchedMoves
    (hnorm : CompactSelectorNormalization.Stmt) (hpass : CompactEndpointPasses.Stmt)
    (hcount : CompactInitialCounts.Stmt) (hsel : CompactInitialSelectors.Stmt)
    (hselecting : CompactInitialSelecting.Stmt) :
    CompactInitialMatchedMoves.Stmt := by
  intro n hn d hd hδ
  obtain ⟨Bsel, c₀, c, mmin, b₀, k, kf, D, q1, p1, p2, q2, q3, q4, hkD, hsel⟩ := hsel n hn d hd
  obtain ⟨N, Mc, hcount⟩ := hcount n hn kf c₀ p1 k D ⌊Bsel⌋₊
  have hprof : PassProfile 1 2 := d.cut
  obtain ⟨Cpass, hCpass, hpass⟩ := hpass n hn d hd hprof 9 (by norm_num)
  obtain ⟨M, B', hB', _, hM1, hM, hnorm⟩ :=
    hnorm mmin (max Bsel Cpass) q2 (q1.trans (le_max_left _ _))
  let B := max Bsel B'
  have hBB : Bsel ≤ B := le_max_left _ _
  have hB'B : B' ≤ B := le_max_right _ _
  refine ⟨B, c₀, c, b₀, k, D, N, Mc, q1.trans hBB, p1, p2, q3, q4, hkD, ?_⟩
  intro b hb
  have hb1 : 1 ≤ b := q3.trans hb
  obtain ⟨fam, h1, h2⟩ := hsel b hb
  refine ⟨fun R _ j => ((fam R j).normalised M fun _ =>
    (initialPassData d b).pass j).ruleAt 1, ?_, ?_⟩
  · intro R _ hR
    obtain ⟨⟨hs1, hs2, hs3⟩, hsym⟩ := h1 R hR
    have hsub := fun j => support_normalised (M := M)
      (P := fun _ => (initialPassData (n := n) d b).pass j) 1 (hs1 j).1
    have hfam : RuleFamily (initialPassData d b) Set.univ b B k D
        (fun j => ((fam R j).normalised M fun _ => (initialPassData d b).pass j).ruleAt 1) :=
      family_normalised (k₀ := d.rcut + 1) q2 hb1 q1 hBB hB' hB'B le_rfl hM hnorm
        (hpass R (by omega) b hb1).1 hCpass
        (fun j => by
          obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩ := hs1 j
          exact ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12,
            fun Q hQ => absurd hQ (Finset.notMem_empty Q)⟩)
        (fun r _ j hj => (hs2 j).2.2.2.2.2 r (hselecting n hn d hd hδ R b r.1 j hj)) hs3
    refine ⟨hfam, fun j => ?_, ?_, ?_⟩
    · obtain ⟨t1, t2, t3, t4, t5, _⟩ := hs2 j
      exact ⟨fun r mark hr => t1 r mark (hsub j hr), t2.mono hBB,
        fun r mark hr => t3.mono hb1 hBB r mark (hsub j hr), t4⟩
    · exact hcount R (by omega) _
        (fun j => ⟨(hs1 j).2.2.2.2.2.2.2.1,
          (hs1 j).2.2.2.2.2.2.1 ▸ (hs1 j).2.2.2.2.2.2.2.2.1,
          (hs1 j).2.2.2.2.2.2.1 ▸ (hs1 j).2.2.2.2.2.2.2.2.2.1,
          fun r mark hr => (hs2 j).1 r mark (hsub j hr),
          fun r mark hr => (hs2 j).2.2.2.2.1 r mark (hsub j hr)⟩)
        (fun x => Nat.le_floor (hs3 x))
    · exact endpointSymmetric_normalised (fun j => (hs1 j).1) hsym
  · intro R R' _ _ hR hR' same
    have h := endpointMatches_normalised (M := M) (q := initialPassData d b)
      (q' := initialPassData d b) (D := D) le_rfl (paths := true)
      (fun j => ((h1 R hR).1.1 j).1) (fun j => ((h1 R' hR').1.1 j).1) (h2 R R' hR hR' same)
    exact h

end SigmaModel

