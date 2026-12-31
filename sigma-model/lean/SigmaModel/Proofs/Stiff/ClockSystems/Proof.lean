module

public import SigmaModel.Statements.Stiff.ClockParts
import SigmaModel.Proofs.Hist.ObservationSymmetry.Proof
import SigmaModel.Proofs.Stiff.ClockSystems.Energy
import SigmaModel.Proofs.Stiff.ClockSystems.Stage
import SigmaModel.Proofs.Stiff.ScalarHessianMatrix.Proof

/-!
# ClockSystems (P2:L1760–1815, L1968–1980, L2440–2463)

The step data of the rule families on the actual and the reference grid satisfy the input of the
history estimates with common constants, their energies match, and the data of the reference grid
have all block translations.
-/

public section

open SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff SigmaModel.Hist

namespace SigmaModel.ClockSystems

variable {d : ℕ}

/-- All block translations act on the step data of a symmetric family on a large reference grid. -/
private theorem exists_translations (hd : 2 ≤ d) (r : ClockRules d) (hs : r.Sizes)
    (ht : r.LocalTests) (P : PassConstants r.t.τ) (hP : P.Positive) (K : MoveConstants)
    (hK : K.Positive) :
    ∃ N : ℕ, ∀ g : Grid, g.Legal → g.L = r.L → g.remainder = 0 → N ≤ g.coarse →
      ∀ b : ℝ, 1 ≤ b → ∀ (I : Incoming g (d+1)) (S : Config g.Y (d+1) → Config g.X (d+1)),
      g.LocalCentres r.t.τ r.j S → g.ReferenceCentres r.t.τ S → ReferenceSymmetry r.t.τ I.U →
      ∀ (T : TrialSystem (r.input P g I S)) (D : ℕ),
        (r.input P g I S).ReferenceRules r.φ r.t P.cτ P.cm b K.B K.c₀ K.cpath K.cnoise
          K.k D K.N (decide (4 ≤ d+1)) T.base T.ratios →
      ∀ θ ∈ trialRange, (T.stage r.φ r.t P.cm b θ).Translations := by
  have hn : 3 ≤ d+1 := by omega
  have hL : 10 ≤ r.L := by have := hs.side.1; omega
  obtain ⟨hgrow, hC₁, hc₁, hC₂, hc₂, -⟩ := hP
  obtain ⟨N, -, hsym⟩ := HistoryObservationSymmetry.proof (d+1) hn r.φ hs.bump r.t ht.valid
    P.cτ P.cm r.L r.j P.M hL P.grow P.C₁ P.c₁ P.C₂ P.c₂ hgrow hC₁ hc₁ hC₂ hc₂
  refine ⟨N, ?_⟩
  intro g hg hgL hrem hN b hb I S hlocal href hU T D hR θ hθ
  let : LinearOrder g.TestLabel := T.order
  have hRθ := hR.2 θ hθ.1 hθ.2
  have hlit : LiteralInput (r.input P g I S) r.φ r.t r.L r.j P.M P.grow P.C₁ P.c₁ P.C₂ P.c₂ :=
    ⟨hg, hgL, rfl, rfl, rfl, hlocal⟩
  intro v
  let f : g.X ≃ g.X := Equiv.addRight
    (((g.L * v.1.val : ℕ) : ZMod g.fine), ((g.L * v.2.val : ℕ) : ZMod g.fine))
  have hgf : g.Symmetry (Equiv.addRight v) f :=
    Or.inl ⟨v, fun _ => rfl, fun x => by
      simp [f, Nat.cast_mul]
      exact ⟨rfl, rfl⟩⟩
  obtain ⟨A, hA, -, hobs, hfine⟩ :=
    hsym K.k D b θ K.B hb hθ.1 hθ.2 hK.1 (r.input P g I S) hlit (ht.guards g.coarse hg.1) hN
      hrem href hU (fun j => (T.ratios j).ruleAt θ) hRθ.1.1 hRθ.2.2 T.equiv T.budget T.cap
      (Equiv.addRight v) f hgf
  refine ⟨A, hA, fun y => ?_, fun x => ?_⟩
  · rw [hobs]
    rfl
  · rw [hfine]
    rfl

end SigmaModel.ClockSystems

namespace SigmaModel

open ClockSystems

/-- The marked data of a step on every pair of grids at every level. -/
theorem ClockSystems.proof : ClockSystems.Stmt := by
  intro d hd r hs ht hpred P K hP hK hpass hfamily
  refine ((exists_system hd r hs ht P K hK).and (exists_energetic hd r hs ht)).mono ?_
  intro radius C Q cDrop cPath _ _ _ ⟨hsystem, henergy⟩
  obtain ⟨bF, BF, m, hbF, hBF, hfamily⟩ := hfamily
  obtain ⟨bP, N₀, hbP, hpass⟩ := hpass
  obtain ⟨bQ, _, hpred⟩ := hpred
  obtain ⟨N, htrans⟩ := exists_translations hd r hs ht P hP K hK
  let B₀ : ℝ := max BF (max N₀ N)
  have hB₀ : 0 < B₀ := hBF.trans_le (le_max_left _ _)
  refine ⟨max bF (max bP bQ), B₀, m, hbF.trans (le_max_left _ _), hB₀, ?_⟩
  intro g g' hpair b hb hroom k I I' κ hlevel S S' hcentre
  have hbF' : bF ≤ b := (le_max_left _ _).trans hb
  have hbP' : bP ≤ b := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
  have hbQ' : bQ ≤ b := ((le_max_right _ _).trans (le_max_right _ _)).trans hb
  have hb1 : 1 ≤ b := hbF.trans hbF'
  have hbase : 1 ≤ 1 + Real.log b := le_add_of_nonneg_right (Real.log_nonneg hb1)
  have hBroom : B₀ ≤ (g.coarse : ℝ) :=
    (le_mul_of_one_le_right hB₀.le (one_le_pow₀ hbase)).trans hroom
  have hRF : BF * (1 + Real.log b) ^ m ≤ (g.coarse : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by linarith) _)).trans hroom
  have hN₀ : N₀ ≤ (g.coarse : ℝ) :=
    ((le_max_left _ _).trans (le_max_right BF _)).trans hBroom
  have hN : N ≤ g'.coarse := by
    have hNg : N ≤ g.coarse := (Nat.cast_le (α := ℝ)).mp
      (((le_max_right _ _).trans (le_max_right BF _)).trans hBroom)
    have := hpair.room.2
    omega
  have hpair₀ : r.Pair g g' :=
    ⟨hpair.legal, hpair.block, hpair.reference, hpair.room, hpair.margin⟩
  have hlevel₀ : r.Level k b I.U I.K I'.U I'.K κ :=
    ⟨hlevel.actual, hlevel.reference, hlevel.symmetry, hlevel.pair, hlevel.bound, hlevel.kernel,
      hlevel.strip, hlevel.affine, hlevel.jets, hlevel.first⟩
  have hcentre₀ : r.CentrePair b I I' S S' :=
    ⟨hcentre.actual, hcentre.reference, hcentre.symmetric, hcentre.agree⟩
  obtain ⟨D, base, ratios, base', ratios', hrules⟩ :=
    hfamily g g' hpair₀ b hbF' hRF k I I' κ hlevel₀ S S' hcentre₀
  obtain ⟨hin, hin'⟩ := hpass g g' hpair₀ hN₀ b hbP' k I I' κ hlevel₀ S S' hcentre₀
  -- the strip bound of the reference kernel is trivial
  have hstrip' : StripBound r.L r.α r.A r.E r.cK I'.K (planeFold g'.fine (convKer κ)) := by
    intro x y
    rw [hlevel.kernel, sub_self, abs_zero]
    have hA : 0 ≤ r.A := hs.strip.1.le
    have hE : 0 ≤ r.E := hs.strip.2.1.le
    unfold stripWeight
    positivity
  have hkernel (G : Grid) (hG : G.Legal) (hGL : G.L = r.L) (J : Incoming G (d+1))
      (hreg : StepRegular r.t.τ r.csp b r.M r.M' r.p J.U J.K)
      (hstrip : StripBound r.L r.α r.A r.E r.cK J.K (planeFold G.fine (convKer κ))) :
      ∀ x y, |J.K x y| ≤ r.B * Real.exp (-2*r.csp*siteDist x y) := by
    have hsym := ScalarHessianMatrix.proof (d+1) (by omega) G.fine r.t.τ r.csp b r.M r.M' r.p
      J.U J.K ht.valid.2.2.2.2.1 hreg
    exact (hpred b hbQ' G hG hGL k κ J.K hlevel.bound hsym.1 hsym.2 hstrip).1.2.2.2
  have hdata : GridData r b (r.input P g I S) :=
    ⟨hpair.legal.1, hpair.block.1, rfl, hin.margins, hin.bounds, hlevel.actual.1,
      hkernel g hpair.legal.1 hpair.block.1 I hlevel.actual.1 hlevel.strip, hlevel.actual.2,
      hcentre.actual⟩
  have hdata' : GridData r b (r.input P g' I' S') :=
    ⟨hpair.legal.2, hpair.block.2, rfl, hin'.margins, hin'.bounds, hlevel.reference.1,
      hkernel g' hpair.legal.2 hpair.block.2 I' hlevel.reference.1 hstrip', hlevel.reference.2,
      hcentre.reference⟩
  have hfam : FamilyData r P K b D (r.input P g I S) base ratios :=
    ⟨hrules.range, hrules.actual.1, fun θ hθ => (hrules.actual.2 θ hθ.1 hθ.2).1⟩
  have hfam' : FamilyData r P K b D (r.input P g' I' S') base' ratios' :=
    ⟨hrules.range, hrules.reference.1, fun θ hθ => (hrules.reference.2 θ hθ.1 hθ.2).1⟩
  obtain ⟨order, E, budget, cap, hT⟩ := hsystem b hb1 _ hdata D base ratios hfam
  obtain ⟨order', E', budget', cap', hT'⟩ := hsystem b hb1 _ hdata' D base' ratios' hfam'
  let T : TrialSystem (r.input P g I S) := ⟨order, base, ratios, E, budget, cap⟩
  let T' : TrialSystem (r.input P g' I' S') := ⟨order', base', ratios', E', budget', cap'⟩
  have hfine : g.fine ≤ g'.fine := by
    have := hpair.room.1
    omega
  refine ⟨T, T', ⟨D, hrules.range, hrules.reference, hrules.actual⟩, hT, hT', ⟨?_, ?_, ?_⟩, ?_⟩
  · exact henergy b hb1 P.cm true (r.input P g I S) (r.input P g I S) hpair.legal.1
      hpair.legal.1 hpair.block.1 hpair.block.1 (fun _ => rfl) (by simp) hlevel₀.actual.2 T T
  · exact henergy b hb1 P.cm true (r.input P g' I' S') (r.input P g' I' S') hpair.legal.2
      hpair.legal.2 hpair.block.2 hpair.block.2 (fun _ => rfl) (by simp) hlevel₀.reference.2 T' T'
  · exact henergy b hb1 P.cm false (r.input P g I S) (r.input P g' I' S') hpair.legal.1
      hpair.legal.2 hpair.block.1 hpair.block.2 (by simp) (fun _ => ⟨hfine, hpair.reference⟩)
      hlevel₀.pair T T'
  · exact htrans g' hpair.legal.2 hpair.block.2 hpair.reference hN b hb1 I' S'
      (hcentre.reference.elim fun _ h => h.2.1) hcentre.symmetric hlevel.symmetry T' D
      hrules.reference

end SigmaModel
