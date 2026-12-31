module

public import SigmaModel.Statements.Tilt.Replay
public import SigmaModel.Proofs.Tilt.PathSumAssembly.Average
public import SigmaModel.Proofs.Tilt.LargeComponents.Combinatorics
public import SigmaModel.Proofs.Tilt.LargeComponents.Candidates

/-!
# The steps of the descent in `TiltLargeComponents` (P2:L5695–5708)

The union bound of the event `G_m` over steps, offsets and connected sets of `m+1` labels, the
count of these sets by `TiltExceptionalCount`, and the sum over the anchors of the
probabilities that they fail.
-/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff
open SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltLargeComponents

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs}

/-- The connected sets of `m+1` labels of one step which touch a block. -/
@[expose] noncomputable def exSets (D : Chain s hs) (l : Fin s.J) (y : (s.grid hs true l).Y)
    (m : ℕ) : Finset (Finset (s.grid hs true l).TestLabel) :=
  letI := (D.steps true l).order
  (connectedTouching (D.steps true l).data y).filter fun B => B.card = m+1

theorem measure_largeBad_le (Q : Measure (DescentSample D)) (lo hi : Fin (s.J+1))
    (ρ m d₀ j : ℕ) (x : s.LevelSite true (Fin.last s.J)) :
    Q (largeBad D lo hi ρ m d₀ j x) ≤
      ∑ l ∈ stepsIn s lo hi,
        ∑ a ∈ offsetBox (pathRadius s.L ρ m d₀ j (s.J - l.succ.val)),
          ∑ B ∈ exSets D l (placed s.L (s.J - l.succ.val) x a) m, Q (failsAt D l B) := by
  classical
  have hsub : largeBad D lo hi ρ m d₀ j x ⊆
      ⋃ l ∈ stepsIn s lo hi,
        ⋃ a ∈ offsetBox (pathRadius s.L ρ m d₀ j (s.J - l.succ.val)),
          ⋃ B ∈ exSets D l (placed s.L (s.J - l.succ.val) x a) m, failsAt D l B := by
    rintro ω ⟨l, h1, h2, A, hcon, hsubA, hcard, lab, hlab, y, hy, a, ha, rfl⟩
    let := (D.steps true l).order
    obtain ⟨B, hBA, hlabB, hBcard, hBcon⟩ :=
      exists_connected_card (D.steps true l).data.rules hcon hlab m hcard
    simp only [Set.mem_iUnion]
    refine ⟨l, PathSumAsm.mem_stepsIn.mpr ⟨h1, h2⟩, a, ha, B, ?_, hBA.trans hsubA⟩
    unfold exSets connectedTouching
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hBcon, lab, hlabB, hy⟩, hBcard⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine Finset.sum_le_sum fun l _ => (measure_biUnion_finset_le _ _).trans ?_
  exact Finset.sum_le_sum fun a _ => measure_biUnion_finset_le _ _

/-- The bounds of `TiltExceptionalCount` for the move constants of one rule set. -/
@[expose] def CountBounds (r : Cal.Rules) (C' : ℝ) (P' : ℕ) : Prop :=
  ∀ (g : Grid), g.Legal → ∀ [LinearOrder g.TestLabel], ∀ n : ℕ,
  ∀ d : Hist.StepData g.X g.Y g.Y g.TestLabel n,
  Hist.RuleProperties d r.Cmove r.Pmove r.cDrop r.cPath → d.block = g.index →
  let M := Nat.ceil (C'*(1+Real.log d.b)^P')
  ∀ y : g.Y, ∀ a : ℕ, 1 ≤ a →
    (∑ A ∈ (connectedTouching d y).filter (fun A => A.card = a),
      (componentChildren d A).card) ≤ (2*M^2)^a ∧
    ∀ A ∈ connectedTouching d y, A.card = a →
      ∀ z ∈ componentChildren d A, siteDist (g.index z) y ≤ M*a

/-- The count of the candidate sets and the distance of blocks which share one. -/
theorem step_facts {r : Cal.Rules} (hD : r.ChainInput D) {C' : ℝ} {P' : ℕ}
    (hExc : CountBounds r C' P') (l : Fin s.J) (m : ℕ) :
    1 ≤ D.b l.val ∧
      (∀ y, (exSets D l y m).card ≤
        (2*(Nat.ceil (C'*(1+Real.log (D.b l.val))^P'))^2)^(m+1)) ∧
      ∀ y y', ∀ B ∈ exSets D l y m, ∀ B' ∈ exSets D l y' m, (∃ lab, lab ∈ B ∧ lab ∈ B') →
        siteDist y y' ≤ Nat.ceil (C'*(1+Real.log (D.b l.val))^P')*(m+1) +
          Nat.ceil (C'*(1+Real.log (D.b l.val))^P')*(m+1) := by
  let := (D.steps true l).order
  have hstep := (hD.2.2.2.2.2.2.1 true).2.2.1 l
  have hleg := (hD.2.2.2.2.2.2.2.2.1 true l).1
  have hb : (D.steps true l).data.b = D.b l.val := hstep.2.2.2.2.1
  have hpatch : ∀ j, ((D.steps true l).data.rules j).patch.Nonempty := fun j =>
    (hstep.1.moving j).1.mono (hstep.1.locality j).1
  have hex := PathSumAsm.exceptional_step hD hExc l
  refine ⟨hb ▸ hstep.1.positive.2.1, fun y => ?_, fun y y' B hB B' hB' h => ?_⟩
  · have h1 := card_touching_le (D.steps true l).data hleg hpatch y (m+1)
    have h2 := (hex y).1 (m+1) (by omega)
    exact h1.trans (by exact_mod_cast h2)
  · have h1 := Finset.mem_filter.mp hB
    have h2 := Finset.mem_filter.mp hB'
    have := dist_of_common_label (D.steps true l).data hleg hpatch _ (fun y => (hex y).2)
      h1.1 h2.1 h
    rwa [h1.2, h2.2] at this

/-- The candidate sets of one step and one offset, summed over the anchors: a bound for every
choice of one candidate on a part of the anchors gives a bound for the sum over all of them. -/
theorem anchor_sum {r : Cal.Rules} (hD : r.ChainInput D) {C' : ℝ} {P' : ℕ}
    (hExc : CountBounds r C' P') (hsL : 0 < s.L) (l : Fin s.J) (m Mmax : ℕ)
    (hM : Nat.ceil (C'*(1+Real.log (D.b l.val))^P') ≤ Mmax) (a : Site 0 0)
    (G : Finset (s.LevelSite true (Fin.last s.J))) (Q : G → Measure (DescentSample D))
    [∀ x, IsFiniteMeasure (Q x)] (V : ℝ)
    (hfam : ∀ (G' : Finset G) (B : G → Finset (s.grid hs true l).TestLabel),
      (∀ x ∈ G', (B x).card = m+1) →
      (∀ x ∈ G', ∀ F ⊆ G', (∀ y ∈ F, ∃ lab, lab ∈ B x ∧ lab ∈ B y) →
        F.card ≤ (2*(Mmax*(m+1) + Mmax*(m+1))+1)^2) →
      ∑ x ∈ G', (Q x).real (failsAt D l (B x)) ≤ V) :
    ∑ x : G, ∑ B ∈ exSets D l (placed s.L (s.J - l.succ.val) x.val a) m,
        Q x (failsAt D l B) ≤
      ENNReal.ofReal
        (((2*(Nat.ceil (C'*(1+Real.log (D.b l.val))^P'))^2)^(m+1) : ℕ) * V) := by
  have hcoarse := s.levelNeZero hs true l.succ
  have hterm : NeZero (s.sideAt true s.J) := s.levelNeZero hs true (Fin.last s.J)
  have hside : s.sideAt true l.succ = s.sideAt true s.J * s.L^(s.J - l.succ.val) := by
    unfold Schedule.sideAt referenceSide
    simp
  obtain ⟨-, hcount, hdist⟩ := step_facts hD hExc l m
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine sum_le_mul_of_choice Finset.univ
    (fun x : G => exSets D l (placed s.L (s.J - l.succ.val) x.val a) m)
    (fun x B => Q x (failsAt D l B)) _ (fun x _ => hcount _) (ENNReal.ofReal V)
    fun G' _ B hB => ?_
  have h := hfam G' B (fun x hx => (Finset.mem_filter.mp (hB x hx)).2) ?_
  · have hfin : ∀ x : G, Q x (failsAt D l (B x)) =
        ENNReal.ofReal ((Q x).real (failsAt D l (B x))) := fun x =>
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    rw [Finset.sum_congr rfl fun x _ => hfin x,
      ← ENNReal.ofReal_sum_of_nonneg fun x _ => measureReal_nonneg]
    exact ENNReal.ofReal_le_ofReal h
  · intro x hx Fs hFs hmeet
    have hnear := card_near (R := s.sideAt true s.J) (R' := s.sideAt true l.succ)
      hside hsL a (Fs.image Subtype.val) (placed s.L (s.J - l.succ.val) x.val a)
      (Mmax*(m+1) + Mmax*(m+1))
    rw [← Finset.card_image_of_injective Fs Subtype.val_injective]
    refine le_trans (Finset.card_le_card fun z hz => ?_) hnear
    refine Finset.mem_filter.mpr ⟨hz, ?_⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    refine (hdist _ _ _ (hB x hx) _ (hB y (hFs hy)) (hmeet y hy)).trans ?_
    exact add_le_add (Nat.mul_le_mul_right _ hM) (Nat.mul_le_mul_right _ hM)

end SigmaModel.TiltLargeComponents
