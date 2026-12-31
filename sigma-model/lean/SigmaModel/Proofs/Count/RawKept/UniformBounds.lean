module

public import SigmaModel.Proofs.Count.RawTail.Frame
public import SigmaModel.Proofs.Count.RawTail.LogInput
public import SigmaModel.Proofs.Exp.LogTuples.Proof
public import SigmaModel.Proofs.Exp.LogJoin.Proof
public import SigmaModel.Proofs.Exp.LogSmooth.Proof
public import SigmaModel.Proofs.Tools.JetLe.Algebra
public import SigmaModel.Proofs.Exp.LogTuples.Envelope

/-! Uniform bounds for the smooth and cover summands retained at L7073–L7092. -/

public section

namespace SigmaModel.CountRawKept

open Bg.Polymer

/-- The absolute tuple envelopes at order eight, with total anchored budget one,
and smoothness of each base selection. -/
@[expose] def SelectionSmoothBounds {n : ℕ} {G Λ : Type} [AddCommGroup G]
    (T : Periods G) (u : ℝ) (S : Selections ℂ n G Λ) : Prop :=
  0 < u ∧ S.IsLocal T u ∧
  (∀ C, S.IsBase C → ∀ q, (∀ e ∈ S.graph T C, ‖T.diff q e‖ < 4 * u) →
    ∀ m (A : Fin m → G → Skew n),
      ContDiffAt ℝ 7 (fun z => S.weight C (rotateSpins A z q)) 0) ∧
  ∀ (sel : Tuple (Finset Λ) → Prop) o P E c,
    T.JetLe 7 u o E (S.smoothSummand T sel o P E c) 1

/-- The selection bounds of a regular step. -/
@[expose] def SmoothBounds {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn ℂ n G G') : Prop := SelectionSmoothBounds X.T' X.u' X.selections

/-- The abstract tuple bounds specialize to every regular count step. -/
theorem smoothBounds_frame (hS : LargeStep.Stmt) (hL : SelectionsLocal.Stmt)
    (hB : SelectionBound.Stmt) :
    CountContinuityFrame fun {n} {_ _} _ T V Cl φ L H P Dlog W Kc C₀ =>
      3 ≤ n ∧ 2 ≤ L ∧ 1 < H ∧
      CountDepthDomain n φ L H C₀ fun j U U' w _ =>
        ∀ i, 0 < i → let s : StepScales n := ⟨L, H, P, Dlog, i + j⟩
        ∀ b, s.InRange i b → ∀ a : CountRemainder n _,
          a.Admitted U turnCodes s i 8 64 2 w →
          ∀ F : CountTower, F = T ∨ F = V →
          let X := F.stepData Cl s i b W Kc
          SmoothBounds (X.onPlane a.bulk) ∧ SmoothBounds (X.onTorus U U' a.smooth a.cover) := by
  apply CountRawTail.frame_of_steps SmoothBounds
  intro n Cl hn hCl
  have h := CountRawTail.logEstimate_uniform hn hCl (s := 0) le_rfl 8 hS hL hB
    (LogTupleBounds.proof 0 le_rfl)
  refine Uniformly.mono (by omega : 2 ≤ n) h ?_
  intro m K X₀ hN hK h G G' _ _ X δ κ hX hreg
  obtain ⟨hu, hl, ⟨a, ha⟩, B, hB, W, hw, hj, hsum, _, _⟩ :=
    h ℂ G G' X 8 δ κ hX hreg rfl
  refine ⟨hu, hl, ?_, ?_⟩
  · intro C hC q hq m A
    exact (ha.smooth C hC q hq m A).of_le (by norm_num)
  · intro sel o P E c
    have hW : W o c ≤ 1 := by
      have hh := hsum o {c}
      simp only [Finset.sum_singleton, zero_mul, Real.exp_zero, one_mul] at hh
      exact (le_mul_of_one_le_left (hw o c) (one_le_pow₀ (by norm_num))).trans (hh.trans hB)
    exact Tools.jetLe_mono (Tools.jetLe_mono_order (hj sel o P E c) (by omega) hu.le) hW

/-- The full smooth list is bounded at every key by the absolute log budget. -/
theorem full_smooth_frame (hS : LargeStep.Stmt) (hL : SelectionsLocal.Stmt)
    (hB : SelectionBound.Stmt) :
    CountContinuityFrame fun {n} {_ _} _ T V Cl φ L H P Dlog W Kc C₀ =>
      3 ≤ n ∧ 2 ≤ L ∧ 1 < H ∧
      CountDepthDomain n φ L H C₀ fun j U U' w _ =>
        ∀ i, 0 < i → let s : StepScales n := ⟨L, H, P, Dlog, i + j⟩
        ∀ b, s.InRange i b → ∀ a : CountRemainder n _,
          a.Admitted U turnCodes s i 8 64 2 w →
          ∀ F : CountTower, F = T ∨ F = V →
          let X := F.stepData Cl s i b W Kc
          (∀ o P E, Periods.plane.JetLe 7 X.u' o E ((X.onPlane a.bulk).smoothOut o P E) 1) ∧
          (∀ o P E, U'.JetLe 7 X.u' o E
            ((X.onTorus U U' a.smooth a.cover).smoothOut o P E) 1) := by
  apply CountRawTail.frame_of_steps (fun X => ∀ o P E,
    X.T'.JetLe 7 X.u' o E (X.smoothOut o P E) 1)
  intro n Cl hn hCl
  have h := CountRawTail.logEstimate_uniform hn hCl (s := 0) le_rfl 8 hS hL hB
    (LogSmoothBounds.proof 0 le_rfl)
  refine Uniformly.mono (by omega : 2 ≤ n) h ?_
  intro m K X₀ hN hK h G G' _ _ X δ κ hX hreg o P E
  obtain ⟨hu, hl, ⟨a, ha⟩, B, hB, hreg'⟩ := h ℂ G G' X 8 δ κ hX hreg rfl
  have hr := hreg' (fun _ => True) 1 one_pos (by simp)
  obtain ⟨N, hN, hsum⟩ := hr.bound
  have hb := hsum o {(P, E)}
  simp only [Finset.sum_singleton, zero_mul, Real.exp_zero, one_mul, div_one] at hb
  exact Tools.jetLe_mono (Tools.jetLe_mono_order (hN o P E) (by omega) hu.le) (hb.trans hB)

private theorem ursell_single (G : SimpleGraph (Fin 1)) : ursell G = 1 := by
  classical
  have hG : G = ⊥ := by
    apply SimpleGraph.ext
    funext a b
    rw [Fin.eq_zero a, Fin.eq_zero b]
    simp
  subst G
  simp [ursell, SimpleGraph.edgeFinset, Fin.eq_zero, Relation.ReflTransGen.refl]

/-- A singleton tuple's coefficient is its selection weight multiplied by its anchor.
One of the anchors has weight at least the reciprocal of the support size. -/
theorem singleton_weight_jet {n : ℕ} {G Λ : Type} [AddCommGroup G]
    {T : Periods G} {u : ℝ} {S : Selections ℂ n G Λ}
    (h : SelectionSmoothBounds T u S) {C : Finset Λ} (hC : S.IsBase C) :
    ∃ o ∈ S.support C, T.JetLe 7 u o (S.graph T C) (S.weight C) (S.support C).card := by
  classical
  let c : Tuple (Finset (Λ)) := ⟨0, fun _ => C⟩
  have hP : S.tupleSupp c = S.support C := by
    simp [Selections.tupleSupp, tupleSupport, c, Fin.eq_zero]
  have hE : S.tupleGraphOf T c = S.graph T C := by
    simp [Selections.tupleGraphOf, c, Fin.eq_zero]
  have hanc (o : G) : S.tupleAnchor c o = (∑ l ∈ C, S.anchor l o) / C.card := by
    simp [Selections.tupleAnchor, c, Fin.eq_zero]
  have hcn : C.Nonempty := by
    obtain ⟨⟨l, hl⟩⟩ := hC.1.nonempty
    exact ⟨l, hl⟩
  have hcc : (0 : ℝ) < C.card := by exact_mod_cast hcn.card_pos
  have hsum : ∑ o ∈ S.support C, S.tupleAnchor c o = 1 := by
    simp only [hanc, ← Finset.sum_div]
    rw [Finset.sum_comm]
    have heq (l : Λ) (hl : l ∈ C) :
        ∑ o ∈ S.support C, S.anchor l o = 1 := by
      rw [← (h.2.1.anchor_sum l)]
      symm
      apply Finset.sum_subset
      · exact fun x hx => Finset.mem_biUnion.mpr ⟨l, hl, hx⟩
      · intro x hx hx'
        exact not_ne_iff.mp (mt (h.2.1.anchor_mem l x) hx')
    rw [Finset.sum_congr rfl heq]
    simp [hcc.ne']
  have hpn : (S.support C).Nonempty := ExpLogTuples.base_support_nonempty h.2.1 hC
  have hpc : (0 : ℝ) < (S.support C).card := by exact_mod_cast hpn.card_pos
  have hex : ∃ o ∈ S.support C, ((S.support C).card : ℝ)⁻¹ ≤ S.tupleAnchor c o := by
    by_contra! hn
    have hlt := Finset.sum_lt_sum_of_nonempty hpn (fun o ho => hn o ho)
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpc.ne'] at hlt
    exact (lt_irrefl 1) hlt
  obtain ⟨o, ho, hA⟩ := hex
  have hApos : 0 < S.tupleAnchor c o := (inv_pos.2 hpc).trans_le hA
  have hj := h.2.2.2 (fun _ => True) o (S.support C) (S.graph T C) c
  have hF : S.smoothSummand T (fun _ => True) o (S.support C) (S.graph T C) c =
      fun q => (S.tupleAnchor c o : ℂ) * S.weight C q := by
    funext q
    have hc' : S.IsBase C := hC
    simp [Selections.smoothSummand, hP, hE, Selections.tupleWeight, c, hc',
      factorialWeight, ursell_single, Fin.eq_zero]
  change T.JetLe 7 u o (S.graph T C) _ 1 at hj
  rw [hF] at hj
  have hs q hq m A := h.2.2.1 C hC q hq m A
  have hj' := Tools.jetLe_const_mul ((S.tupleAnchor c o : ℂ)⁻¹) hj
    (fun q hq m A => contDiffAt_const.mul (hs q hq m A))
  have hfun : (fun q => (S.tupleAnchor c o : ℂ)⁻¹ *
      ((S.tupleAnchor c o : ℂ) * S.weight C q)) = S.weight C := by
    funext q
    rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hApos.ne'), one_mul]
  rw [hfun] at hj'
  refine ⟨o, ho, Tools.jetLe_mono hj' ?_⟩
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hApos, mul_one]
  exact (inv_le_comm₀ hApos hpc).2 (by simpa using hA)

/-- The individual marked-member value is bounded by the absolute join budget,
using its singleton join. -/
@[expose] def MemberBounds {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn ℂ n G G') : Prop :=
  0 < X.u' ∧ X.selections.IsLocal X.T' X.u' ∧
    ∀ C, X.selections.IsMember C → ∀ q, ‖X.selections.member X.T' X.u' C q‖ ≤ 1

theorem memberBounds_frame (hS : LargeStep.Stmt) (hL : SelectionsLocal.Stmt)
    (hB : SelectionBound.Stmt) :
    CountContinuityFrame fun {n} {_ _} _ T V Cl φ L H P Dlog W Kc C₀ =>
      3 ≤ n ∧ 2 ≤ L ∧ 1 < H ∧
      CountDepthDomain n φ L H C₀ fun j U U' w _ =>
        ∀ i, 0 < i → let s : StepScales n := ⟨L, H, P, Dlog, i + j⟩
        ∀ b, s.InRange i b → ∀ a : CountRemainder n _,
          a.Admitted U turnCodes s i 8 64 2 w →
          ∀ F : CountTower, F = T ∨ F = V →
          let X := F.stepData Cl s i b W Kc
          MemberBounds (X.onPlane a.bulk) ∧ MemberBounds (X.onTorus U U' a.smooth a.cover) := by
  apply CountRawTail.frame_of_steps MemberBounds
  intro n Cl hn hCl
  have h := CountRawTail.logEstimate_uniform hn hCl (s := 0) le_rfl 8 hS hL hB
    (LogJoinBounds.proof 0 le_rfl)
  refine Uniformly.mono (by omega : 2 ≤ n) h ?_
  intro m K X₀ hN hK h G G' _ _ X δ κ hX hreg
  obtain ⟨hu, hl, ⟨a, ha⟩, B, hB, N, hn, hval, hsite, _⟩ :=
    h ℂ G G' X 8 δ κ hX hreg rfl
  refine ⟨hu, hl, ?_⟩
  intro C hC q
  classical
  let S := X.selections
  let D : Finset (Selections.CorrKey G' ⊕ Finset (StepLabel G G')) := {Sum.inr C}
  have hjoin : S.IsJoined D := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (overlapGraph S.joinSupp |>.induce (↑({Sum.inr C} :
          Finset (Selections.CorrKey G' ⊕ Finset (StepLabel G G'))) : Set _)).Connected
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨⟨Sum.inr C, by simp⟩, fun b => ?_⟩
      have he : b = ⟨Sum.inr C, by simp⟩ := by
        apply Subtype.ext
        exact Finset.mem_singleton.mp b.property
      rw [he]
    · simp [D, pairwiseDisjoint]
    · simpa [D] using hC
    · simp [D]
  have hu' : supportUnion S.joinSupp D = S.support C := by
    simp [D, supportUnion, Selections.joinSupp]
  have hJ : D.toRight.biUnion S.outsOf = S.outsOf C := by
    rw [show D.toRight = {C} by ext x; simp [D], Finset.singleton_biUnion]
  obtain ⟨l, hl'⟩ := hC.1.nonempty
  obtain ⟨o, ho⟩ := hl.supp_nonempty l
  have ho' : o ∈ supportUnion S.joinSupp D := by
    rw [hu']
    exact Finset.mem_biUnion.mpr ⟨l, hl', ho⟩
  have hb := hsite o {D} (by intro E hE; rwa [Finset.mem_singleton.mp hE])
  simp only [Finset.sum_singleton, zero_mul, Real.exp_zero, one_mul] at hb
  have hND : N D ≤ 1 :=
    (le_mul_of_one_le_left (hn D) (one_le_pow₀ (by norm_num))).trans (hb.trans hB)
  have hz := (hval (S.support C) (S.outsOf C) D q).trans hND
  have he : S.coverSummand X.T' X.u' (S.support C) (S.outsOf C) D q =
      S.member X.T' X.u' C q := by
    unfold Selections.coverSummand
    rw [ite_eq_left (show S.IsJoined D ∧ supportUnion S.joinSupp D = S.support C ∧
      D.toRight.biUnion S.outsOf = S.outsOf C from ⟨hjoin, hu', hJ⟩)]
    simp [D]
  rwa [he] at hz

end SigmaModel.CountRawKept

