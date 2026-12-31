module

public import SigmaModel.Proofs.Pin.Patch.Range
public import SigmaModel.Proofs.Lift.OneSmooth.Cutoff

/-! PinPatchTensor, L4519–L4526: smooth cutoff for the common patch. -/

public section

namespace SigmaModel.PinPatch

open scoped Topology
open Filter LiftOneSmoothProof

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L) (X : TorusChain) (i : ℕ)

local notation "s" => Real.log D.strength

omit [NeZero L] in
def testedOn (P : Finset (X.Grp (i + 1))) : Chords X i → Prop :=
  let T := X.liftBlockSites D.grid i P
  fun
  | .inl e => e.1 ∈ T ∧ (X.per i).tip e ∈ T
  | .inr (.inl e) => e.1 ∈ P ∧ (X.per (i + 1)).tip e ∈ P
  | .inr (.inr y) => y ∈ T

omit [NeZero L] in
def chordEnds : Chords X i → Sites X i × Sites X i
  | .inl e => (Sum.inl ((X.per i).tip e), Sum.inl e.1)
  | .inr (.inl e) => (Sum.inr ((X.per (i + 1)).tip e), Sum.inr e.1)
  | .inr (.inr y) => (Sum.inl y, Sum.inr ((X.per i).blockOf D.grid (X.per (i + 1)) y))

omit [NeZero L] in
def chordScale : Chords X i → ℝ
  | .inr (.inl _) => D.nextStrength
  | _ => D.strength

omit [NeZero L] in
def factor (e : Chords X i) (u : Sites X i → Amb n) : ℝ :=
  let a := chordEnds D X i e
  Bg.descendingCutoff (s ^ 2) ((2 * s) ^ 2)
    (chordScale D X i e * ‖u a.1 - u a.2‖ ^ 2)

omit [NeZero L] in
theorem factor_smooth (e : Chords X i) : ContDiff ℝ (⊤ : ENat) (factor D X i e) := by
  unfold factor Bg.descendingCutoff
  have h : ContDiff ℝ (⊤ : ENat)
      (fun u : Sites X i → Amb n => ‖u (chordEnds D X i e).1 -
        u (chordEnds D X i e).2‖ ^ 2) :=
    ((contDiff_apply ℝ _ _).sub (contDiff_apply ℝ _ _)).norm_sq ℝ
  fun_prop

open Classical in
def ambientCutoff (x y : X.Grp i) (u : Sites X i → Amb n) : ℝ :=
  ∏ e ∈ Finset.univ.filter (testedOn D X i (blocks D X i x y)), factor D X i e u

omit [NeZero L] in
theorem cutoff_smooth (x y : X.Grp i) :
    ContDiff ℝ (⊤ : ENat) (ambientCutoff D X i x y) := by
  classical
  unfold ambientCutoff
  exact contDiff_prod (fun e _ => factor_smooth D X i e)

omit [NeZero L] in
theorem cutoff_trace (hb : 0 ≤ D.strength) (hb' : 0 ≤ D.nextStrength)
    (x y : X.Grp i) (q : Config (Sites X i) n) :
    ambientCutoff D X i x y (Bg.ambientConfig q) =
      D.pinCutoff X i x y (s ^ 20) s (2 * s) (q ∘ Sum.inl) (q ∘ Sum.inr) := by
  classical
  unfold ambientCutoff LiftStepData.pinCutoff
  rw [Finset.prod_filter]
  change (∏ e, _) = ∏ e, Bg.descendingCutoff _ _
    (X.liftPatchChords D.grid D.strength D.nextStrength i
      (blocks D X i x y) (q ∘ Sum.inl) (q ∘ Sum.inr) e ^ 2)
  apply Finset.prod_congr rfl
  intro e _
  have hzero : Bg.descendingCutoff (s ^ 2) ((2 * s) ^ 2) 0 = 1 := by
    unfold Bg.descendingCutoff
    rw [Real.smoothTransition.zero_of_nonpos]
    · norm_num
    · apply div_nonpos_of_nonpos_of_nonneg <;> nlinarith
  rcases e with e | e | z <;>
    simp only [testedOn, TorusChain.liftPatchChords] <;> split_ifs with h <;>
    simp only [h, ite_true, ite_false, zero_pow (by decide : 2 ≠ 0),
      factor, chordEnds, PinPatch.chordScale, TorusChain.liftFineChord,
      TorusChain.liftParentChord, Periods.diff, Bg.ambientConfig, Function.comp_apply,
      mul_pow, Real.sq_sqrt hb, Real.sq_sqrt hb'] <;>
    simp [show Bg.descendingCutoff (s ^ 2) (2 ^ 2 * s ^ 2) 0 = 1 by
      simpa only [mul_pow] using hzero]

omit [NeZero L] in
theorem cutoff_zero_of_chord (hs : 0 < s) (x y : X.Grp i)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (e : Chords X i)
    (he : 2 * s ≤ X.liftPatchChords D.grid D.strength D.nextStrength i
      (blocks D X i x y) q V e) :
    D.pinCutoff X i x y (s ^ 20) s (2 * s) q V = 0 := by
  classical
  obtain ⟨_, _, hcut⟩ := Bg.RescaledCutoff.proof 0
  obtain ⟨_, _, _, hz, _⟩ := hcut (s ^ 2) ((2 * s) ^ 2) (by nlinarith)
  unfold LiftStepData.pinCutoff
  apply Finset.prod_eq_zero (Finset.mem_univ e)
  exact hz _ (pow_le_pow_left₀ (by positivity) he 2)

omit [NeZero L] in
theorem cutoff_window (hs : 0 < s) (x y : X.Grp i)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hχ : D.pinCutoff X i x y (s ^ 20) s (2 * s) q V ≠ 0) :
    ∀ e, X.liftPatchChords D.grid D.strength D.nextStrength i
      (blocks D X i x y) q V e ≤ 2 * s := by
  intro e
  by_contra! he
  exact hχ (cutoff_zero_of_chord D X i hs x y q V e he.le)

omit [NeZero L] in
theorem cutoff_off_window (hs : 0 < s) (x y : X.Grp i) (q : Config (Sites X i) n)
    (h : ¬ ∀ e, X.liftPatchChords D.grid D.strength D.nextStrength i
      (blocks D X i x y) (q ∘ Sum.inl) (q ∘ Sum.inr) e ≤ 2 * s) :
    ∀ᶠ v in 𝓝 q, D.pinCutoff X i x y (s ^ 20) s (2 * s)
      (v ∘ Sum.inl) (v ∘ Sum.inr) = 0 := by
  obtain ⟨e, he⟩ := not_forall.mp h
  let f := fun v : Config (Sites X i) n =>
    X.liftPatchChords D.grid D.strength D.nextStrength i (blocks D X i x y)
      (v ∘ Sum.inl) (v ∘ Sum.inr) e
  have hp : Continuous (fun v : Config (Sites X i) n =>
      (v ∘ Sum.inl, v ∘ Sum.inr)) :=
    (continuous_pi fun j => continuous_apply (Sum.inl j)).prodMk
      (continuous_pi fun j => continuous_apply (Sum.inr j))
  have hf₀ := LiftChordProof.patchChord_continuous X (n := n) D.grid D.strength
    D.nextStrength i (blocks D X i x y) e
  have hf₁ := hf₀.comp hp
  have hf : Continuous f := hf₁
  have he' : 2 * s < f q := not_le.mp he
  have hv : ∀ᶠ v in 𝓝 q, 2 * s < f v :=
    hf.continuousAt.eventually (lt_mem_nhds he')
  filter_upwards [hv] with v hv
  exact cutoff_zero_of_chord D X i hs x y _ _ e hv.le

end

end SigmaModel.PinPatch
