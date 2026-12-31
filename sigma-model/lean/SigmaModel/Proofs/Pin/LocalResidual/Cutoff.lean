module

public import SigmaModel.Proofs.Pin.LocalResidual.Completion
public import SigmaModel.Proofs.Pin.LocalResidual.Tail
public import SigmaModel.Proofs.Lift.OneSmooth.Cutoff

/-! Polynomial first jets of the two-site cutoff of L4523 and L4563. -/

public section

open scoped Matrix RealInnerProductSpace Topology
namespace SigmaModel.PinLocalResidual

open Bg LiftFlatScore LiftOneSmoothProof LocDerivative Filter

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L) (X : TorusChain) (i : ℕ)

local notation "s" => Real.log D.strength

@[expose] def testedPair (x y : X.Grp i) : Chords X i → Prop :=
  let S := pairBlocks (D := D) x y
  let T := X.liftBlockSites D.grid i S
  fun
  | .inl e => e.1 ∈ T ∧ (X.per i).tip e ∈ T
  | .inr (.inl e) => e.1 ∈ S ∧ (X.per (i+1)).tip e ∈ S
  | .inr (.inr z) => z ∈ T

open Classical in
@[expose] def pairActive (x y : X.Grp i) : Finset (Chords X i) :=
  Finset.univ.filter (testedPair D X i x y)

@[expose] def pairSites : Chords X i → Sites X i × Sites X i
  | .inl e => (Sum.inl ((X.per i).tip e),Sum.inl e.1)
  | .inr (.inl e) => (Sum.inr ((X.per (i+1)).tip e),Sum.inr e.1)
  | .inr (.inr z) => (Sum.inl z,Sum.inr ((X.per i).blockOf D.grid (X.per (i+1)) z))

@[expose] def pairScale : Chords X i → ℝ
  | .inr (.inl _) => D.nextStrength
  | _ => D.strength

@[expose] def pairFactor (e : Chords X i) (u : Sites X i → Amb n) : ℝ :=
  let a := pairSites D X i e
  Bg.descendingCutoff (s^2) ((2*s)^2) (pairScale D X i e * ‖u a.1-u a.2‖^2)

omit [NeZero L] in
theorem pairFactor_smooth (e : Chords X i) :
    ContDiff ℝ (⊤ : ENat) (pairFactor D X i e) := by
  unfold pairFactor Bg.descendingCutoff
  have h : ContDiff ℝ (⊤ : ENat)
      (fun u : Sites X i → Amb n => ‖u (pairSites D X i e).1 -
        u (pairSites D X i e).2‖ ^ 2) :=
    ((contDiff_apply ℝ _ _).sub (contDiff_apply ℝ _ _)).norm_sq ℝ
  fun_prop

@[expose] def pairCutoff (x y : X.Grp i) (u : Sites X i → Amb n) : ℝ :=
  ∏ e ∈ pairActive D X i x y, pairFactor D X i e u

omit [NeZero L] in
theorem pairCutoff_trace (hb : 0 ≤ D.strength) (hb' : 0 ≤ D.nextStrength)
    (x y : X.Grp i) (q : Config (Sites X i) n) :
    pairCutoff D X i x y (ambientConfig q) =
      D.pinCutoff X i x y (s^20) s (2*s) (q ∘ Sum.inl) (q ∘ Sum.inr) := by
  classical
  unfold pairCutoff pairActive LiftStepData.pinCutoff
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro e _
  have hz : Bg.descendingCutoff (s^2) ((2*s)^2) 0 = 1 := by
    unfold Bg.descendingCutoff
    rw [Real.smoothTransition.zero_of_nonpos]
    · norm_num
    · apply div_nonpos_of_nonpos_of_nonneg <;> nlinarith
  rcases e with e | e | z <;>
    simp only [testedPair, TorusChain.liftPatchChords, pairBlocks] <;> split_ifs with h <;>
    simp only [h, ite_true, ite_false, zero_pow (by decide : 2 ≠ 0),
      pairFactor, pairSites, pairScale, TorusChain.liftFineChord,
      TorusChain.liftParentChord, Periods.diff, ambientConfig, Function.comp_apply,
      mul_pow, Real.sq_sqrt hb, Real.sq_sqrt hb'] <;>
    simp [show Bg.descendingCutoff (s^2) (2^2*s^2) 0 = 1 by simpa only [mul_pow] using hz]

omit [NeZero L] in
private theorem pairActive_card {N : ℝ} (_hN : 0 < N) (hs : 1 ≤ s)
    (hcount : ∀ z, let S := X.liftBlocks D.grid i z (s^25)
      ((X.liftBlockSites D.grid i S).card*3+S.card*2:ℝ) ≤ N*s^50)
    (x y : X.Grp i) : ((pairActive D X i x y).card:ℝ) ≤ 2*N*s^50 := by
  classical
  let S := pairBlocks (D := D) x y
  let T := X.liftBlockSites D.grid i S
  let U := (T ×ˢ (Finset.univ : Finset (Fin 2))).disjSum
    ((S ×ˢ (Finset.univ : Finset (Fin 2))).disjSum T)
  have hsub : pairActive D X i x y ⊆ U := by
    intro e he
    have h := (Finset.mem_filter.mp he).2
    rcases e with e | e | z <;>
      simp [testedPair,U,S,T] at h ⊢ <;> tauto
  have hcard := Finset.card_le_card hsub
  simp only [U, Finset.card_disjSum, Finset.card_product,
    Finset.card_univ, Fintype.card_fin] at hcard
  have hS : S ⊆ X.liftBlocks D.grid i x (s^25) ∪ X.liftBlocks D.grid i y (s^25) := by
    intro z hz
    rcases Finset.mem_union.mp hz with hx | hy
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((Finset.mem_filter.mp hx).2).trans (pow_le_pow_right₀ hs (by decide))⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((Finset.mem_filter.mp hy).2).trans (pow_le_pow_right₀ hs (by decide))⟩)
  have hT : T ⊆ X.liftBlockSites D.grid i (X.liftBlocks D.grid i x (s^25)) ∪
      X.liftBlockSites D.grid i (X.liftBlocks D.grid i y (s^25)) := by
    intro z hz
    have hh := Finset.mem_union.mp (hS (Finset.mem_filter.mp hz).2)
    simpa [TorusChain.liftBlockSites] using hh
  have h₁ := (Finset.card_le_card hS).trans (Finset.card_union_le _ _)
  have h₂ := (Finset.card_le_card hT).trans (Finset.card_union_le _ _)
  have h₁' : (S.card:ℝ) ≤ (X.liftBlocks D.grid i x (s^25)).card +
      (X.liftBlocks D.grid i y (s^25)).card := by exact_mod_cast h₁
  have h₂' : (T.card:ℝ) ≤ (X.liftBlockSites D.grid i (X.liftBlocks D.grid i x (s^25))).card +
      (X.liftBlockSites D.grid i (X.liftBlocks D.grid i y (s^25))).card := by exact_mod_cast h₂
  have hh := (Nat.cast_le (α := ℝ)).mpr hcard
  push_cast at hh
  linarith [hcount x,hcount y]

theorem pairCutoff_jets :
    ∃ C : ℝ, 0 < C ∧ ∀ {n L : ℕ} [NeZero L] (D : LiftStepData n L)
      (X : TorusChain) (i : ℕ) (N : ℝ), 0 < N → 1 ≤ (Real.log D.strength) → 1 ≤ D.strength →
      0 ≤ D.nextStrength → D.nextStrength ≤ 2*D.strength →
      (∀ z, let S := X.liftBlocks D.grid i z ((Real.log D.strength)^25)
        ((X.liftBlockSites D.grid i S).card*3+S.card*2:ℝ) ≤ N*(Real.log D.strength)^50) →
      ∀ x y (q : Config (Sites X i) n),
        LiftFlatScore.JetAt 1 (pairCutoff D X i x y) (ambientConfig q)
          ((1+4*N*C)*D.strength^51) := by
  obtain ⟨C,hC,hfactor⟩ := factor_jets 1
  refine ⟨C,zero_lt_one.trans_le hC,?_⟩
  intro n L _ D X i N hN hs hb hb' hratio hcount x y q
  let R := C*(2*D.strength)
  have hfac (e : Chords X i) :
      JetBound 1 (pairFactor D X i e) (ambientConfig q) 1 R := by
    have h₁ : 0 ≤ pairScale D X i e := by
      rcases e with e | e | z <;> simp only [pairScale] <;> linarith
    have h₂ : pairScale D X i e ≤ 2*D.strength := by
      rcases e with e | e | z <;> simp only [pairScale] <;> linarith
    have h := hfactor q (pairSites D X i e).1 (pairSites D X i e).2 (Real.log D.strength) _
      (2*D.strength) hs h₁ h₂ (by linarith)
    rw [pow_one] at h
    exact h
  have hcard := pairActive_card D X i hN hs hcount x y
  obtain ⟨hsm,hj⟩ := Tools.jetBound_finset_prod_at (pairActive D X i x y)
    (fun e _ => (pairFactor_smooth D X i e).contDiffAt.of_le (by simp))
    (fun _ _ => by positivity [show 0 ≤ C from zero_le_one.trans hC])
    (fun e _ => hfac e)
  have hlog : (Real.log D.strength) ≤ D.strength := by
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hb)]
  have hbudget : ((pairActive D X i x y).card:ℝ)*R ≤ 4*N*C*D.strength^51 := calc
    _ ≤ (2*N*(Real.log D.strength)^50)*R := mul_le_mul_of_nonneg_right hcard (by positivity [R])
    _ ≤ (2*N*D.strength^50)*R := by gcongr
    _ = _ := by dsimp [R]; ring
  refine ⟨hsm,fun k hk => ?_⟩
  have hh := hj k hk
  simp only [Finset.prod_const,one_pow,Finset.sum_const,nsmul_eq_mul,one_mul] at hh
  interval_cases k
  · exact hh.trans (by
      simp only [pow_zero]
      exact one_le_mul_of_one_le_of_one_le
        (by linarith [show 0 ≤ 4*N*C by positivity]) (one_le_pow₀ hb))
  · rw [pow_one] at hh
    exact hh.trans (hbudget.trans (by
      rw [add_mul,one_mul]
      linarith [show 0 ≤ D.strength^51 by positivity]))

omit [NeZero L] in
theorem cutoff_zero_of_chord (hs : 0 < s) (x y : X.Grp i)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (e : Chords X i)
    (he : 2*s < X.liftPatchChords D.grid D.strength D.nextStrength i
      (pairBlocks (D := D) x y) q V e) :
    D.pinCutoff X i x y (s^20) s (2*s) q V = 0 := by
  classical
  unfold LiftStepData.pinCutoff
  refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
  unfold Bg.descendingCutoff
  rw [Real.smoothTransition.one_of_one_le]
  · norm_num
  · apply (le_div_iff₀ (by nlinarith : 0 < (2*s)^2-s^2)).mpr
    change _ ≤ X.liftPatchChords D.grid D.strength D.nextStrength i
      (pairBlocks (D := D) x y) q V e ^ 2 - s^2
    nlinarith [pow_lt_pow_left₀ he (by positivity : 0 ≤ 2*s) (by decide : (2:ℕ) ≠ 0)]

omit [NeZero L] in
theorem cutoff_off_eventually (hs : 0 < s) (x y : X.Grp i)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (h : ¬ClosedPatch (D := D) x y q V) :
    ∀ᶠ r in 𝓝 q, D.pinCutoff X i x y (s^20) s (2*s) r V = 0 := by
  classical
  unfold ClosedPatch at h
  push Not at h
  obtain ⟨e,he⟩ := h
  have hc := (LiftChordProof.patchChord_continuous X D.grid D.strength D.nextStrength i
    (pairBlocks (D := D) x y) e).comp
    (continuous_id.prodMk (continuous_const (y := V)))
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds he)] with r hr
  exact cutoff_zero_of_chord D X i hs x y r V e hr

end
end SigmaModel.PinLocalResidual

