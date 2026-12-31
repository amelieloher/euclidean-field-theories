module

public import SigmaModel.Statements.Hist.DataFacts
public import SigmaModel.Proofs.Hist.Smooth.Jacobian
public import SigmaModel.Proofs.Moves.Closed.CompactMarkJacobian
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# x.hist.stepdata/smooth: `HistoryRuleSmooth` (P2:L1510–1512, L1714–1724, L1760)

Fixed volume smoothness and dominated jets of bounded blockwise rules. The pass, fail and
cutoff factors and the maps are read from the bounds on the rules. A map changes only the
sites of the blocks of its moving set, at most `B²` of them, so the jets of the inverse area
Jacobian are bounded uniformly in the volume. The fixed volume bounds of the pass factor in
all orders follow from the compactness of the unit configurations.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryRuleSmooth

variable {Z : Type} [Fintype Z] {n : ℕ} (F : Config Z n → Config Z n)

private theorem extension_apply (z : Z) :
    (normalizedExtension fun q => (F q z : Amb n)) =
      fun v => normalizedExtension (fun q x => (F q x : Amb n)) v z := by
  funext v
  unfold normalizedExtension
  split_ifs <;> rfl

private theorem contDiffOn_component
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension fun q x => (F q x : Amb n))
      (ambientChart (Set.univ : Set (Config Z n)))) (z : Z) :
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension fun q => (F q z : Amb n))
      (ambientChart (Set.univ : Set (Config Z n))) := by
  rw [extension_apply]
  exact contDiffOn_pi.1 hF z

private theorem norm_component_le
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension fun q x => (F q x : Amb n))
      (ambientChart (Set.univ : Set (Config Z n)))) (z : Z) (q : Config Z n) (m : ℕ) {D : ℝ}
    (h : ‖iteratedFDeriv ℝ m (normalizedExtension fun q x => (F q x : Amb n))
      (fun x => (q x : Amb n))‖ ≤ D) :
    ‖iteratedFDeriv ℝ m (normalizedExtension fun q => (F q z : Amb n))
      (fun x => (q x : Amb n))‖ ≤ D := by
  have ho : IsOpen (ambientChart (Set.univ : Set (Config Z n))) := isOpen_chart
  have hat := hF.contDiffAt (ho.mem_nhds (ambient_mem_chart q))
  rw [extension_apply]
  refine ((ContinuousLinearMap.proj z : (Z → Amb n) →L[ℝ] Amb n).norm_iteratedFDeriv_comp_left
    hat (WithTop.coe_le_coe.2 le_top)).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_proj_le z)).trans h

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R : ℕ} [NeZero R] (d : StepData X Y (Site R R) J n)

/-- The sites of the blocks of the moving set. -/
private def moved (j : J) : Finset (X ⊕ Y) :=
  Finset.univ.filter fun z => d.blockOf z ∈ (d.rules j).moving

omit [Fintype J] [LinearOrder J] [NeZero R] in
private theorem card_moved_le {B : ℝ} (hB : 0 ≤ B)
    (hblock : ∀ x, ((Finset.univ.filter fun z : X ⊕ Y => d.blockOf z = x).card : ℝ) ≤ B)
    (j : J) (hmov : ((d.rules j).moving.card : ℝ) ≤ B) : (moved d j).card ≤ ⌈B * B⌉₊ := by
  have h1 : moved d j ⊆ (d.rules j).moving.biUnion fun x =>
      Finset.univ.filter fun z : X ⊕ Y => d.blockOf z = x := fun z hz => by
    simpa [moved] using hz
  have h2 : ((moved d j).card : ℝ) ≤ B * B := by
    refine le_trans (Nat.cast_le.2 ((Finset.card_le_card h1).trans Finset.card_biUnion_le)) ?_
    rw [Nat.cast_sum]
    refine (Finset.sum_le_sum fun x _ => hblock x).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hmov hB
  exact_mod_cast h2.trans (Nat.le_ceil _)

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] [NeZero R] in
private theorem symm_fixed (j : J) (hloc : (d.rules j).Local) (mark : (d.rules j).Mark)
    (q : Config (X ⊕ Y) n) (z : X ⊕ Y) (hz : z ∉ moved d j) :
    stateMap ((d.rules j).map mark).symm q z = q z := by
  have hz' : d.blockOf z ∉ (d.rules j).moving := fun h => hz (by simpa [moved] using h)
  have h := (d.rules j).map mark |>.apply_symm_apply (splitState q)
  rcases z with x | y
  · have h1 := hloc.2.1 (((d.rules j).map mark).symm (splitState q)) mark x hz'
    rw [h] at h1
    exact h1.symm
  · have h1 := hloc.2.2.1 (((d.rules j).map mark).symm (splitState q)) mark y hz'
    rw [h] at h1
    exact h1.symm

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] [NeZero R] in
private theorem invJac_splitState (j : J) (mark : (d.rules j).Mark) :
    d.invJac j mark ∘ splitState = areaJac (stateMap ((d.rules j).map mark).symm) := by
  funext q
  have h : joinState (splitState q) = q := by
    funext z
    cases z <;> rfl
  exact congrArg (areaJac (stateMap ((d.rules j).map mark).symm)) h

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] [NeZero R] in
private theorem areaJac_symm_pos {B : ℝ} (hB : 1 ≤ B) (j : J) (hs : (d.rules j).SmoothMaps B)
    (mark : (d.rules j).Mark) (q : Config (X ⊕ Y) n) :
    0 < areaJac (stateMap ((d.rules j).map mark).symm) q :=
  (inv_pos.2 (by linarith)).trans_le ((hs.1 mark).2.2 q).2.2.1

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] [NeZero R] in
private theorem measurable_invJac (hn : 3 ≤ n) {B : ℝ} (j : J)
    (hnorm : (d.rules j).Normalized) (hs : (d.rules j).SmoothMaps B) :
    Measurable fun z : (d.rules j).Mark × State X Y n => d.invJac j z.1 z.2 := by
  have hsplit : Measurable (splitState : Config (X ⊕ Y) n → State X Y n) :=
    Measurable.prodMk (measurable_pi_iff.2 fun x => measurable_pi_apply (Sum.inl x))
      (measurable_pi_iff.2 fun y => measurable_pi_apply (Sum.inr y))
  have hjoin : Measurable (joinState : State X Y n → Config (X ⊕ Y) n) := by
    refine measurable_pi_iff.2 fun z => ?_
    cases z with
    | inl x => exact (measurable_pi_apply x).comp measurable_fst
    | inr y => exact (measurable_pi_apply y).comp measurable_snd
  obtain ⟨F, hF⟩ : ∃ F : (d.rules j).Mark → Config (X ⊕ Y) n → Config (X ⊕ Y) n,
      F = fun mark => stateMap ((d.rules j).map mark).symm := ⟨_, rfl⟩
  have hm : Measurable fun z : (d.rules j).Mark × Config (X ⊕ Y) n => F z.1 z.2 := by
    have hsymm := hnorm.2.2.2.2.2.1
    have h := hjoin.comp (hsymm.comp (measurable_fst.prodMk (hsplit.comp
      (measurable_snd (α := (d.rules j).Mark) (β := Config (X ⊕ Y) n)))))
    rw [hF]
    exact h
  have hsm : ∀ mark, ContDiffOn ℝ 1 (radialMap (F mark)) (ambientChart Set.univ) := by
    intro mark
    rw [hF]
    exact (contDiffOn_radial _ (hs.1 mark).2.1.1).of_le (by exact_mod_cast le_top)
  have h := CompactMarkJacobian.proof (X ⊕ Y) (d.rules j).Mark n hn F hm hsm
  have e : (fun z : (d.rules j).Mark × State X Y n => d.invJac j z.1 z.2) =
      fun z => areaJac (F z.1) (joinState z.2) := by
    funext z
    unfold StepData.invJac
    rw [hF]
  rw [e]
  exact h.comp (measurable_fst.prodMk (hjoin.comp
    (measurable_snd (α := (d.rules j).Mark) (β := State X Y n))))

end SigmaModel.HistoryRuleSmooth

namespace SigmaModel

open HistoryRuleSmooth

/-- x.hist.stepdata/smooth, P2:L1510–1512, L1714–1724, L1760. -/
theorem HistoryRuleSmooth.proof : HistoryRuleSmooth.Stmt := by
  intro n hn B hB
  set N : ℕ := ⌈B * B⌉₊ with hN
  have hΦ := fun m => exists_areaJac_jet_bound n m N B
  choose Φ hΦ using hΦ
  set C : ℝ := B + ∑ m ∈ Finset.range 10, |Φ m| with hC
  have hsum : 0 ≤ ∑ m ∈ Finset.range 10, |Φ m| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hBC : B ≤ C := le_add_of_nonneg_right hsum
  have hC1 : 1 ≤ C := hB.trans hBC
  have hΦC : ∀ m ≤ 9, Φ m ≤ C := by
    intro m hm
    have h : |Φ m| ≤ ∑ m ∈ Finset.range 10, |Φ m| :=
      Finset.single_le_sum (f := fun m => |Φ m|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega))
    have h' := le_abs_self (Φ m)
    linarith
  refine ⟨C, ⌈B⌉₊, hC1, ?_⟩
  intro R _ _ X Y J _ _ _ _ _ _ d hb hrules hblock hcut hcutq hcutall
  have hpow : d.b ^ B ≤ d.b ^ ⌈B⌉₊ := by
    rw [← Real.rpow_natCast d.b ⌈B⌉₊]
    exact Real.rpow_le_rpow_of_exponent_le hb (Nat.le_ceil B)
  have hpow1 : 1 ≤ d.b ^ ⌈B⌉₊ := one_le_pow₀ hb
  have hBb : B * d.b ^ B ≤ C * d.b ^ ⌈B⌉₊ :=
    mul_le_mul hBC hpow (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hBb' : B ≤ C * d.b ^ ⌈B⌉₊ := hBC.trans (le_mul_of_one_le_right (by linarith) hpow1)
  have hcard : ∀ j, (moved d j).card ≤ N := fun j =>
    card_moved_le d (by linarith) hblock j (hrules j).2.2.2.2
  have hfix : ∀ j mark q, ∀ z ∉ moved d j, stateMap ((d.rules j).map mark).symm q z = q z :=
    fun j mark q z hz => symm_fixed d j (hrules j).2.1 mark q z hz
  have hpos : ∀ j mark q, 0 < areaJac (stateMap ((d.rules j).map mark).symm) q :=
    fun j mark q => areaJac_symm_pos d hB j (hrules j).2.2.1 mark q
  have hfwd : ∀ j mark, smoothBound
      (fun r x => (stateMap ((d.rules j).map mark) r x : Amb n)) 10 B :=
    fun j mark => ((hrules j).2.2.1.1 mark).1
  have hinv : ∀ j mark, smoothBound
      (fun r x => (stateMap ((d.rules j).map mark).symm r x : Amb n)) 10 B :=
    fun j mark => ((hrules j).2.2.1.1 mark).2.1
  have hpass : ∀ j, smoothBound ((d.rules j).pass ∘ splitState) 9 (B * d.b ^ B) :=
    fun j => (hrules j).2.2.2.1.1
  have hfail : ∀ j mark,
      smoothBound (fun r => (d.rules j).fail (splitState r, mark)) 9 (B * d.b ^ B) :=
    fun j mark => (hrules j).2.2.2.1.2.2.1 mark
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j mark
    refine ⟨(hpass j).1, (hfail j mark).1, ?_⟩
    unfold SmoothOn
    rw [invJac_splitState]
    exact contDiffOn_extension_areaJac _ (hinv j mark).1 (moved d j) (hfix j mark) (hpos j mark)
  · exact fun j => measurable_invJac d hn j (hrules j).1 (hrules j).2.2.1
  · rintro j mark z T (rfl | rfl)
    · exact contDiffOn_component (stateMap ((d.rules j).map mark)) (hfwd j mark).1 z
    · exact contDiffOn_component (stateMap ((d.rules j).map mark).symm) (hinv j mark).1 z
  · intro m I v r h1 h9 hv
    refine ⟨fun z => (hcutq m I v r h1 h9 hv z).trans hBb', fun j mark => ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · exact (norm_jet_le _ _ I v hv ((hpass j).2 (joinState r) m h9)).trans hBb
    · exact (norm_jet_le _ _ I v hv ((hfail j mark).2 (joinState r) m h9)).trans hBb
    · unfold jointJet
      rw [invJac_splitState, ← Real.norm_eq_abs]
      have h := hΦ m (X ⊕ Y) _ (moved d j) (hcard j) (hfix j mark) (hpos j mark) (hinv j mark).1
        (fun q k hk => (hinv j mark).2 q k (by omega)) (joinState r)
      exact (norm_jet_le _ _ I v hv h).trans (hΦC m h9)
  · intro m I v r _ h10 hv j mark z
    refine ⟨?_, ?_⟩
    · have h := norm_component_le (stateMap ((d.rules j).map mark)) (hfwd j mark).1 z
        (joinState r) m ((hfwd j mark).2 (joinState r) m h10)
      exact (norm_jet_le _ _ I v hv h).trans hBC
    · have h := norm_component_le (stateMap ((d.rules j).map mark).symm) (hinv j mark).1 z
        (joinState r) m ((hinv j mark).2 (joinState r) m h10)
      exact (norm_jet_le _ _ I v hv h).trans hBC
  · intro m
    obtain ⟨K₁, hK₁, hcutK⟩ := hcutall m
    have hp := fun j => exists_config_jet_bound (hpass j).1 m
    choose Dp hDp using hp
    have hf := fun j => (hrules j).2.2.2.1.2.2.2 m
    choose Df hDf using hf
    have hm := fun j => (hrules j).2.2.1.2 (m + 1)
    choose Dm hDm using hm
    have hle : ∀ (D : J → ℝ) j, D j ≤ ∑ j, |D j| := fun D j =>
      (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |D j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
    have h0 : ∀ D : J → ℝ, 0 ≤ ∑ j, |D j| := fun D =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    obtain ⟨Ψ, hΨ⟩ := exists_areaJac_jet_bound n m N (∑ j, |Dm j|)
    refine ⟨K₁ + (∑ j, |Dp j|) + (∑ j, |Df j|) + (∑ j, |Dm j|) + |Ψ|, ?_, ?_⟩
    · linarith [h0 Dp, h0 Df, h0 Dm, abs_nonneg Ψ]
    intro I v r hv
    have hΨ0 := abs_nonneg Ψ
    have hΨ1 := le_abs_self Ψ
    have hp0 := h0 Dp
    have hf0 := h0 Df
    have hm0 := h0 Dm
    refine ⟨fun z => (hcutK I v r hv z).trans (by linarith), fun j mark => ?_⟩
    have hmapf := (hDm j mark).1
    have hmapi := (hDm j mark).2
    refine ⟨?_, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
    · refine (norm_jet_le _ _ I v hv (hDp j (joinState r))).trans ?_
      have := hle Dp j
      linarith
    · refine (norm_jet_le _ _ I v hv ((hDf j mark).2 (joinState r) m le_rfl)).trans ?_
      have := hle Df j
      linarith
    · unfold jointJet
      rw [invJac_splitState, ← Real.norm_eq_abs]
      have h := hΨ (X ⊕ Y) _ (moved d j) (hcard j) (hfix j mark) (hpos j mark) (hinv j mark).1
        (fun q k hk => (hmapi.2 q k hk).trans (hle Dm j)) (joinState r)
      refine (norm_jet_le _ _ I v hv h).trans ?_
      linarith
    · refine (norm_jet_le _ _ I v hv (norm_component_le (stateMap ((d.rules j).map mark))
        hmapf.1 z (joinState r) m (hmapf.2 (joinState r) m (by omega)))).trans ?_
      have := hle Dm j
      linarith
    · refine (norm_jet_le _ _ I v hv (norm_component_le (stateMap ((d.rules j).map mark).symm)
        hmapi.1 z (joinState r) m (hmapi.2 (joinState r) m (by omega)))).trans ?_
      have := hle Dm j
      linarith

end SigmaModel
