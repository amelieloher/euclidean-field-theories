module

public import SigmaModel.Proofs.Tilt.SharedSplit.Fresh
public import SigmaModel.Proofs.Tilt.FreshSeed.Proof

/-!
# `TiltSharedSplit` (P2:L5679–5693) from `TiltRuleLipschitz`

The probability that the two runs split near `A`. A split happens at an attempt which follows
attempts with failures in `A` only; there are at most `C'(1+log b)^P'|A|` such numbers of
attempts. Each attempt reads a fresh seed (`TiltFreshSeed`), and before the first possible
difference both runs made the same attempts, so the densities of the two states differ by at most
a multiple of `b^P` times the initial discrepancy.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Tilt SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel

namespace TiltSharedSplit

variable {g : Grid} {n : ℕ} [LinearOrder g.TestLabel]
  (d : StepData g.X g.Y g.Y g.TestLabel n)

/-- The sum of the chords over the blocks in `D`. -/
private noncomputable def chordSum (D : Finset g.Y) (r r' : State g.X g.Y n) : ℝ :=
  ∑ z ∈ Finset.univ.filter (fun z : g.X ⊕ g.Y => d.blockOf z ∈ D),
    dist (joinState r z) (joinState r' z)

omit [LinearOrder g.TestLabel] in
private theorem chordSum_nonneg (D : Finset g.Y) (r r' : State g.X g.Y n) : 0 ≤ chordSum d D r r' :=
  Finset.sum_nonneg fun _ _ => dist_nonneg

omit [LinearOrder g.TestLabel] in
private theorem chordSum_eq_sum (D : Finset g.Y) (r r' : State g.X g.Y n) :
    chordSum d D r r' = ∑ o ∈ D, chordSum d {o} r r' := by
  unfold chordSum
  rw [← Finset.sum_fiberwise_of_maps_to (g := d.blockOf) (t := D)
    fun z hz => (Finset.mem_filter.mp hz).2]
  refine Finset.sum_congr rfl fun o ho => Finset.sum_congr ?_ fun _ _ => rfl
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ ho, h⟩⟩

omit [LinearOrder g.TestLabel] in
private theorem chordSum_mono {D E : Finset g.Y} (h : D ⊆ E) (r r' : State g.X g.Y n) :
    chordSum d D r r' ≤ chordSum d E r r' := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun _ _ _ => dist_nonneg
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  exact h hz

/-- The discrepancy near `A` is the sum of the chords over the blocks of the patches around
`A`. -/
private theorem ofReal_chordSum (hblock : d.block = g.index) (hobs : d.obsBlock = id)
    (A : Finset g.TestLabel) (r r' : State g.X g.Y n) :
    ENNReal.ofReal (chordSum d (componentPatch d A) r r') = discrepancy d A r r' := by
  have e : chordSum d (componentPatch d A) r r' =
      ∑ x ∈ componentChildren d A, dist (r.1 x) (r'.1 x) +
        ∑ y ∈ componentPatch d A, dist (r.2 y) (r'.2 y) := by
    unfold chordSum
    rw [Finset.sum_filter, Fintype.sum_sum_type, ← Finset.sum_filter, ← Finset.sum_filter]
    refine congrArg₂ (· + ·) (Finset.sum_congr ?_ fun _ _ => rfl)
      (Finset.sum_congr ?_ fun _ _ => rfl)
    · ext x
      simp only [componentChildren, Finset.mem_filter, Finset.mem_univ, true_and,
        StepData.blockOf, Sum.elim_inl, hblock]
    · ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, StepData.blockOf, Sum.elim_inr,
        hobs, id_eq]
  rw [e, ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => dist_nonneg)
      (Finset.sum_nonneg fun _ _ => dist_nonneg),
    ENNReal.ofReal_sum_of_nonneg fun _ _ => dist_nonneg,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => dist_nonneg]
  simp only [discrepancy, edist_dist]

end TiltSharedSplit

open TiltSharedSplit in
/-- **The probability of a split** (P2:L5679–5693), from the Lipschitz bounds of the weights and
of products of moves. -/
theorem TiltSharedSplit.proof_of (hLip : TiltRuleLipschitz.Stmt) : TiltSharedSplit.Stmt := by
  intro n hn C P c₀ cPath K hC hc₀ hcP hK
  obtain ⟨C₁, hC₁, hL⟩ := hLip n hn C P c₀ cPath hC hc₀ hcP
  set M : ℝ := 2 * ((1 + C * C) * (82 * C ^ 3)) with hM
  set C' : ℝ := max M (K * C₁ * C₁) with hC'
  have hC3 : 1 ≤ C ^ 3 := one_le_pow₀ hC
  have hCC : 1 ≤ 1 + C * C := le_add_of_nonneg_right (mul_self_nonneg C)
  have hN1 : (1:ℝ) ≤ 82 * C ^ 3 := by linarith
  have hM1 : 1 ≤ M := by
    have := one_le_mul_of_one_le_of_one_le hCC hN1
    rw [hM]
    linarith
  refine ⟨C', 2 * P, hM1.trans (le_max_left _ _), ?_⟩
  intro g hg _ d hd hs hblock hobs Ω _ ν out differ hsam A hA
  have hν : ∀ j, IsProbabilityMeasure (ν j) := fun j => (hsam j).prob
  have hout : ∀ j, Measurable (out j) := fun j => (hsam j).measurable
  have hdiffer : ∀ j, MeasurableSet (differ j) := fun j => (hsam j).measurableDiffer
  have hagree : ∀ j r r' w, ((r,r'),w) ∉ differ j → out j (r,w) = out j (r',w) :=
    fun j => (hsam j).agree
  have hsupp : ∀ j r w mark, out j (r,w) = Sum.inr mark → 0 < (d.rules j).fail (r,mark) :=
    fun j => (hsam j).support
  refine ⟨measurableSet_splitEvent d out differ hd.normalized hout hdiffer A, fun r hr r' hr' => ?_⟩
  set S := Hist.neighbourhood d.rules A with hS
  have hb : 1 ≤ d.b := hd.positive.2.1
  have hlog : 1 ≤ 1 + Real.log d.b := le_add_of_nonneg_right (Real.log_nonneg hb)
  set N : ℝ := 82 * C ^ 3 * (1 + Real.log d.b) ^ (2 * P) with hN
  set T : ℝ := (1 + C * C) * N * A.card with hT
  have hcard : (1:ℝ) ≤ A.card := by exact_mod_cast Finset.card_pos.mpr hA.1
  have hT1 : 1 ≤ T :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCC
      (one_le_mul_of_one_le_of_one_le hN1 (one_le_pow₀ hlog))) hcard
  have hsw : ∀ (q : State g.X g.Y n) ω k, SupportedWord q (sharedRun d out S ω q k) :=
    fun q ω k => TiltSharedCompare.supportedWord_sharedRun d out S ω hsupp q k
  set D := chordSum d (componentPatch d A) r r' with hD
  set c : ℝ≥0∞ := min 1 (ENNReal.ofReal (K * C₁ * C₁ * d.b ^ P) * discrepancy d A r r') with hc
  -- the probability that the first possible difference is at a given attempt
  have hone : ∀ k, seedLaw ν d.budget
      {ω | Good d out differ S A r r' k ω ∧ differsAt d out differ S ω r r' k} ≤ c := by
    intro k
    refine measure_first_differ_le d out differ S TiltFreshSeed.proof ν hd.normalized hout
      hdiffer hagree A r r' k (fun ω => length_le_budget hd hr _ (hsw r ω k)
        (adm_sharedRun d out S ω r k)) c fun ω hgood j hj => ?_
    have e : sharedRun d out S ω r' k = sharedRun d out S ω r k :=
      (TiltSharedCompare.sharedRun_eq d out differ S ω hagree r r' k hgood.1 k le_rfl).symm
    rw [e]
    set w := sharedRun d out S ω r k with hw
    obtain ⟨hdens, hmove⟩ := hL g.coarse hg.1 g.X g.Y g.TestLabel d hd hs
    have hpatch : (d.rules j).patch ⊆ componentPatch d A :=
      Finset.subset_biUnion_of_mem (fun j => (d.rules j).patch) hj
    have hδ : chordSum d (d.rules j).patch (runState r w) (runState r' w) ≤ C₁ * D := by
      rw [chordSum_eq_sum]
      refine le_trans (Finset.sum_le_sum (g := fun o => C₁ * chordSum d {o} r r')
        fun o _ => hmove r hr w (hsw r ω k) r' o) ?_
      rw [← Finset.mul_sum, ← chordSum_eq_sum]
      exact mul_le_mul_of_nonneg_left (chordSum_mono d hpatch r r') (zero_le_one.trans hC₁)
    have hcoef : 0 ≤ C₁ * d.b ^ P :=
      mul_nonneg (zero_le_one.trans hC₁) (pow_nonneg (zero_le_one.trans hb) _)
    obtain ⟨hpass, hfail⟩ := hdens j (runState r w) (runState r' w)
    have hstable := (hsam j).stable (runState r w) (runState r' w) (C₁ * d.b ^ P * (C₁ * D))
      (hpass.trans (mul_le_mul_of_nonneg_left hδ hcoef))
      (fun mark => (hfail mark).trans (mul_le_mul_of_nonneg_left hδ hcoef))
    have := hν j
    refine le_min prob_le_one (hstable.trans_eq ?_)
    rw [← ofReal_chordSum d hblock hobs, ← hD, ← ENNReal.ofReal_mul (mul_nonneg
      (mul_nonneg (mul_nonneg hK.le (zero_le_one.trans hC₁)) (zero_le_one.trans hC₁))
      (pow_nonneg (zero_le_one.trans hb) _))]
    exact congrArg ENNReal.ofReal (by ring)
  -- a split happens after at most `T` attempts
  have hsub : {ω : Seeds g.TestLabel Ω d.budget | ((r,r'),ω) ∈ splitEvent d out differ A} ⊆
      ⋃ k ∈ Finset.range (⌊T⌋₊ + 1),
        {ω | Good d out differ S A r r' k ω ∧ differsAt d out differ S ω r r' k} := by
    rintro ω ⟨k, h₁, h₂, h₃⟩
    refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), ⟨h₁, h₂⟩, h₃⟩
    have hlen : (sharedRun d out S ω r k).length = k := by
      unfold differsAt at h₃
      dsimp only at h₃
      split at h₃
      · exact h₃.elim
      · next j hj => exact length_sharedRun_of_next d out S ω r k j hj
    refine Nat.le_floor ?_
    have h := length_le_of_failures hd hr A _ (hsw r ω k) (adm_sharedRun d out S ω r k) h₂ N
      (card_neighbours_le_log hd)
    rwa [hlen] at h
  have hsum : seedLaw ν d.budget {ω | ((r,r'),ω) ∈ splitEvent d out differ A} ≤
      ((⌊T⌋₊ + 1 : ℕ) : ℝ≥0∞) * c := by
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun k _ => hone k).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine hsum.trans (mul_le_mul' ?_ (min_le_min_left _ (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal ?_) _)))
  · rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    have hfl : (⌊T⌋₊ : ℝ) ≤ T := Nat.floor_le (zero_le_one.trans hT1)
    have h2 : ((⌊T⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * T := by
      push_cast
      linarith
    have h3 : 2 * T = M * (1 + Real.log d.b) ^ (2 * P) * A.card := by
      rw [hT, hN, hM]
      ring
    rw [h3] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg (zero_le_one.trans hlog) _)) (Nat.cast_nonneg _))
  · exact mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ hb (by omega))
      (pow_nonneg (zero_le_one.trans hb) _) (le_trans (zero_le_one.trans hM1) (le_max_left _ _))

end SigmaModel
