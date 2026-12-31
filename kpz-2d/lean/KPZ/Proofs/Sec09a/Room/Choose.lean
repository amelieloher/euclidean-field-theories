module

public import KPZ.Proofs.Sec09a.Room.Candidates
public import KPZ.Proofs.Sec09a.Room.SelectedValue
import KPZ.Proofs.Sec09a.Room.Geometry
import KPZ.Proofs.Sec09a.SampledInterval.Moments
import KPZ.Proofs.Sec09a.Room.ExpectedSelection
import KPZ.Proofs.Sec09a.Room.SquareTests
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.TwoEnded
import Mathlib.Data.Fintype.Order

/-!
# Exterior-measurable choices at a fixed cut

Select a pattern within a prescribed positive tolerance of the best
candidate and bound its least exterior value
(Step 3 of the proof of Lemma 9.15).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Room

private theorem fixed_oriented_integrable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) (rev : Bool) {a b : ℝ}
    (hab : a + 2 ≤ b) (x y : Plane) :
    Integrable (orientedFree η d v ξ rev a b x y) P := by
  have h (x y : Plane) : Integrable (freeHeight η d v ξ a b x y) P :=
    ((Foundations.twoEndedIntegrable η d v ⊤ hd hv le_top Ω P ξ hξ a b hab x y 1
      ENNReal.one_ne_top).integrable le_rfl).add (integrable_const _)
  cases rev
  · exact h x y
  · exact h y x

private theorem exteriorValue_eq_sides {Ω : Type} [MeasurableSpace Ω]
    (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace ⊤ → Ω → ℝ)
    (N k s t : ℕ) (x y : Plane) (ω : Ω) :
    exteriorValue η d v ξ N k s t x y ω =
      sideScore η d v ξ false 0 (k - t : ℕ) (k - t : ℕ) k x ω +
      sideScore η d v ξ true (k + s + t : ℕ) N (k + s : ℕ) (k + s + t : ℕ) y ω := by
  simp only [exteriorValue, sideScore, orientedFree, Bool.false_eq_true, ite_false, ite_true]
  congr 1
  exact congrArg iSup (funext fun z => add_comm _ _)

private theorem regional_cut_candidates {Ω B : Type} [MeasurableSpace Ω] [Countable B]
    {P : Measure Ω} [IsProbabilityMeasure P] {η : Mollifier} {d v : ℝ}
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    {N k s t : ℕ} (hk : k ∈ levelRun N) (hs : 4 ≤ s) (hst : s ≤ t) (ht : 16 * t ≤ N)
    (point : B → (Plane × Plane) × (Plane × Plane)) :
    ∃ F : B → Ω → ℝ,
      (∀ a, Measurable[noiseSigma ξ (timeSlab k ((k + s : ℕ) : ℝ))ᶜ] (F a)) ∧
      ∀ᵐ ω ∂P, ∀ a, F a ω =
        candidateScore η d v ξ (leftNeighbour k t) (rightNeighbour N k s t) (point a) ω := by
  let l := leftNeighbour k t
  let c := rightNeighbour N k s t
  obtain ⟨hl, hm, _, _⟩ := leftNeighbour_geometry hk hs hst ht
  obtain ⟨hr, hn, _, _⟩ := rightNeighbour_geometry hk hs hst ht
  have hB (a b : ℝ) (hl : b ≤ (k : ℝ) ∨ ((k + s : ℕ) : ℝ) ≤ a) :
      timeSlab (a + 1) (b - 1) ⊆ (timeSlab (k : ℝ) ((k + s : ℕ) : ℝ))ᶜ := by
    rintro z ⟨hz, _⟩ hz'
    rcases hl with h | h
    · linarith only [hz.2, hz'.1.1, h]
    · linarith only [hz.1, hz'.1.2, h]
  exact regional_candidates hξ hd hv l c hl hm hr hn
    (hB l.outerStart l.outerEnd (Or.inl (by
      change ((k - t : ℕ) : ℝ) ≤ k
      exact_mod_cast Nat.sub_le k t)))
    (hB l.start l.stop (Or.inl le_rfl))
    (hB c.outerStart c.outerEnd (Or.inr (by
      change ((k + s : ℕ) : ℝ) ≤ (k + s + t : ℕ)
      exact_mod_cast Nat.le_add_right (k + s) t)))
    (hB c.start c.stop (Or.inr le_rfl)) point

private theorem fixed_candidate_integrable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) (l c : NeighbourCut)
    (hl : l.outerStart + 2 ≤ l.outerEnd) (hm : l.start + 2 ≤ l.stop)
    (hr : c.outerStart + 2 ≤ c.outerEnd) (hn : c.start + 2 ≤ c.stop)
    (p : (Plane × Plane) × (Plane × Plane)) :
    Integrable (candidateScore η d v ξ l c p) P := by
  have ha := fixed_oriented_integrable (η := η) hξ hd hv l.reverse hl 0 p.1.1
  have hb := fixed_oriented_integrable (η := η) hξ hd hv l.reverse hm p.1.1 p.1.2
  have hc := fixed_oriented_integrable (η := η) hξ hd hv c.reverse hr 0 p.2.1
  have hd := fixed_oriented_integrable (η := η) hξ hd hv c.reverse hn p.2.1 p.2.2
  exact (ha.add hb).add (hc.add hd)

/-- At each cut, choose a separated pattern with almost optimal minimum
score. The lower bound is measured against the average shortfall of the
fixed offsets at the sampled square. -/
public theorem choose_at_cut {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (η : Mollifier) {Cw : ℝ} (hCw : 1 ≤ Cw) {d v : ℝ} (hw : TwoSidedWindow Cw d v)
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (hξ : IsRegularWhiteNoise ⊤ ξ P)
    {N k s t n : ℕ} (hk : k ∈ levelRun N) (hs : 4 ≤ s) (hst : s ≤ t) (ht : 16 * t ≤ N)
    (hn : 0 < n) {i₁ i₂ : ℤ} {S ℓ : ℝ} (hS : 2 ≤ S) (hℓ : 1 ≤ ℓ)
    (hrS : (2 : ℝ) ^ i₁ ≤ S / 16) (e : Fin (2 * n) → Plane)
    (he : ∀ i j, i ≠ j → 8 * ℓ * S ≤ ‖e i - e j‖)
    {τ : ℝ} (hτ : 0 < τ) :
    let r := (2 : ℝ) ^ i₁
    let R := (2 : ℝ) ^ i₂
    let hR : 0 ≤ R := le_of_lt (zpow_pos (by norm_num : (0 : ℝ) < 2) i₂)
    let hr : 0 ≤ r := le_of_lt (zpow_pos (by norm_num : (0 : ℝ) < 2) i₁)
    let test (j : ℕ) := (squareTests hR hr j).1
    let S₀ := (timeSlab k ((k + s : ℕ) : ℝ))ᶜ
    ∃ x y : Fin n → Ω → Plane,
      (∀ j, Measurable[noiseSigma ξ S₀] (x j) ∧ Measurable[noiseSigma ξ S₀] (y j)) ∧
      (∀ j ω, ∃ c : Plane, x j ω ∈ closedSquare c (S / 16) ∧
        y j ω ∈ closedSquare c (S / 16)) ∧
      (∀ j j' ω, j ≠ j' → 4 * ℓ * S + 1 < ‖x j ω - x j' ω‖) ∧
      (∀ᵐ ω ∂P, ∀ j,
        BddAbove (range fun z => freeHeight η d v ξ 0 ((k - t : ℕ) : ℝ) 0 z ω +
          freeHeight η d v ξ ((k - t : ℕ) : ℝ) k z (x j ω) ω) ∧
        BddAbove (range fun z => freeHeight η d v ξ ((k + s : ℕ) : ℝ)
          ((k + s + t : ℕ) : ℝ) (y j ω) z ω +
          freeHeight η d v ξ ((k + s + t : ℕ) : ℝ) N z 0 ω)) ∧
      Integrable (fun ω => ⨅ j, exteriorValue η d v ξ N k s t (x j ω) (y j ω) ω) P ∧
      (∀ᵐ p ∂heightSampledLaw η d v P ξ N,
        sampledExteriorValue η d v ξ N k s t p ≤
          (⨅ j, exteriorValue η d v ξ N k s t (x j p.1) (y j p.1) p.1) + τ +
          (∑ i, max (sampledExteriorValue η d v ξ N k s t p -
            idealExterior η d v ξ N k s t i₁ i₂ test (e i) p) 0) / (n : ℝ)) := by
  classical
  intro r R hR hr test S₀
  let l := leftNeighbour k t
  let c := rightNeighbour N k s t
  obtain ⟨hl, hm, _, _⟩ := leftNeighbour_geometry hk hs hst ht
  obtain ⟨hro, hn', _, _⟩ := rightNeighbour_geometry hk hs hst ht
  obtain ⟨V₁, hi₁, h₁⟩ := sideScore_envelope (η := η) hCw hξ hw hl hm
  obtain ⟨V₂, hi₂, h₂⟩ := sideScore_envelope (η := η) hCw hξ hw hro hn'
  let T := SquareIndex × Fin (2 * n) × CandidateEnds
  let point (q : T) := candidatePoints i₁ i₂ test q.1 (e q.2.1) q.2.2
  obtain ⟨F, hF, heF⟩ := regional_cut_candidates (η := η) hξ hw.d_pos hw.v_pos.le hk hs hst ht point
  let Score (a : SquareIndex) (i : Fin (2 * n)) (q : CandidateEnds) (ω : Ω) := F (a, i, q) ω
  let K := AttemptPattern SquareIndex CandidateEnds n
  let : MeasurableSpace K := ⊤
  obtain ⟨I, hIm, hI⟩ : ∃ I : Ω → K, Measurable[noiseSigma ξ S₀] I ∧
      ∀ ω, BddAbove (range (attemptScore (fun a i t => Score a i t ω))) →
        (⨆ q, attemptScore (fun a i t => Score a i t ω) q) - τ <
          attemptScore (fun a i t => Score a i t ω) (I ω) := by
    let : MeasurableSpace Ω := noiseSigma ξ S₀
    exact measurable_attempt_pattern hn Score (fun a i q => hF (a, i, q)) hτ
  let points (q : K) (j : Fin n) := point (q.1, q.2.1 j, q.2.2 j)
  let x (j : Fin n) (ω : Ω) := (points (I ω) j).1.2
  let y (j : Fin n) (ω : Ω) := (points (I ω) j).2.2
  have hB₁ : ∀ᵐ ω ∂P, ∀ x, BddAbove (range fun z =>
      orientedFree η d v ξ false l.outerStart l.outerEnd 0 z ω +
        orientedFree η d v ξ false l.start l.stop z x ω) :=
    h₁.mono fun ω h x => ⟨V₁ ω, forall_mem_range.mpr (h false x)⟩
  have hB₂ : ∀ᵐ ω ∂P, ∀ y, BddAbove (range fun z =>
      orientedFree η d v ξ true c.outerStart c.outerEnd 0 z ω +
        orientedFree η d v ξ true c.start c.stop z y ω) :=
    h₂.mono fun ω h y => ⟨V₂ ω, forall_mem_range.mpr (h true y)⟩
  let V (ω : Ω) : ℝ := ⨅ j, exteriorValue η d v ξ N k s t (x j ω) (y j ω) ω
  have hV : AEStronglyMeasurable V P := by
    have him := hIm.mono (Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise) le_rfl
    have h := selected_sides_measurable hξ hw.d_pos hw.v_pos.le hl hm hro hn' hB₁ hB₂ him
      (fun q j => (points q j).1.2) (fun q j => (points q j).2.2)
    simpa only [V, exteriorValue_eq_sides, l, c, leftNeighbour, rightNeighbour, x, y] using h
  have hgood : ∀ᵐ ω ∂P,
      BddAbove (range (attemptScore (fun a i t => Score a i t ω))) ∧
      (∀ q : T, Score q.1 q.2.1 q.2.2 ω = candidateScore η d v ξ l c (point q) ω) ∧
      (∀ q : T, candidateScore η d v ξ l c (point q) ω ≤ V₁ ω + V₂ ω) ∧
      attemptScore (fun a i t => Score a i t ω) (I ω) ≤ V ω ∧ V ω ≤ V₁ ω + V₂ ω := by
    filter_upwards [h₁, h₂, heF] with ω hl' hr' hω
    have hb (q : T) : candidateScore η d v ξ l c (point q) ω ≤ V₁ ω + V₂ ω :=
      add_le_add (hl' _ _ _) (hr' _ _ _)
    have hBs := selected_sides_bounds (η := η) (ξ := ξ) hn (points (I ω)) ω
      (hl' false) (hr' true)
    have hvEq : V ω = ⨅ j, sideScore η d v ξ false l.outerStart l.outerEnd l.start l.stop (x j ω) ω +
        sideScore η d v ξ true c.outerStart c.outerEnd c.start c.stop (y j ω) ω := by
      simp only [V, exteriorValue_eq_sides, l, c, leftNeighbour, rightNeighbour]
    refine ⟨attemptScore_bddAbove hn _ (fun a i t => (hω (a, i, t)).trans_le (hb (a, i, t))), hω, hb, ?_, hvEq.trans_le hBs.2⟩
    rw [hvEq]
    have heq : attemptScore (fun a i t => Score a i t ω) (I ω) =
        ⨅ j, candidateScore η d v ξ l c (points (I ω) j) ω :=
      congrArg iInf (funext fun j => hω ((I ω).1, (I ω).2.1 j, (I ω).2.2 j))
    exact heq.trans_le hBs.1
  let ref : K := (0, Fin.castLEEmb (by omega), fun _ => (0, 0, 0, 0))
  let W (ω : Ω) : ℝ := - (∑ j, |candidateScore η d v ξ l c (points ref j) ω|) - τ
  have hWi : Integrable W P := by
    have hf (p : (Plane × Plane) × (Plane × Plane)) : Integrable (candidateScore η d v ξ l c p) P :=
      fixed_candidate_integrable hξ.toIsWhiteNoise hw.d_pos hw.v_pos.le l c hl hm hro hn' p
    exact (integrable_finsetSum _ (fun j _ => (hf (points ref j)).abs)).neg.sub (integrable_const τ)
  have hVi : Integrable V P := integrable_between hV hWi (hi₁.add hi₂) (by
    filter_upwards [hgood] with ω ⟨hb, hFeat, _, hIV, hVb⟩
    have hs₀ : -(∑ j, |candidateScore η d v ξ l c (points ref j) ω|) ≤
        attemptScore (fun a i t => Score a i t ω) ref := by
      let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      apply le_ciInf
      intro j
      have heq : Score ref.1 (ref.2.1 j) (ref.2.2 j) ω =
          candidateScore η d v ξ l c (points ref j) ω := hFeat (ref.1, ref.2.1 j, ref.2.2 j)
      change _ ≤ Score ref.1 (ref.2.1 j) (ref.2.2 j) ω
      rw [heq]
      have hs := Finset.single_le_sum (f := fun i => |candidateScore η d v ξ l c (points ref i) ω|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ j)
      linarith only [hs, neg_abs_le (candidateScore η d v ξ l c (points ref j) ω)]
    have hs₁ := hs₀.trans (le_ciSup hb ref)
    exact ⟨by dsimp only [W]; linarith only [hs₁, hI ω hb, hIV], hVb⟩)
  refine ⟨x, y, fun j => ?_, fun j ω => ?_, fun j j' ω hj => ?_, ?_, hVi, ?_⟩
  · have hm (f : K → Plane) : @Measurable K Plane ⊤ inferInstance f := fun _ _ => trivial
    exact ⟨(hm fun q => (points q j).1.2).comp hIm, (hm fun q => (points q j).2.2).comp hIm⟩
  · let z := dyadicCenter i₁ (I ω).1 + e ((I ω).2.1 j)
    have hx : x j ω ∈ closedSquare z r := by
      change (squareTests hR hr ((I ω).2.2 j).2.2.1).1.2 + z ∈ closedSquare z r
      simpa only [zero_add] using add_mem_closedSquare (squareTests hR hr ((I ω).2.2 j).2.2.1).2.2 z
    have hy : y j ω ∈ closedSquare z r := by
      change (squareTests hR hr ((I ω).2.2 j).2.2.2).1.2 + z ∈ closedSquare z r
      simpa only [zero_add] using add_mem_closedSquare (squareTests hR hr ((I ω).2.2 j).2.2.2).2.2 z
    exact ⟨z, fun u => (hx u).trans (by linarith), fun u => (hy u).trans (by linarith)⟩
  · let z (i : Fin n) := dyadicCenter i₁ (I ω).1 + e ((I ω).2.1 i)
    have hx (i : Fin n) : x i ω ∈ closedSquare (z i) r := by
      change (squareTests hR hr ((I ω).2.2 i).2.2.1).1.2 + z i ∈ closedSquare (z i) r
      simpa only [zero_add] using add_mem_closedSquare (squareTests hR hr ((I ω).2.2 i).2.2.1).2.2 (z i)
    have hz : 8 * ℓ * S ≤ ‖z j - z j'‖ := by
      dsimp only [z]
      rw [add_sub_add_left_eq_sub]
      exact he _ _ ((I ω).2.1.injective.ne hj)
    exact room_points_separated hℓ hS hr hrS hz (hx j) (hx j')
  · filter_upwards [hB₁, hB₂] with ω h₁' h₂' j
    refine ⟨h₁' (x j ω), ?_⟩
    have h := h₂' (y j ω)
    simpa only [c, rightNeighbour, orientedFree, ite_true, add_comm] using h
  · let μ := heightSampledLaw η d v P ξ N
    have hN : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
    have hμ : μ.map Prod.fst = P := SampledIntervalProof.heightSampledLaw_map_fst hw.d_pos hw.v_pos.le
      hξ.toIsWhiteNoise hN
    have hgood' := ae_of_ae_map (μ := μ) measurable_fst.aemeasurable (hμ ▸ hgood)
    filter_upwards [hgood'] with p ⟨hb, hv, hB, hIV, _⟩
    let values (i : Fin (2 * n)) := idealExterior η d v ξ N k s t i₁ i₂ test (e i) p
    have hh (i : Fin (2 * n)) : values i ≤ ⨆ q : CandidateEnds,
        Score (leftIndices k t i₁ i₂ p).2 i q p.1 := by
      have hB' : BddAbove (range fun q => candidateScore η d v ξ l c
          (point ((leftIndices k t i₁ i₂ p).2, i, q)) p.1) :=
        ⟨V₁ p.1 + V₂ p.1, forall_mem_range.mpr fun q => hB _⟩
      have hh := idealExterior_le_candidates η d v ξ N k s t i₁ i₂ test (e i) p hB'
      have heq : (fun q : CandidateEnds => candidateScore η d v ξ l c
          (point ((leftIndices k t i₁ i₂ p).2, i, q)) p.1) =
          fun q : CandidateEnds => Score (leftIndices k t i₁ i₂ p).2 i q p.1 :=
        funext fun q => (hv ((leftIndices k t i₁ i₂ p).2, i, q)).symm
      exact hh.trans_eq (congrArg iSup heq)
    have hs := attemptScore_ge_of_ideal hn (fun a i t => Score a i t p.1)
      (leftIndices k t i₁ i₂ p).2 values (sampledExteriorValue η d v ξ N k s t p) hh hb
    change sampledExteriorValue η d v ξ N k s t p ≤ V p.1 + τ +
      (∑ i, max (sampledExteriorValue η d v ξ N k s t p - values i) 0) / (n : ℝ)
    linarith only [hs, hI p.1 hb, hIV]

end KPZ.Room
