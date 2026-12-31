module

public import KPZ.Proofs.SHF.Stationary.Proposition.DelayedClose
import KPZ.Proofs.SHF.Tools.ApproxInLaw

/-!
# Proposition 4.1(iv) of the SHF paper, the second limit (Step 6 after the limit)

`paper-shf/sections/04-stationary.tex:190-192`: letting `k → ∞` in `prelimit_close` by
Lemma 4.5(iii) and the portmanteau theorem, `ν_s •_ς Z_{s,t} → ν_t` vaguely in probability as
`ς → 0+`. Conditional on `DelayedRemovalBound η` (the second bound of Step 6) and `Pieces.Stmt`
(Lemma 4.5, proved as `KPZ.SHF.pieces`), under (e.hypH) along `φ` for a set `F ∋ s, t`:

* `second_limit_nonneg`: for `g ≥ 0`, `(ν_s •_ς Z_{s,t})(g) → ν_t(g)` in probability;
* `second_limit_of`: for every `g`, if `ν_t` is locally finite, i.e. the second limit of
  Proposition 4.1(iv) in the form of `StationaryConclusions`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal CompactlySupported

namespace KPZ.SHF.StationaryProof

variable {η : Mollifier}

/-- **Portmanteau for a difference** (copied from `EvolNumbers.prob_lt_abs_sub_le`): if
`X_k → Y` in finite-dimensional law and `P_k[λ < |X_k(i) - X_k(j)|] ≤ ε` for all `k`, then
`P[λ < |Y(i) - Y(j)|] ≤ ε`. -/
theorem delayed_prob_le {I : Type*} {Ωk : ℕ → Type*} [∀ k, MeasurableSpace (Ωk k)]
    {Pk : ∀ k, Measure (Ωk k)} [∀ k, IsProbabilityMeasure (Pk k)] {X : ∀ k, I → Ωk k → ℝ}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y' : I → Ω' → ℝ} (h : FddTendsto Pk X P' Y') (i j : I) {lam : ℝ} {ε : ℝ≥0∞}
    (hk : ∀ k, Pk k {ω | lam < |X k i ω - X k j ω|} ≤ ε) :
    P' {ω | lam < |Y' i ω - Y' j ω|} ≤ ε := by
  have hU : IsOpen {v : Fin 2 → ℝ | lam < |v 0 - v 1|} :=
    isOpen_lt continuous_const ((continuous_apply 0).sub (continuous_apply 1)).abs
  have := TendstoInDistribution.measure_preimage_open_le_iSup (h 2 ![i, j]) hU
  exact this.trans (iSup_le hk)

/-- For `g ≥ 0`, the pairing with the join of one piece is the real value of (e.J). -/
public theorem pairing_join_eq {Ω : Type*} (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω)
    (s : ℝ≥0) (b u t : ℝ) {g : C_c(Plane, ℝ)} (hg : ∀ x, 0 ≤ g x) (ω : Ω) :
    measurePairing (heatJoin (ν s ω) b (Z u t ω)) g = piecesValue ν Z s [(b, u, t)] g ω := by
  rw [piecesValue, delayed_piecesENN_one, joinInt_def, measurePairing,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg)
      (map_continuous g).aestronglyMeasurable]

/-- The positive part of a test (a copy of `EvolTests.testPos`, private to this file). -/
noncomputable def testPos (f : C_c(Plane, ℝ)) : C_c(Plane, ℝ) :=
  f.nnrealPart.toReal

theorem testPos_apply (f : C_c(Plane, ℝ)) (x : Plane) : testPos f x = max (f x) 0 := by
  simp [testPos, Real.coe_toNNReal']

theorem testPos_nonneg (f : C_c(Plane, ℝ)) (x : Plane) : 0 ≤ testPos f x := by
  rw [testPos_apply]
  exact le_max_right _ _

/-- The pairing is the difference of the pairings with the two parts of the test, when both are
integrable. -/
theorem pairing_sub_of_integrable (μ : Measure Plane) (g : C_c(Plane, ℝ))
    (h1 : Integrable (⇑(testPos g : C_c(Plane, ℝ))) μ)
    (h2 : Integrable (⇑(testPos (-g) : C_c(Plane, ℝ))) μ) :
    measurePairing μ g = measurePairing μ (testPos g) - measurePairing μ (testPos (-g)) := by
  rw [measurePairing, measurePairing, measurePairing, ← integral_sub h1 h2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [testPos_apply, CompactlySupportedContinuousMap.coe_neg, Pi.neg_apply]
  rcases le_total (g x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring

/-- A nonnegative test with finite integral `∫ g dμ` in `[0, ∞]` is integrable. -/
theorem integrable_of_joinInt {μ : Measure Plane} {g : C_c(Plane, ℝ)} (hg : ∀ x, 0 ≤ g x)
    (h : ∫⁻ x, ENNReal.ofReal (g x) ∂μ < ⊤) : Integrable g μ :=
  (lintegral_ofReal_ne_top_iff_integrable (map_continuous g).aestronglyMeasurable
    (ae_of_all _ hg)).1 h.ne

/-- Differences of real random variables converging in probability. -/
public theorem tendstoInMeasure_sub {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {l : Filter ι} {f₁ f₂ : ι → Ω → ℝ} {g₁ g₂ : Ω → ℝ} (h1 : TendstoInMeasure P f₁ l g₁)
    (h2 : TendstoInMeasure P f₂ l g₂) :
    TendstoInMeasure P (fun i ω => f₁ i ω - f₂ i ω) l (fun ω => g₁ ω - g₂ ω) := by
  rw [tendstoInMeasure_iff_dist] at h1 h2 ⊢
  intro ε hε
  have h := (h1 (ε / 2) (half_pos hε)).add (h2 (ε / 2) (half_pos hε))
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun i => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [mem_ofPred_eq, mem_union, Real.dist_eq] at hω ⊢
  by_contra hc
  push Not at hc
  have := abs_sub_le (f₁ i ω - f₂ i ω) (g₁ ω - f₂ i ω) (g₁ ω - g₂ ω)
  have e1 : f₁ i ω - f₂ i ω - (g₁ ω - f₂ i ω) = f₁ i ω - g₁ ω := by ring
  have e2 : g₁ ω - f₂ i ω - (g₁ ω - g₂ ω) = -(f₂ i ω - g₂ ω) := by ring
  rw [e1, e2, abs_neg] at this
  linarith [hc.1, hc.2]

variable {S : StationarySequence η (unitLength η (thetaStar η))} {φ : ℕ → ℕ} {F : Set ℝ≥0}
  {J : Type} {Yk : ∀ k, J → S.Ω (φ k) → ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ν : ℝ≥0 → Ω → Measure Plane} {Z : Flow Ω} {Y : J → Ω → ℝ}

/-- The pieces `[(ς, s, t)]` are admissible after `s`. -/
theorem isPieceList_zero {s : ℝ≥0} {ς t : ℝ} (hς : 0 < ς) (hst : (s : ℝ) < t) :
    IsPieceList s [(ς, (s : ℝ), t)] := by
  have := isPieceList_at (s := s) hς le_rfl (by rw [add_zero]; exact hst)
  rwa [add_zero] at this

/-- **The second limit of Proposition 4.1(iv), nonnegative test**: under (e.hypH) along `φ` for
a set `F ∋ s, t`, `s < t`, and `g ≥ 0`, `(ν_s •_ς Z_{s,t})(g) → ν_t(g)` in probability as
`ς → 0+`. Conditional on `DelayedRemovalBound η` and `Pieces.Stmt`. -/
public theorem second_limit_nonneg (hrem : DelayedRemovalBound η) (hP : Pieces.Stmt)
    (hS : IsSeq S) (hφ : StrictMono φ) {s t : ℝ≥0} (hs : s ∈ F) (ht : t ∈ F)
    (hZ : IsRandomFlow Z)
    (hyp : FddTendsto (fun k => S.P (φ k))
      (fun k => Sum.elim (Yk k) (basicObsOn F (fun t => S.measure (φ k) t) (S.kernels (φ k))))
      P (Sum.elim Y (basicObsOn F ν Z)))
    (hst : s < t) (g : C_c(Plane, ℝ)) (hg : ∀ x, 0 ≤ g x) :
    TendstoInMeasure P (fun ς ω => measurePairing (heatJoin (ν s ω) ς (Z s t ω)) g) (𝓝[>] 0)
      (fun ω => measurePairing (ν t ω) g) := by
  have hst' : (s : ℝ) < t := hst
  rw [tendstoInMeasure_iff_dist]
  intro δ hδ
  rw [ENNReal.tendsto_nhds_zero]
  intro ε' hε'
  obtain ⟨r, hr0, hr, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε'
  have hr0' : 0 < r := by
    rw [ENNReal.ofReal_pos] at hr
    exact hr
  have hlam : 0 < δ / 6 := by positivity
  obtain ⟨ς₀, hς₀, hcl⟩ :=
    prelimit_close hrem hP hS hφ hs hZ hyp hst g hg hlam (show 0 < r / 3 by positivity)
  filter_upwards [Ioc_mem_nhdsGT hς₀] with ς hς
  obtain ⟨hς0, hςle⟩ := hς
  obtain ⟨-, h⟩ := hP η S hS.v_le hS.side_ge φ hφ F s hs J Yk Ω P ν Z Y hZ hyp g hg
  obtain ⟨-, -, hconv, -⟩ := h _ (isPieceList_zero hς0 hst')
  have hb := delayed_prob_le hconv (Sum.inr (Sum.inl ⟨(t, g), ht⟩)) (Sum.inl (Sum.inl ()))
    (lam := 3 * (δ / 6)) (ε := ENNReal.ofReal (3 * (r / 3))) fun k => hcl ς hς0 hςle k
  refine le_trans (measure_mono fun ω hω => ?_) (hb.trans ?_)
  · simp only [mem_ofPred_eq, Real.dist_eq] at hω ⊢
    change 3 * (δ / 6) < |measurePairing (ν t ω) g - piecesValue ν Z s [(ς, (s : ℝ), t)] g ω|
    rw [← pairing_join_eq ν Z s ς s t hg ω, abs_sub_comm]
    linarith
  · rw [mul_div_cancel₀ _ (three_ne_zero)]
    exact hrε.le

/-- **The second limit of Proposition 4.1(iv)** (`04-stationary.tex:172-192`): under (e.hypH)
along `φ` for a set `F ∋ s, t`, `s < t`, and with `ν_t` locally finite,
`ν_s •_ς Z_{s,t} → ν_t` vaguely in probability as `ς → 0+`. Conditional on
`DelayedRemovalBound η` and `Pieces.Stmt`. -/
public theorem second_limit_of (hrem : DelayedRemovalBound η) (hP : Pieces.Stmt)
    (hS : IsSeq S) (hφ : StrictMono φ) {s t : ℝ≥0} (hs : s ∈ F) (ht : t ∈ F)
    (hZ : IsRandomFlow Z)
    (hyp : FddTendsto (fun k => S.P (φ k))
      (fun k => Sum.elim (Yk k) (basicObsOn F (fun t => S.measure (φ k) t) (S.kernels (φ k))))
      P (Sum.elim Y (basicObsOn F ν Z)))
    (hst : s < t) (hlf : ∀ ω, IsLocallyFiniteMeasure (ν t ω)) :
    VagueTendstoInProbability P (fun ς ω => heatJoin (ν s ω) ς (Z s t ω)) (𝓝[>] 0) (ν t) := by
  intro g
  have hst' : (s : ℝ) < t := hst
  have h1 := second_limit_nonneg hrem hP hS hφ hs ht hZ hyp hst (testPos g) (testPos_nonneg g)
  have h2 := second_limit_nonneg hrem hP hS hφ hs ht hZ hyp hst (testPos (-g))
    (testPos_nonneg (-g))
  refine TendstoInMeasure.congr' ?_ (ae_of_all _ fun ω => ?_) (tendstoInMeasure_sub h1 h2)
  · filter_upwards [self_mem_nhdsWithin] with ς (hς : 0 < ς)
    have hfin : ∀ f : C_c(Plane, ℝ), (∀ x, 0 ≤ f x) →
        ∀ᵐ ω ∂P, piecesENN ν Z s [(ς, (s : ℝ), t)] f ω < ⊤ := fun f hf => by
      obtain ⟨-, h⟩ := hP η S hS.v_le hS.side_ge φ hφ F s hs J Yk Ω P ν Z Y hZ hyp f hf
      exact (h _ (isPieceList_zero hς hst')).2.1
    filter_upwards [hfin _ (testPos_nonneg g), hfin _ (testPos_nonneg (-g))] with ω hω1 hω2
    rw [delayed_piecesENN_one, joinInt_def] at hω1 hω2
    exact (pairing_sub_of_integrable _ g (integrable_of_joinInt (testPos_nonneg g) hω1)
      (integrable_of_joinInt (testPos_nonneg (-g)) hω2)).symm
  · have := hlf ω
    have hi : ∀ f : C_c(Plane, ℝ), Integrable f (ν t ω) := fun f =>
      (map_continuous f).integrable_of_hasCompactSupport f.hasCompactSupport
    exact (pairing_sub_of_integrable _ g (hi _) (hi _)).symm

end KPZ.SHF.StationaryProof
