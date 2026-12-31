module

public import KPZ.Proofs.SHF.Stationary.Pieces.Setup
public import KPZ.Proofs.SHF.Stationary.Pieces.Fdd
public import KPZ.Proofs.SHF.Stationary.Truncation.Cutoff

/-!
# Lemma 4.5(iv) of the SHF paper: the heat masses of the limit measure

Source: `paper-shf/sections/04-stationary.tex:110-111` (Lemma 4.5(iv)) and its proof `04:131`:
"We apply Lemma 4.4 to `ζ_k = ν^{(k)}_{s₀}` and `h = p_b(y - ·)`. Here
`ζ_k(h 1_{|x| ≥ q}) = e^{F_b(ν^{(k)}_{s₀},y)} m^y_b(ν^{(k)}_{s₀}; {|x| ≥ q})`, and (e.tail) follows
from (e.unif.M) and (e.unif.T)."

Here the tail is bounded by `2 e^{-(N - |y|)²/(4b)} ∫ p_{2b}(y - x) ν^{(k)}_{s₀}(dx)`
(`setLIntegral_tail_le`), so only (e.unif.M) is used. The limit measure `ν_{s₀}` of the hypothesis
need not be measurable or locally finite; with the cut-offs `h_N = h · min(1, (N + 1 - |x|)⁺)`:
* `ae_lintegral_lt_top`: almost surely `ν_{s₀}(h_N) < ∞` for all `N`, because a non-integrable
  test has Bochner pairing `0`, while the pairings `ν_{s₀}(h_N)` are positive with probability
  close to one (portmanteau and the lower bound `heatMass_lower` of the prelimit heat masses);
* `ae_heatMass_lt_top`: almost surely `∫ p_b(y - x) ν_{s₀}(dx) < ∞` (portmanteau and
  `heatMass_upper`);
* `heatMass_fddTendsto`: the convergence in law jointly with the hypothesis, by Billingsley's
  Theorem 3.2 with the approximations `ν(h_N)` (`fddTendsto_new_of_approx`).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal CompactlySupported

namespace KPZ.SHF.PiecesProof

open TruncationCutoff

variable {η : Mollifier} {S : StationarySequence η (unitLength η (thetaStar η))}
  {φ : ℕ → ℕ} {F : Set ℝ≥0} {s₀ : ℝ≥0} {J : Type} {Yk : ∀ k, J → S.Ω (φ k) → ℝ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : ℝ≥0 → Ω → Measure Plane} {Z : Flow Ω} {Y : J → Ω → ℝ}

/-- The hypothesis (e.hypH) of Lemma 4.5 for the set `F` of times, jointly with `Y`. -/
public abbrev HypH (S : StationarySequence η (unitLength η (thetaStar η))) (φ : ℕ → ℕ)
    (F : Set ℝ≥0) {J : Type} (Yk : ∀ k, J → S.Ω (φ k) → ℝ) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω)
    (Y : J → Ω → ℝ) : Prop :=
  FddTendsto (fun k => S.P (φ k))
    (fun k => Sum.elim (Yk k) (basicObsOn F (fun t => S.measure (φ k) t) (S.kernels (φ k))))
    P (Sum.elim Y (basicObsOn F ν Z))

/-- The pairing of `ν_{s₀}` with a test converges in law. -/
public theorem pairing_tendsto (hs₀ : s₀ ∈ F) (hconv : HypH S φ F Yk P ν Z Y)
    (f : C_c(Plane, ℝ)) :
    TendstoInDistribution (fun k ω => measurePairing (S.measure (φ k) s₀ ω) f) atTop
      (fun ω => measurePairing (ν s₀ ω) f) (fun k => S.P (φ k)) P := by
  have h := (hconv 1 ![Sum.inr (Sum.inl ⟨(s₀, f), hs₀⟩)]).continuous_comp
    (g := fun v : Fin 1 → ℝ => v 0) (continuous_apply 0)
  exact h

variable {b : ℝ} {y : Plane}

/-- The heat kernel `x ↦ p_b(y - x)` as a nonnegative continuous function. -/
@[expose] public noncomputable def kerAt (b : ℝ) (y : Plane) : Plane → ℝ := fun x => heatKernel b (y - x)

public theorem continuous_kerAt (hb : 0 < b) (y : Plane) : Continuous (kerAt b y) := by
  unfold kerAt heatKernel
  have : (2 * Real.pi * b) ≠ 0 := by positivity
  fun_prop (disch := positivity)

public theorem kerAt_nonneg (hb : 0 < b) (y x : Plane) : 0 ≤ kerAt b y x := by
  unfold kerAt heatKernel
  positivity

/-- The pairings of `ν^{(k)}_{s₀}` with the cut-off heat kernels are bounded away from zero in
probability, uniformly in `k`. -/
public theorem pairing_lower (hS : IsSeq S) (hb : 0 < b) (y : Plane) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ k,
      S.P k {ω | measurePairing (S.measure k s₀ ω)
        (truncCc (kerAt b y) (continuous_kerAt hb y) N) < δ} ≤ ENNReal.ofReal ε := by
  obtain ⟨δ', hδ', hlow⟩ := heatMass_lower hS hb s₀.2 y (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := tail_prob hS hb s₀.2 y (half_pos hδ') (half_pos hε)
  refine ⟨δ' / 2, half_pos hδ', N₀, fun N hN k => ?_⟩
  have hsub : {ω | measurePairing (S.measure k s₀ ω)
      (truncCc (kerAt b y) (continuous_kerAt hb y) N) < δ' / 2} ⊆
      {ω | heatMass b (S.measure k s₀ ω) y < ENNReal.ofReal δ'} ∪
      {ω | ENNReal.ofReal (δ' / 2) < ∫⁻ x in {x | N ≤ ‖x‖},
        ENNReal.ofReal (heatKernel b (y - x)) ∂(S.measure k s₀ ω)} := by
    intro ω hω
    have := locallyFinite_measure (S := S) k s₀ ω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hcon
    simp only [not_or, not_lt] at hcon
    rw [measurePairing, integral_truncCc _ (kerAt_nonneg hb y)] at hω
    have hfin := lintegral_truncCc_lt_top (continuous_kerAt hb y) (S.measure k s₀ ω) N
    have h1 : ∫⁻ x, ENNReal.ofReal (truncCc (kerAt b y) (continuous_kerAt hb y) N x)
        ∂(S.measure k s₀ ω) < ENNReal.ofReal (δ' / 2) :=
      (ENNReal.lt_ofReal_iff_toReal_lt hfin.ne).2 hω
    have h2 := lintegral_le_truncCc_add_tail (continuous_kerAt hb y) (S.measure k s₀ ω) N
    have h3 : heatMass b (S.measure k s₀ ω) y < ENNReal.ofReal δ' := by
      calc heatMass b (S.measure k s₀ ω) y ≤ _ := h2
        _ < ENNReal.ofReal (δ' / 2) + ENNReal.ofReal (δ' / 2) :=
            ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcon.2) h1 hcon.2
        _ = ENNReal.ofReal δ' := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    exact (not_lt.2 hcon.1) h3
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  calc _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        add_le_add (hlow k) (hN₀ N hN k)
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- Almost surely the cut-off heat kernels are `ν_{s₀}`-integrable. -/
public theorem ae_lintegral_lt_top (hS : IsSeq S) (hs₀ : s₀ ∈ F)
    (hconv : HypH S φ F Yk P ν Z Y) (hb : 0 < b) (y : Plane) :
    ∀ᵐ ω ∂P, ∀ N : ℕ, ∫⁻ x, ENNReal.ofReal (truncCc (kerAt b y) (continuous_kerAt hb y) N x)
      ∂(ν s₀ ω) < ⊤ := by
  rw [ae_all_iff]
  intro N
  rw [ae_iff]
  simp only [not_lt, top_le_iff]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  rw [zero_add]
  obtain ⟨δ, hδ, N₀, hlow⟩ := pairing_lower (s₀ := s₀) hS hb y (ε := ε) (by positivity)
  set M : ℝ := max N N₀
  have hsub : {ω | ∫⁻ x, ENNReal.ofReal (truncCc (kerAt b y) (continuous_kerAt hb y) N x)
      ∂(ν s₀ ω) = ⊤} ⊆ (fun ω => measurePairing (ν s₀ ω)
        (truncCc (kerAt b y) (continuous_kerAt hb y) M)) ⁻¹' Set.Iio δ := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    simp only [Set.mem_preimage, Set.mem_Iio, measurePairing]
    rw [integral_truncCc _ (kerAt_nonneg hb y)]
    have hle := lintegral_truncCc_mono (continuous_kerAt hb y) (kerAt_nonneg hb y) (ν s₀ ω)
      (le_max_left (N : ℝ) N₀)
    rw [hω, top_le_iff] at hle
    rw [hle, ENNReal.toReal_top]
    exact hδ
  refine (measure_mono hsub).trans ?_
  refine (KPZ.SHF.TendstoInDistribution.measure_preimage_open_le_iSup (pairing_tendsto hs₀ hconv _) isOpen_Iio).trans ?_
  exact iSup_le fun k => by
    simpa only [Set.preimage, Set.mem_Iio, ENNReal.ofReal_coe_nnreal] using
      hlow M (le_max_right _ _) (φ k)

/-- Almost surely `∫ p_b(y - x) ν_{s₀}(dx) < ∞`. -/
public theorem ae_heatMass_lt_top (hS : IsSeq S) (hs₀ : s₀ ∈ F)
    (hconv : HypH S φ F Yk P ν Z Y) (hb : 0 < b) (y : Plane) :
    ∀ᵐ ω ∂P, heatMass b (ν s₀ ω) y < ⊤ := by
  set h := truncCc (kerAt b y) (continuous_kerAt hb y) with hh
  have hG := ae_lintegral_lt_top hS hs₀ hconv hb y
  rw [ae_iff]
  simp only [not_lt, top_le_iff]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  rw [zero_add]
  obtain ⟨M, hM, hMk⟩ := heatMass_upper hS hb s₀.2 y (ε := ε) (by positivity)
  let A : ℕ → Set Ω := fun N => {ω | ENNReal.ofReal M <
    ∫⁻ x, ENNReal.ofReal (h N x) ∂(ν s₀ ω)}
  have hA : Monotone A := fun N N' hNN' ω hω =>
    hω.trans_le (lintegral_truncCc_mono (continuous_kerAt hb y) (kerAt_nonneg hb y) (ν s₀ ω)
      (Nat.cast_le.2 hNN'))
  have hsub : {ω | heatMass b (ν s₀ ω) y = ⊤} ⊆ ⋃ N, A N := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    have hlim := tendsto_lintegral_truncCc (continuous_kerAt hb y) (kerAt_nonneg hb y) (ν s₀ ω)
    change Tendsto _ atTop (𝓝 (heatMass b (ν s₀ ω) y)) at hlim
    rw [hω] at hlim
    obtain ⟨N, hN⟩ := (hlim.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := M)))).exists
    exact Set.mem_iUnion.2 ⟨N, hN⟩
  refine (measure_mono hsub).trans ?_
  rw [hA.measure_iUnion]
  refine iSup_le fun N => ?_
  have hae : A N ≤ᵐ[P] (fun ω => measurePairing (ν s₀ ω) (h N)) ⁻¹' Set.Ioi M := by
    filter_upwards [hG] with ω hω hAω
    simp only [A, Set.mem_ofPred_eq] at hAω
    simp only [Set.mem_preimage, Set.mem_Ioi, measurePairing, hh]
    rw [integral_truncCc _ (kerAt_nonneg hb y)]
    exact (ENNReal.ofReal_lt_iff_lt_toReal hM.le (hω N).ne).1 hAω
  refine (measure_mono_ae hae).trans ?_
  refine (KPZ.SHF.TendstoInDistribution.measure_preimage_open_le_iSup (pairing_tendsto hs₀ hconv _) isOpen_Ioi).trans ?_
  refine iSup_le fun k => (measure_mono fun ω hω => ?_).trans ((hMk (φ k)).trans_eq ENNReal.ofReal_coe_nnreal)
  simp only [Set.mem_preimage, Set.mem_Ioi, measurePairing, hh] at hω
  rw [integral_truncCc _ (kerAt_nonneg hb y)] at hω
  simp only [Set.mem_ofPred_eq]
  have := locallyFinite_measure (S := S) (φ k) s₀ ω
  refine lt_of_lt_of_le ((ENNReal.ofReal_lt_iff_lt_toReal hM.le
    (lintegral_truncCc_lt_top (continuous_kerAt hb y) _ _).ne).2 hω) ?_
  exact lintegral_truncCc_le (continuous_kerAt hb y) (kerAt_nonneg hb y) _ _

/-- The pairings with the cut-off heat kernels converge to the heat mass where it is finite. -/
public theorem tendsto_pairing_heatMass (hb : 0 < b) (y : Plane) {μ : Measure Plane}
    (hfin : heatMass b μ y < ⊤) :
    Tendsto (fun N : ℕ => measurePairing μ (truncCc (kerAt b y) (continuous_kerAt hb y) N))
      atTop (𝓝 (heatMass b μ y).toReal) := by
  have h := tendsto_lintegral_truncCc (continuous_kerAt hb y) (kerAt_nonneg hb y) μ
  simp_rw [measurePairing, integral_truncCc _ (kerAt_nonneg hb y)]
  exact (ENNReal.tendsto_toReal hfin.ne).comp h

/-- **Lemma 4.5(iv), the convergence.** The heat mass `∫ p_b(y - x) ν^{(k)}_{s₀}(dx)` converges
in law to `∫ p_b(y - x) ν_{s₀}(dx)`, jointly with the hypothesis. -/
public theorem heatMass_fddTendsto (hS : IsSeq S) (hs₀ : s₀ ∈ F)
    (hconv : HypH S φ F Yk P ν Z Y) (hb : 0 < b) (y : Plane) :
    FddTendsto (fun k => S.P (φ k))
      (fun k => Sum.elim
        (Sum.elim (fun (_ : Unit) => fun ω => (heatMass b (S.measure (φ k) s₀ ω) y).toReal)
          (Yk k))
        (basicObsOn F (fun t => S.measure (φ k) t) (S.kernels (φ k))))
      P (Sum.elim (Sum.elim (fun (_ : Unit) => fun ω => (heatMass b (ν s₀ ω) y).toReal) Y)
        (basicObsOn F ν Z)) := by
  set h := truncCc (kerAt b y) (continuous_kerAt hb y) with hh
  let i₀ : ℕ → J ⊕ BasicObsOn F := fun m => Sum.inr (Sum.inl ⟨(s₀, h m), hs₀⟩)
  refine fddTendsto_new_of_approx (Pk := fun k => S.P (φ k)) (Xa := Yk) (Ya := Y)
    (Xb := fun k => basicObsOn F (fun t => S.measure (φ k) t) (S.kernels (φ k)))
    (Yb := basicObsOn F ν Z)
    (fun k ω => (heatMass b (S.measure (φ k) s₀ ω) y).toReal)
    (fun ω => (heatMass b (ν s₀ ω) y).toReal)
    (fun m k ω => measurePairing (S.measure (φ k) s₀ ω) (h m))
    (fun m ω => measurePairing (ν s₀ ω) (h m))
    (fun m => fddTendsto_new_of_old _ _ _ _ hconv (i₀ m)) ?_ ?_ ?_
  · filter_upwards [ae_heatMass_lt_top hS hs₀ hconv hb y] with ω hfin
    exact tendsto_pairing_heatMass hb y hfin
  · intro δ hδ ε hε
    obtain ⟨N₀, hN₀⟩ := tail_prob hS hb s₀.2 y (half_pos hδ) hε
    filter_upwards [eventually_ge_atTop ⌈N₀⌉₊] with m hm
    refine Eventually.of_forall fun k => (measure_mono fun ω hω => ?_).trans
      (hN₀ m ((Nat.le_ceil N₀).trans (Nat.cast_le.2 hm)) (φ k))
    have := locallyFinite_measure (S := S) (φ k) s₀ ω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [measurePairing, hh, integral_truncCc _ (kerAt_nonneg hb y)] at hω
    exact lt_tail_of_le_abs_sub (continuous_kerAt hb y) (kerAt_nonneg hb y)
      (S.measure (φ k) s₀ ω) hδ hω
  · intro k
    refine aemeasurable_of_tendsto_metrizable_ae atTop
      (fun m : ℕ => (pairing_tendsto hs₀ hconv (h m)).forall_aemeasurable k) ?_
    filter_upwards [heatMass_eq hS (φ k) s₀ hb y] with ω hω
    exact tendsto_pairing_heatMass hb y (by rw [hω]; exact ENNReal.ofReal_lt_top)

end KPZ.SHF.PiecesProof
