module

public import KPZ.Proofs.Sec09a.Room.Ideal
import KPZ.Proofs.Sec09a.Room.Costs
import KPZ.Proofs.Sec09a.Room.NeighbourRedraw
import KPZ.Proofs.Sec09a.Room.Replace
import KPZ.Proofs.Sec09a.Room.Average
import KPZ.Proofs.Sec09a.Room.ExpectedLoss
import KPZ.Proofs.Sec09a.Room.Displacement
import KPZ.Proofs.Sec09a.Room.Cut
import KPZ.Proofs.Sec09a.SampledInterval.Moments
import KPZ.Proofs.Foundations.TwoEnded

/-!
# Comparing a fixed offset with the sampled exterior

The shortfall estimate of Step 2 of the proof of Lemma 9.15
is obtained before selecting any of the offsets.
-/

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal

namespace KPZ.Room

private theorem fixed_free_measurable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) (rev : Bool) {a b : ℝ}
    (hab : a + 2 ≤ b) (x y : Plane) : Measurable (orientedFree η d v ξ rev a b x y) := by
  have hc := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ a b hab).2.1
  cases rev
  · exact (hc x y).add_const _
  · exact (hc y x).add_const _

private theorem measurable_discrete_eval {Ω E X : Type}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] {idx : Ω × E → X} (hi : Measurable idx)
    {F : X → Ω → ℝ} (hF : ∀ i, Measurable (F i)) :
    Measurable fun p : Ω × E => F (idx p) p.1 := by
  let G (q : Ω × X) := F q.2 q.1
  have hm : Measurable G := measurable_from_prod_countable_left hF
  exact hm.comp (measurable_fst.prodMk hi)

private theorem diagonal_profile_measurable {Ω X : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (cut : NeighbourCut) (ho : cut.outerStart + 2 ≤ cut.outerEnd)
    (hn : cut.start + 2 ≤ cut.stop) (test : ℕ → Plane × Plane)
    {idx : Ω × Path → X} (hi : Measurable idx) (c₁ c₂ : X → Plane) :
    Measurable fun p : Ω × Path => neighbourProfile η d v ξ cut test (c₁ (idx p)) (c₂ (idx p))
      p.1 p.1 := by
  refine measurable_discrete_eval hi
    (F := fun i ω => neighbourProfile η d v ξ cut test (c₁ i) (c₂ i) ω ω) ?_
  intro i
  unfold neighbourProfile
  apply Measurable.iSup
  intro j
  have h₀ := fixed_free_measurable (η := η) hξ hd hv cut.reverse ho 0 ((test j).1 + c₁ i)
  have h₁ := fixed_free_measurable (η := η) hξ hd hv cut.reverse hn ((test j).1 + c₁ i)
      ((test j).2 + c₂ i)
  exact h₀.add h₁

private theorem side_mean_deviations {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [Countable X] [MeasurableSingletonClass X] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure (Ω × Path)) [IsProbabilityMeasure μ] (hμ : μ.map Prod.fst = P)
    (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (N : ℕ) (hN : (levelRun N).Nonempty) (cut : ℕ → NeighbourCut)
    (hcut : ∀ k ∈ levelRun N, (cut k).outerStart + 2 ≤ (cut k).outerEnd ∧
      (cut k).start + 2 ≤ (cut k).stop ∧ spaceTimeMeasure ⊤
        (timeSlab (cut k).outerStart (cut k).outerEnd ∩ timeSlab (cut k).start (cut k).stop) = 0)
    (idx : ℕ → Ω × Path → X) (hi : ∀ k, Measurable (idx k))
    (test : ℕ → Plane × Plane) (c₁ c₂ : ℕ → X → Plane)
    {ε ℓ b c : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hℓ : 1 / ε ≤ ℓ)
    (hb : 0 < b) (hc : 0 < c)
    (ht : ∀ k ∈ levelRun N, ∀ i ω,
      let S := neighbourProfile η d v ξ (cut k) test (c₁ k i) (c₂ k i) ω
      ∀ z : ℝ, 0 ≤ z →
        P.real {u | z * b < |S u - lowerMedian P S|} ≤
          2 * Real.exp (-(c * ℓ * min (z ^ 2) z)))
    (hinfo : ((levelRun N).card : ℝ≥0∞)⁻¹ * (∑ k ∈ levelRun N, condMutualInfo μ (idx k)
      (pathNoiseSigma ξ (timeSlab (cut k).start (cut k).stop))
      (pathNoiseSigma ξ (timeSlab (cut k).outerStart (cut k).outerEnd))) ≤ ENNReal.ofReal (ε * ℓ)) :
    let D (k : ℕ) (p : Ω × Path) :=
      neighbourDeviation P η d v ξ (cut k) test (c₁ k (idx k p)) (c₂ k (idx k p)) p.1
    (∀ k ∈ levelRun N, Integrable (D k) μ) ∧
      levelRunAverage N (fun k => ∫ p, D k p ∂μ) ≤ (1 + 6 / c) * b * Real.sqrt ε := by
  intro D
  have hℓ₀ : 0 < ℓ := (one_div_pos.mpr hε).trans_le hℓ
  obtain ⟨hIf, hIb⟩ := levelAverage_info hN (mul_nonneg hε.le hℓ₀.le) hinfo
  have hδ := Real.sqrt_pos.mpr hε
  have hδ₁ : Real.sqrt ε ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hε₁
  have hD (k : ℕ) (hk : k ∈ levelRun N) := neighbour_deviation_bound P μ hμ η hd hv ξ hξ
    (cut k) (hcut k hk).1 (hcut k hk).2.1 (hcut k hk).2.2 (hi k) (hIf k hk)
    test (c₁ k) (c₂ k) hb (mul_pos hc hℓ₀) hδ hδ₁ (ht k hk)
  exact ⟨fun k hk => (hD k hk).1, levelAverage_deviation hN hε hℓ hb.le hc hIb
    (fun k hk => (hD k hk).2)⟩

/-- The expected positive shortfall of the ideal exterior for one
deterministic offset. -/
public theorem room_offset_shortfall (hcap : LevelCap.Stmt) (hdisp : LevelDisplacement.Stmt)
    (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ ε : ℝ, ε ≤ ε₀ → ∀ (d v : ℝ) (N s a : ℕ) (b ℓ : ℝ),
      IsLevel η Cw ε P ξ d v N s a b ℓ →
      1 ≤ ℓ → ℓ ^ 2 ≤ Real.exp (0.9 * ℓ) →
      let t := levelSbar s ℓ
      let i₁ := levelMeshFine s b
      let i₂ := levelMeshCoarse s b ℓ
      let r := (2 : ℝ) ^ i₁
      let R := (2 : ℝ) ^ i₂
      ∀ (hr : 0 ≤ r) (hR : 0 ≤ R) (e : Plane), ‖e‖ ≤ R / ℓ →
      let test (j : ℕ) := (squareTests hR hr j).1
      let μ := heightSampledLaw η d v P ξ N
      let L (k : ℕ) (p : Ω × Path) :=
        max (sampledExteriorValue η d v ξ N k s t p - idealExterior η d v ξ N k s t i₁ i₂ test e p) 0
      (∀ k ∈ levelRun N, Integrable (L k) μ) ∧
      levelRunAverage N (fun k => ∫ p, L k p ∂μ) ≤ C * b * Real.sqrt ε := by
  obtain ⟨εc, c, hεc, hc, htail⟩ := neighbour_redraw_tail hcap η Cw hCw
  obtain ⟨εd, J, hεd, hJ, hdm⟩ := room_displacements hdisp η Cw hCw
  let C := 2 * (2 * (1 + 6 / c)) + 10 * J + 68
  refine ⟨min εc εd, C, lt_min hεc hεd, by dsimp only [C]; positivity, ?_⟩
  intro Ω _ P _ ξ hξ ε hε d v N s a b ℓ hlev hℓ₁ hexp t i₁ i₂ r R hr hR e he test μ L
  have hb₀ := hlev.1
  rcases hlev with ⟨⟨hε₀, hε₁, hw, _, hs, _, hb, hℓ, _, _, _, _, _, _, htN, _, _⟩, hinfo⟩
  have hℓ₀ : 0 < ℓ := zero_lt_one.trans_le hℓ₁
  have hst : s ≤ t := (neighbour_duration hs hℓ₀.le).1
  have htN' : 16 * t ≤ N := by
    have hh := htN.trans (mul_le_mul_of_nonneg_right (min_le_right ε (1 / 16)) (Nat.cast_nonneg N))
    change (t : ℝ) ≤ 1 / 16 * N at hh
    exact_mod_cast (show (16 : ℝ) * t ≤ N by linarith)
  have ht₀ : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hN : 64 ≤ N := by omega
  have hrun := levelRun_nonempty_room hN
  have hμ : μ.map Prod.fst = P := SampledIntervalProof.heightSampledLaw_map_fst hw.d_pos hw.v_pos.le
    hξ.toIsWhiteNoise (by exact_mod_cast (show 2 ≤ N by omega))
  let : IsProbabilityMeasure (μ.map Prod.fst) := hμ ▸ (inferInstance : IsProbabilityMeasure P)
  let : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_of_map measurable_fst.aemeasurable
  obtain ⟨_, _, _, _, hrR', hR2, _, hsℓ⟩ := room_mesh_scales hs hb hℓ₁ hexp
  change r ≤ R / ℓ at hrR'
  change R ^ 2 ≤ (t : ℝ) * b at hR2
  have hrR : r ≤ R := hrR'.trans (div_le_self hR hℓ₁)
  have hR' : R ≤ Real.sqrt ((t : ℝ) * b) := by
    have hh := Real.sq_sqrt (show 0 ≤ (t : ℝ) * b by positivity)
    nlinarith only [hR2, hh, Real.sqrt_nonneg ((t : ℝ) * b), hR]
  have hr' := hrR.trans hR'
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hIL : neighbourInfoPast η d v P ξ N t i₁ i₂ ≤ ENNReal.ofReal (ε * ℓ) :=
    (le_add_of_nonneg_right bot_le).trans hinfo
  have hIR : neighbourInfoFuture η d v P ξ N s t i₁ i₂ ≤ ENNReal.ofReal (ε * ℓ) :=
    (le_add_of_nonneg_left bot_le).trans hinfo
  let xl := fun q : (SquareIndex × SquareIndex) × SquareIndex => dyadicCenter i₂ q.1.1
  let yl := fun q : (SquareIndex × SquareIndex) × SquareIndex => dyadicCenter i₁ q.2
  let xr := fun q : ((SquareIndex × SquareIndex) × SquareIndex) × SquareIndex => dyadicCenter i₂ q.1.1.2
  let yr := fun q : ((SquareIndex × SquareIndex) × SquareIndex) × SquareIndex => dyadicCenter i₁ q.1.2
  let yr' := fun q : ((SquareIndex × SquareIndex) × SquareIndex) × SquareIndex =>
    dyadicCenter i₁ (q.1.2 + q.2) + e
  have hcl (k : ℕ) (hk : k ∈ levelRun N) : (leftNeighbour k t).outerStart + 2 ≤ (leftNeighbour k t).outerEnd ∧
      (leftNeighbour k t).start + 2 ≤ (leftNeighbour k t).stop ∧ spaceTimeMeasure ⊤
        (timeSlab (leftNeighbour k t).outerStart (leftNeighbour k t).outerEnd ∩
          timeSlab (leftNeighbour k t).start (leftNeighbour k t).stop) = 0 := by
    obtain ⟨ho, hn, _, hnull⟩ := leftNeighbour_geometry hk hs hst htN'
    exact ⟨ho, hn, hnull⟩
  have hcr (k : ℕ) (hk : k ∈ levelRun N) : (rightNeighbour N k s t).outerStart + 2 ≤ (rightNeighbour N k s t).outerEnd ∧
      (rightNeighbour N k s t).start + 2 ≤ (rightNeighbour N k s t).stop ∧ spaceTimeMeasure ⊤
        (timeSlab (rightNeighbour N k s t).outerStart (rightNeighbour N k s t).outerEnd ∩
          timeSlab (rightNeighbour N k s t).start (rightNeighbour N k s t).stop) = 0 := by
    obtain ⟨ho, hn, _, hnull⟩ := rightNeighbour_geometry hk hs hst htN'
    exact ⟨ho, hn, hnull⟩
  have htl (k : ℕ) (hk : k ∈ levelRun N) :=
    htail Ω P ξ hξ ε (hε.trans (min_le_left _ _)) d v N s a b ℓ hb₀
      (leftNeighbour k t) (hcl k hk).1 (hcl k hk).2.1
      (leftNeighbour_geometry hk hs hst htN').2.2.1 hR hr hR' hr'
  have htr (k : ℕ) (hk : k ∈ levelRun N) :=
    htail Ω P ξ hξ ε (hε.trans (min_le_left _ _)) d v N s a b ℓ hb₀
      (rightNeighbour N k s t) (hcr k hk).1 (hcr k hk).2.1
      (rightNeighbour_geometry hk hs hst htN').2.2.1 hR hr hR' hr'
  let IL (k : ℕ) := leftIndices (Ω := Ω) k t i₁ i₂
  let IR (k : ℕ) := rightIndices (Ω := Ω) k s t i₁ i₂
  obtain ⟨hli, hlb⟩ := side_mean_deviations P μ hμ η hw.d_pos hw.v_pos.le ξ hξ N hrun
    (fun k => leftNeighbour k t) hcl IL (fun k => measurable_leftIndices k t i₁ i₂)
    test (fun _ => xl) (fun _ => yl) hε₀ hε₁ hℓ hb' hc (fun k hk i ω => htl k hk (xl i) (yl i) ω) hIL
  obtain ⟨hli', hlb'⟩ := side_mean_deviations P μ hμ η hw.d_pos hw.v_pos.le ξ hξ N hrun
    (fun k => leftNeighbour k t) hcl IL (fun k => measurable_leftIndices k t i₁ i₂)
    test (fun _ => xl) (fun _ i => yl i + e) hε₀ hε₁ hℓ hb' hc
    (fun k hk i ω => htl k hk (xl i) (yl i + e) ω) hIL
  obtain ⟨hri, hrb⟩ := side_mean_deviations P μ hμ η hw.d_pos hw.v_pos.le ξ hξ N hrun
    (fun k => rightNeighbour N k s t) hcr IR (fun k => measurable_rightIndices k s t i₁ i₂)
    test (fun _ => xr) (fun _ => yr) hε₀ hε₁ hℓ hb' hc (fun k hk i ω => htr k hk (xr i) (yr i) ω) hIR
  obtain ⟨hri', hrb'⟩ := side_mean_deviations P μ hμ η hw.d_pos hw.v_pos.le ξ hξ N hrun
    (fun k => rightNeighbour N k s t) hcr IR (fun k => measurable_rightIndices k s t i₁ i₂)
    test (fun _ => xr) (fun _ => yr') hε₀ hε₁ hℓ hb' hc (fun k hk i ω => htr k hk (xr i) (yr' i) ω) hIR
  let A (k : ℕ) (p : Ω × Path) :=
    neighbourDeviation P η d v ξ (leftNeighbour k t) test (xl (IL k p)) (yl (IL k p)) p.1 +
    neighbourDeviation P η d v ξ (leftNeighbour k t) test (xl (IL k p)) (yl (IL k p) + e) p.1
  let B (k : ℕ) (p : Ω × Path) :=
    neighbourDeviation P η d v ξ (rightNeighbour N k s t) test (xr (IR k p)) (yr (IR k p)) p.1 +
    neighbourDeviation P η d v ξ (rightNeighbour N k s t) test (xr (IR k p)) (yr' (IR k p)) p.1
  have hAi (k : ℕ) (hk : k ∈ levelRun N) : Integrable (A k) μ := (hli k hk).add (hli' k hk)
  have hBi (k : ℕ) (hk : k ∈ levelRun N) : Integrable (B k) μ := (hri k hk).add (hri' k hk)
  let D := 2 * (1 + 6 / c)
  have hAb : levelRunAverage N (fun k => ∫ p, A k p ∂μ) ≤ D * b * Real.sqrt ε := by
    unfold A
    rw [average_integral_add μ N hli hli']
    dsimp only [D]
    linarith only [hlb, hlb']
  have hBb : levelRunAverage N (fun k => ∫ p, B k p ∂μ) ≤ D * b * Real.sqrt ε := by
    unfold B
    rw [average_integral_add μ N hri hri']
    dsimp only [D]
    linarith only [hrb, hrb']
  obtain ⟨hF, hFLb, hFMb, hFRb⟩ := hdm Ω P ξ hξ ε (hε.trans (min_le_right _ _)) d v N s a b ℓ hb₀
  let FL (k : ℕ) (p : Ω × Path) := ‖p.2 k - p.2 ((k - t : ℕ) : ℝ)‖ ^ 2
  let FM (k : ℕ) (p : Ω × Path) := ‖p.2 ((k + s : ℕ) : ℝ) - p.2 k‖ ^ 2
  let FR (k : ℕ) (p : Ω × Path) := ‖p.2 ((k + s + t : ℕ) : ℝ) - p.2 ((k + s : ℕ) : ℝ)‖ ^ 2
  refine averaged_room_loss μ hrun ht₀ hℓ₁ hε₀ hε₁ hℓ hb'.le hJ.le hR2 hsℓ
    (L := L) (A := A) (B := B) (FL := FL) (FM := FM) (FR := FR)
    (hL := ?_) (hL₀ := fun _ _ => le_max_right _ _) (hA := hAi) (hB := hBi)
    (hFL := fun k hk => (hF k hk).1) (hFM := fun k hk => (hF k hk).2.1)
    (hFR := fun k hk => (hF k hk).2.2) hAb hBb hFLb hFMb hFRb ?_
  · intro k hk
    have h₁ := diagonal_profile_measurable (η := η) hξ.toIsWhiteNoise hw.d_pos hw.v_pos.le
      (leftNeighbour k t) (hcl k hk).1 (hcl k hk).2.1 test
      (measurable_leftIndices (Ω := Ω) k t i₁ i₂) xl (fun i => yl i + e)
    have h₃ := diagonal_profile_measurable (η := η) hξ.toIsWhiteNoise hw.d_pos hw.v_pos.le
      (rightNeighbour N k s t) (hcr k hk).1 (hcr k hk).2.1 test
      (measurable_rightIndices (Ω := Ω) k s t i₁ i₂) xr yr'
    have h₂ (p : Ω × Path) : yr' (rightIndices k s t i₁ i₂ p) =
        yl (leftIndices k t i₁ i₂ p) + e := by
      dsimp only [yr', yl]
      rw [rightIndices_middle]
      rfl
    have hsI := sampled_exterior_integrable η hCw P ξ hξ hw hk hs hst htN'
    have hVs : Measurable (fun p => idealExterior η d v ξ N k s t i₁ i₂ test e p) := by
      unfold idealExterior
      have hh := h₁.add h₃
      simp only [h₂] at hh
      exact hh
    exact ((hsI.aemeasurable.sub hVs.aemeasurable).max aemeasurable_const).aestronglyMeasurable
  · intro k hk
    apply ae_of_all
    intro p
    have hlc := hcl k hk
    have hrc := hcr k hk
    let m := ‖p.2 ((k + s : ℕ) : ℝ) - p.2 k‖
    have hxL : p.2 ((k - t : ℕ) : ℝ) ∈ closedSquare (xl (IL k p)) R :=
      mem_square_of_index i₂ _
    have hyL : p.2 k ∈ closedSquare (yl (IL k p)) r := mem_square_of_index i₁ _
    have hxR : p.2 ((k + s + t : ℕ) : ℝ) ∈ closedSquare (xr (IR k p)) R :=
      mem_square_of_index i₂ _
    have hyR : p.2 ((k + s : ℕ) : ℝ) ∈ closedSquare (yr (IR k p)) r := mem_square_of_index i₁ _
    have hshiftL : ‖yl (IL k p) + e - yl (IL k p)‖ ≤ m + 3 * R / ℓ := by
      rw [add_sub_cancel_left]
      rw [show 3 * R / ℓ = 3 * (R / ℓ) by ring]
      have hm : 0 ≤ m := norm_nonneg _
      linarith only [he, div_nonneg hR hℓ₀.le, hm]
    have hshiftR : ‖yr' (IR k p) - yr (IR k p)‖ ≤ m + 3 * R / ℓ := by
      dsimp only [yr', yr, IR]
      rw [rightIndices_middle]
      have h := dyadic_shift_le i₁ (p.2 k) (p.2 ((k + s : ℕ) : ℝ)) e
      rw [norm_sub_rev (p.2 k) (p.2 ((k + s : ℕ) : ℝ))] at h
      change ‖dyadicCenter i₁ (squareIndex i₁ (p.2 k)) + e -
        dyadicCenter i₁ (squareIndex i₁ (p.2 ((k + s : ℕ) : ℝ)))‖ ≤ m + 3 * R / ℓ
      exact h.trans (by
        change m + 2 * r + ‖e‖ ≤ _
        rw [show 3 * R / ℓ = 3 * (R / ℓ) by ring]
        linarith only [hrR', he])
    have hL := neighbour_replacement P η hw.d_pos hw.v_pos.le ξ hξ.toIsWhiteNoise
      (leftNeighbour k t) hlc.1 hlc.2.1 hR hr hrR hℓ₁ hxL hyL m hshiftL p.1
    have hR := neighbour_replacement P η hw.d_pos hw.v_pos.le ξ hξ.toIsWhiteNoise
      (rightNeighbour N k s t) hrc.1 hrc.2.1 hR hr hrR hℓ₁ hxR hyR m hshiftR p.1
    -- The following computation expands the two oriented scores in the cut order.
    have hteL := (leftNeighbour_geometry hk hs hst htN').2.2.1
    have hteR := (rightNeighbour_geometry hk hs hst htN').2.2.1
    have htL : (leftNeighbour k t).stop - (leftNeighbour k t).start = (t : ℝ) := by linarith only [hteL]
    have htR : (rightNeighbour N k s t).stop - (rightNeighbour N k s t).start = (t : ℝ) := by linarith only [hteR]
    dsimp only at hL hR
    rw [htL] at hL
    rw [htR, norm_sub_rev (p.2 ((k + s : ℕ) : ℝ)) (p.2 ((k + s + t : ℕ) : ℝ))] at hR
    have heR : yr' (IR k p) = yl (IL k p) + e := by
      dsimp only [yr', yl, IR, IL]
      rw [rightIndices_middle]
      rfl
    have hraw : sampledExteriorValue η d v ξ N k s t p -
        idealExterior η d v ξ N k s t i₁ i₂ test e p ≤ A k p + B k p +
          ((4 * (ℓ : ℝ) / t) * FM k p + (1 / (ℓ * t)) * (FL k p + FR k p)) +
          68 * R ^ 2 / (ℓ * t) := by
      have hh := add_le_add hL hR
      dsimp only [sampledExteriorValue, idealExterior, A, B, FL, FM, FR, m, test,
        leftNeighbour, rightNeighbour, orientedFree, Bool.false_eq_true, ite_false, ite_true] at hh ⊢
      rw [heR] at hh ⊢
      dsimp only [test, IL, IR, yl] at hh ⊢
      simp only [Bool.false_eq_true, ite_false, ite_true] at hh
      rw [show (4 * ℓ / (t : ℝ)) * ‖p.2 ((k + s : ℕ) : ℝ) - p.2 k‖ ^ 2 =
        4 * ℓ * ‖p.2 ((k + s : ℕ) : ℝ) - p.2 k‖ ^ 2 / (t : ℝ) by ring]
      simp only [div_eq_mul_inv, mul_inv] at hh ⊢
      linarith only [hh]
    exact max_le hraw (by dsimp only [A, B, FL, FM, FR, neighbourDeviation]; positivity)

end KPZ.Room
