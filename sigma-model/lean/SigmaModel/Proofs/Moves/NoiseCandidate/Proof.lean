module

public import SigmaModel.Proofs.Moves.NoiseCandidate.Noise
public import SigmaModel.Proofs.Moves.NoiseCandidate.Transport
public import SigmaModel.Proofs.Moves.MeanTransport.Margin

/-!
# CompactNoiseCandidate (P2:L1716–1720, L973–978, L1769)

The rule of the block `Y` is the flow of its observation towards its block mean for the time
`1/2`, with one mark and a smooth weight in the noise chord and the mean length. The constants
are `m = 1`, `c = δ²/16`, and `B` from the bounds of the maps, the weight and the area Jacobian.
-/

public section

open MeasureTheory SigmaModel.Compact Set

namespace SigmaModel.CompactNoiseCandidate

open SigmaModel.MovesMixture

variable {n : ℕ} (hn : 3 ≤ n) {φ : ℝ → ℝ} (hφ : IsBump φ) {δ ν : ℝ}

/-! ### Matches -/

include hφ in
theorem agree_tri {g g' : Grid} (hg : g.Legal) (hg' : g'.Legal)
    {A : Finset g.Y} {A' : Finset g'.Y} {S : ℕ} {m : Match A A' S}
    (P : RulePatchMap g.index id g'.index id m) (hP : P.GridOffsets)
    (Y : neighbourhood A S) (η : ℝ) {r : Config g.X n × Config g.Y n}
    {r' : Config g'.X n × Config g'.Y n} (h : P.agree r r') :
    P.agree (tri hn g φ Y.1 η r) (tri hn g' φ (m.equiv Y).1 η r') := by
  refine ⟨h.1, fun y => ?_⟩
  have hy : (P.observation y).1 = (m.equiv ⟨y.1, y.2⟩).1 := P.obs_block y
  have hm : g.mean φ r.1 y.1 = g'.mean φ r'.1 (m.equiv ⟨y.1, y.2⟩).1 :=
    mean_match hφ hg hg' P hP ⟨y.1, y.2⟩ h.1
  have ht : timeAt g Y.1 η y.1 = timeAt g' (m.equiv Y).1 η (m.equiv ⟨y.1, y.2⟩).1 := by
    have he : (m.equiv ⟨y.1, y.2⟩).1 = (m.equiv Y).1 ↔ y.1 = Y.1 := by
      rw [Subtype.val_inj, m.equiv.apply_eq_iff_eq, Subtype.ext_iff]
    unfold timeAt
    simp only [he]
  rw [tri_snd, tri_snd, hy, ← hm, ← ht, h.2 y, hy]

include hφ in
theorem rulesAgree_rule {g g' : Grid} (hg : g.Legal) (hg' : g'.Legal)
    {A : Finset g.Y} {A' : Finset g'.Y} {S : ℕ} {m : Match A A' S}
    (P : RulePatchMap g.index id g'.index id m) (hP : P.GridOffsets)
    (Y : neighbourhood A S) :
    P.rulesAgree (rule (n := n) hn g φ δ ν Y.1) (rule hn g' φ δ ν (m.equiv Y).1) true := by
  have hmem : ∀ x : neighbourhood A S, x.1 ∈ ({Y.1} : Finset g.Y) ↔
      (m.equiv x).1 ∈ ({(m.equiv Y).1} : Finset g'.Y) := fun x => by
    rw [Finset.mem_singleton, Finset.mem_singleton, Subtype.val_inj, Subtype.val_inj,
      m.equiv.apply_eq_iff_eq]
  refine ⟨Finset.singleton_subset_iff.mpr Y.2, Finset.singleton_subset_iff.mpr (m.equiv Y).2,
    hmem, hmem, Homeomorph.refl Unit, MeasurePreserving.id _, fun _ => rfl, fun r r' h => ?_⟩
  refine ⟨rfl, fun mark => ⟨?_, agree_tri hn hφ hg hg' P hP Y t₀ h, ?_, fun _ t _ _ => ?_⟩⟩
  · have hm : g.mean φ r.1 Y.1 = g'.mean φ r'.1 (m.equiv Y).1 :=
      mean_match hφ hg hg' P hP Y h.1
    have hv : r.2 Y.1 = r'.2 (m.equiv Y).1 :=
      (h.2 ⟨Y.1, Y.2⟩).trans (congrArg r'.2 (P.obs_block ⟨Y.1, Y.2⟩))
    change weightForm δ ν (g.mean φ r.1 Y.1) (r.2 Y.1) =
      weightForm δ ν (g'.mean φ r'.1 (m.equiv Y).1) (r'.2 (m.equiv Y).1)
    rw [hm, hv]
  · rw [rule_map_symm, rule_map_symm]
    exact agree_tri hn hφ hg hg' P hP Y (-t₀) h
  · exact agree_tri hn hφ hg hg' P hP Y (t₀ * t) h

/-! ### Symmetries -/

include hφ in
theorem tri_symmetry {g : Grid} (hg : g.Legal) (hr : g.remainder = 0) {σ : g.Y ≃ g.Y}
    {f : g.X ≃ g.X} (h : g.Symmetry σ f) (Y : g.Y) (η : ℝ)
    (r : Config g.X n × Config g.Y n) :
    tri hn g φ (σ Y) η (r.1 ∘ f.symm, r.2 ∘ σ.symm) =
      ((tri hn g φ Y η r).1 ∘ f.symm, (tri hn g φ Y η r).2 ∘ σ.symm) := by
  refine Prod.ext rfl (funext fun Z => ?_)
  have hm : g.mean φ r.1 (σ.symm Z) = g.mean φ (r.1 ∘ f.symm) Z := by
    have := mean_symmetry hφ hg hr h r.1 (σ.symm Z)
    rwa [σ.apply_symm_apply] at this
  have ht : timeAt g (σ Y) η Z = timeAt g Y η (σ.symm Z) := by
    unfold timeAt
    simp only [σ.symm_apply_eq]
  change spinMap hn (timeAt g (σ Y) η Z) (g.mean φ (r.1 ∘ f.symm) Z) (r.2 (σ.symm Z)) =
    spinMap hn (timeAt g Y η (σ.symm Z)) (g.mean φ r.1 (σ.symm Z)) (r.2 (σ.symm Z))
  rw [ht, hm]

include hφ in
theorem ruleCarried_rule {g : Grid} (hg : g.Legal) (hr : g.remainder = 0) {σ : g.Y ≃ g.Y}
    {f : g.X ≃ g.X} (h : g.Symmetry σ f) (Y : g.Y) :
    RuleCarried σ f σ true (rule (n := n) hn g φ δ ν Y) (rule hn g φ δ ν (σ Y)) := by
  refine ⟨(Finset.map_singleton σ.toEmbedding Y).symm,
    (Finset.map_singleton σ.toEmbedding Y).symm, Homeomorph.refl Unit, MeasurePreserving.id _,
    fun _ => rfl, fun r => ⟨rfl, fun mark => ⟨?_, ?_, fun _ t _ _ => ?_⟩⟩⟩
  · have hm : g.mean φ (r.1 ∘ f.symm) (σ Y) = g.mean φ r.1 Y :=
      (mean_symmetry hφ hg hr h r.1 Y).symm
    have hv : (r.2 ∘ σ.symm) (σ Y) = r.2 Y := congrArg r.2 (σ.symm_apply_apply Y)
    change weightForm δ ν (g.mean φ (r.1 ∘ f.symm) (σ Y)) ((r.2 ∘ σ.symm) (σ Y)) =
      weightForm δ ν (g.mean φ r.1 Y) (r.2 Y)
    rw [hm, hv]
  · exact tri_symmetry hn hφ hg hr h Y t₀ r
  · exact tri_symmetry hn hφ hg hr h Y (t₀ * t) r

end SigmaModel.CompactNoiseCandidate

namespace SigmaModel

open SigmaModel.Compact SigmaModel.CompactNoiseCandidate SigmaModel.MovesMixture

theorem CompactNoiseCandidate.proof : CompactNoiseCandidate.Stmt := by
  intro n hn φ hφ L hL
  obtain ⟨τ₀, hτ₀, hτ₁, hmargin⟩ := CompactChartMeanMargin.proof φ hφ L hL
  refine ⟨τ₀, hτ₀, hτ₁, fun d hd hτ hν hT => ?_⟩
  have hδ : 0 < d.δ := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hν1 : 3 * d.ν₀ < 1 := by
    have := hd.2.2.2.2.2.1
    linarith
  obtain ⟨C₁, hC₁, hjets⟩ := exists_jets hn hφ hL 10
  obtain ⟨C₂, hC₂, hwjets⟩ := exists_weight_jets (n := n) hφ hL d.δ d.ν₀ 9
  obtain ⟨A, hA, hjac⟩ := exists_areaJac_bound hn
  let B := C₁ + C₂ + A
  have hB1 : 1 ≤ B := by
    change 1 ≤ C₁ + C₂ + A
    linarith
  have hB₁ : C₁ ≤ B := by
    change C₁ ≤ C₁ + C₂ + A
    linarith
  have hB₂ : C₂ ≤ B := by
    change C₂ ≤ C₁ + C₂ + A
    linarith
  have hBA : A ≤ B := by
    change A ≤ C₁ + C₂ + A
    linarith
  have hc : 0 < d.δ ^ 2 * t₀ / 8 := div_pos (mul_pos (pow_pos hδ 2) t₀_pos) (by norm_num)
  refine ⟨B, 1, d.δ ^ 2 * t₀ / 8, hB1, one_pos, hc,
    fun g Y => rule hn g φ d.δ d.ν₀ Y, fun g hg hgL Y => ?_,
    fun g g' hg hg' _ _ A A' S m P hP Y => rulesAgree_rule hn hφ hg hg' P hP Y,
    fun g hg _ hr σ f h Y => ruleCarried_rule hn hφ hg hr h Y⟩
  have hL' : 10 ≤ g.L := hgL ▸ hL
  have hmean : ∀ q : Config g.X n, q ∈ chart d.τ → ∀ Z, 3 / 4 < ‖g.mean φ q Z‖ :=
    fun q hq => hmargin g hg hgL n hn q fun e => (hq e).trans_le hτ
  have harea : ∀ η : ℝ, |η| ≤ t₀ → ∀ q, B⁻¹ ≤ areaJac (stateMap (tri hn g φ Y η)) q ∧
      areaJac (stateMap (tri hn g φ Y η)) q ≤ B := by
    intro η hη q
    obtain ⟨h1, h2⟩ := hjac φ hφ g hg hL' Y η hη q
    exact ⟨(inv_anti₀ (lt_of_lt_of_le one_pos hA) hBA).trans h1, h2.trans hBA⟩
  have hsmooth : (rule (n := n) hn g φ d.δ d.ν₀ Y).SmoothMaps B := by
    refine smoothMaps_rule hn (fun η hη => ?_) harea fun k => ?_
    · exact smoothBound_of_le (hjets g hg hgL Y η hη) hB₁
    · obtain ⟨D, -, h⟩ := exists_jets hn hφ hL k
      exact ⟨D, fun η hη => h g hg hgL Y η hη⟩
  have hweight : (rule (n := n) hn g φ d.δ d.ν₀ Y).WeightBounds 1 B := by
    refine weightBounds_rule hn hB1 (smoothBound_of_le (hwjets g hg hgL Y) hB₂) fun k => ?_
    obtain ⟨D, -, h⟩ := exists_weight_jets (n := n) hφ hL d.δ d.ν₀ k
    exact ⟨D, h g hg hgL Y⟩
  refine ⟨⟨isSelector_rule hn g φ, local_rule hn g φ, blockMaps_rule hn g φ,
      rotationEquivariant_rule hn g φ, hsmooth, hweight, Finset.mem_singleton_self Y,
      Finset.singleton_subset_iff.mpr (mem_ball_self g Y 0),
      Finset.singleton_subset_iff.mpr (mem_ball_self g Y 0)⟩,
    pathMaps_rule hn hB1 (fun η hη q => (harea η hη q).2), fun _ => rfl, fun _ _ _ => rfl,
    noiseMoves_rule hn hd hν1 hmean, fun U => ⟨descends_rule hn hd hν1 hmean U,
      fun b hb => pathDescent_rule hn hd hν1 hmean U hb (zero_le_one.trans hB1)⟩,
    fun r hr h2 => mass_rule hn hd hν hT hmean hr h2⟩

end SigmaModel
