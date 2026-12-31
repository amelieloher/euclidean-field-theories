module

public import SigmaModel.Proofs.Moves.NoiseCandidate.Candidate
public import SigmaModel.Proofs.Moves.NoiseFlow.Drop
public import SigmaModel.Proofs.Compact.Transfer.Penalty
public import SigmaModel.Proofs.Compact.Margins.Distance

/-!
# CompactNoiseCandidate: the noise clauses, the descent and the mass (P2:L1716–1720)

On the closed support the mean has length at least `1/4` and the noise chord lies in
`[δ, 3ν₀]`. On the chart the mean is longer than `3/4`, so the full flow runs, the squared
chord over two drops by `δ² t₀ t / 8` and every other term of the incoming energy is unchanged.
-/

public section

open MeasureTheory SigmaModel.Compact Set

namespace SigmaModel.CompactNoiseCandidate

open SigmaModel.MovesInitialSelectors SigmaModel.PairTrace

variable {n : ℕ} (hn : 3 ≤ n) {φ : ℝ → ℝ} {g : Grid} {δ ν : ℝ} {Y : g.Y}

/-- The closed support. -/
theorem support_rule (hδ : 0 < δ) (hν : 0 < ν) {r : Config g.X n × Config g.Y n}
    {mark : (rule hn g φ δ ν Y).Mark} (h : (r, mark) ∈ (rule hn g φ δ ν Y).support) :
    1 / 4 ≤ ‖g.mean φ r.1 Y‖ ∧ δ ≤ ‖(r.2 Y : Amb n) - hat (g.mean φ r.1 Y)‖ ∧
      ‖(r.2 Y : Amb n) - hat (g.mean φ r.1 Y)‖ ≤ 3 * ν := by
  let m : Config g.X n × Config g.Y n → Amb n := fun r => g.mean φ r.1 Y
  let sq : Config g.X n × Config g.Y n → ℝ := fun r => ‖(r.2 Y : Amb n) - hat (m r)‖ ^ 2
  have hm : Continuous m := (continuous_mean g φ Y).comp continuous_fst
  let F : Set (Config g.X n × Config g.Y n) := {r | 1 / 4 ≤ ‖m r‖}
  have hF : IsClosed F := isClosed_le continuous_const hm.norm
  have hsq : ContinuousOn sq F := by
    intro r hr
    apply ContinuousAt.continuousWithinAt
    have h0 : m r ≠ 0 := by
      intro h0
      have : (1 : ℝ) / 4 ≤ ‖m r‖ := hr
      rw [h0, norm_zero] at this
      norm_num at this
    have h1 : ContinuousAt (fun r => hat (m r)) r :=
      (contDiffAt_hat h0).continuousAt.comp hm.continuousAt
    have h2 : ContinuousAt (fun r : Config g.X n × Config g.Y n => (r.2 Y : Amb n)) r :=
      (continuous_subtype_val.comp ((continuous_apply Y).comp continuous_snd)).continuousAt
    exact (h2.sub h1).norm.pow 2
  have hS : IsClosed (F ∩ sq ⁻¹' Icc (δ ^ 2) (9 * ν ^ 2)) :=
    hsq.preimage_isClosed_of_isClosed hF isClosed_Icc
  have hsub : {z : (Config g.X n × Config g.Y n) × Unit | 0 < weight g φ δ ν Y z.1} ⊆
      Prod.fst ⁻¹' (F ∩ sq ⁻¹' Icc (δ ^ 2) (9 * ν ^ 2)) := by
    intro z hz
    have hz' : 0 < chordWeight δ ν (sq z.1) * meanCut (m z.1) := hz
    have hc : 0 < meanCut (m z.1) := pos_of_mul_pos_right hz' (chordWeight_nonneg _ _ _)
    have hw : 0 < chordWeight δ ν (sq z.1) := pos_of_mul_pos_left hz' (meanCut_nonneg _)
    have h1 : 0 < Real.smoothTransition ((sq z.1 - δ ^ 2) / (3 * δ ^ 2)) :=
      pos_of_mul_pos_left hw (Real.smoothTransition.nonneg _)
    have h2 : 0 < Real.smoothTransition ((9 * ν ^ 2 - sq z.1) / (5 * ν ^ 2)) :=
      pos_of_mul_pos_right hw (Real.smoothTransition.nonneg _)
    have h3 : 0 < (sq z.1 - δ ^ 2) / (3 * δ ^ 2) := by
      by_contra h
      rw [Real.smoothTransition.zero_of_nonpos (not_lt.mp h)] at h1
      exact lt_irrefl _ h1
    have h4 : 0 < (9 * ν ^ 2 - sq z.1) / (5 * ν ^ 2) := by
      by_contra h
      rw [Real.smoothTransition.zero_of_nonpos (not_lt.mp h)] at h2
      exact lt_irrefl _ h2
    have h5 := (div_pos_iff_of_pos_right (by positivity)).mp h3
    have h6 := (div_pos_iff_of_pos_right (by positivity)).mp h4
    refine ⟨?_, by linarith, by linarith⟩
    by_contra hlt
    have hlt' : ‖m z.1‖ ≤ 1 / 4 := (not_le.mp hlt).le
    rw [meanCut_eq_zero hlt'] at hc
    exact lt_irrefl _ hc
  have hmem : (r, mark) ∈ (Prod.fst ⁻¹' (F ∩ sq ⁻¹' Icc (δ ^ 2) (9 * ν ^ 2)) :
      Set ((Config g.X n × Config g.Y n) × Unit)) :=
    closure_minimal hsub (hS.preimage continuous_fst) h
  obtain ⟨h1, h2, h3⟩ := hmem
  refine ⟨h1, ?_, ?_⟩
  · exact (sq_le_sq₀ hδ.le (norm_nonneg _)).mp h2
  · have h4 : sq r ≤ (3 * ν) ^ 2 := by
      have : (3 * ν) ^ 2 = 9 * ν ^ 2 := by ring
      rw [this]
      exact h3
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h4

/-- The drop of the squared noise chord along the path. -/
theorem chord_drop (hδ : 0 < δ) (hν : 0 < ν) (hν1 : 3 * ν < 1)
    {r : Config g.X n × Config g.Y n} (hm : 1 / 2 ≤ ‖g.mean φ r.1 Y‖)
    (hlo : δ ≤ g.noiseChord φ r.1 r.2 Y) (hhi : g.noiseChord φ r.1 r.2 Y ≤ 3 * ν)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    g.noiseChord φ r.1 (tri hn g φ Y (t₀ * t) r).2 Y ^ 2 / 2 -
      g.noiseChord φ r.1 r.2 Y ^ 2 / 2 ≤ -(δ ^ 2 * t₀ / 8 * t) := by
  have hm0 : g.mean φ r.1 Y ≠ 0 := by
    intro h
    rw [h, norm_zero] at hm
    norm_num at hm
  let u : Sph n := ⟨hat (g.mean φ r.1 Y), mem_sphere_zero_iff_norm.mpr (norm_hat hm0)⟩
  have huV : ‖(u : Amb n) - (r.2 Y : Amb n)‖ = g.noiseChord φ r.1 r.2 Y := norm_sub_rev _ _
  have hsqrt : 3 * ν < Real.sqrt 2 := by
    refine hν1.trans ((Real.lt_sqrt zero_le_one).mpr ?_)
    norm_num
  have hdrop := (CompactNoiseFlowDrop.proof n hn δ ν t₀ hδ hν hsqrt t₀_pos t₀_le_log u (r.2 Y)
    (huV ▸ hlo) (huV ▸ hhi)).2 (t₀ * t) (mul_nonneg t₀_pos.le h0)
    (mul_le_of_le_one_right t₀_pos.le h1)
  have hdir : dir hn (g.mean φ r.1 Y) = u := Subtype.ext (dir_coe hn hm0)
  have hflow : ((tri hn g φ Y (t₀ * t) r).2 Y : Amb n) =
      projectedFlow 1 (t₀ * t) u (r.2 Y) := by
    have ht : timeAt g Y (t₀ * t) Y = t₀ * t := ite_eq_left rfl
    rw [tri_snd, ht, spinMap, meanCut_eq_one hm, mul_one, hdir, flowSphere_coe]
  have h2 : g.noiseChord φ r.1 (tri hn g φ Y (t₀ * t) r).2 Y =
      ‖projectedFlow 1 (t₀ * t) u (r.2 Y) - (u : Amb n)‖ := by
    rw [← hflow]
    rfl
  have h3 : g.noiseChord φ r.1 r.2 Y = ‖projectedFlow 1 0 u (r.2 Y) - (u : Amb n)‖ := by
    rw [projectedFlow_zero]
    rfl
  rw [h2, h3]
  refine hdrop.trans (le_of_eq ?_)
  ring

/-- The penalty and the other noise terms do not increase. -/
theorem energy_drop {d : Tests} (hd : d.Valid) (U : Config g.X n → ℝ)
    {r r' : Config g.X n × Config g.Y n} (hfine : r'.1 = r.1)
    (hle : ∀ Z, g.noiseChord φ r'.1 r'.2 Z ≤ g.noiseChord φ r.1 r.2 Z) {a : ℝ}
    (ha : g.noiseChord φ r'.1 r'.2 Y ^ 2 / 2 - g.noiseChord φ r.1 r.2 Y ^ 2 / 2 ≤ -a) :
    g.Aincoming φ d U r' - g.Aincoming φ d U r ≤ -a := by
  have hζ : 0 ≤ d.ζ := hd.2.2.1.le
  have hhδ : 0 < d.h * d.δ := mul_pos hd.1 hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h0 : ∀ (s : Config g.X n × Config g.Y n) Z, 0 ≤ g.noiseChord φ s.1 s.2 Z :=
    fun _ _ => norm_nonneg _
  have hW : g.Wzero φ r'.1 r'.2 - g.Wzero φ r.1 r.2 ≤ -a := by
    unfold Grid.Wzero
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ Y)]
    have hrest : ∑ Z ∈ Finset.univ.erase Y,
        (g.noiseChord φ r'.1 r'.2 Z ^ 2 / 2 - g.noiseChord φ r.1 r.2 Z ^ 2 / 2) ≤ 0 := by
      refine Finset.sum_nonpos fun Z _ => ?_
      have := pow_le_pow_left₀ (h0 r' Z) (hle Z) 2
      linarith
    linarith
  have hN : g.Nzero φ d r'.1 r'.2 ≤ g.Nzero φ d r.1 r.2 :=
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun Z _ => d.penalty_monotone hhδ (h0 r' Z) (hle Z)) hζ
  unfold Grid.Aincoming
  rw [hfine] at hN hW ⊢
  linarith

/-- Everything which the path does to a supported state with a long mean. -/
theorem path_facts (hδ : 0 < δ) (hν : 0 < ν) (hν1 : 3 * ν < 1)
    {r : Config g.X n × Config g.Y n} {mark : (rule hn g φ δ ν Y).Mark}
    (h : (r, mark) ∈ (rule hn g φ δ ν Y).support) (hm : 1 / 2 ≤ ‖g.mean φ r.1 Y‖)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (∀ Z, g.noiseChord φ r.1 (tri hn g φ Y (t₀ * t) r).2 Z ≤ g.noiseChord φ r.1 r.2 Z) ∧
      g.noiseChord φ r.1 (tri hn g φ Y (t₀ * t) r).2 Y ^ 2 / 2 -
        g.noiseChord φ r.1 r.2 Y ^ 2 / 2 ≤ -(δ ^ 2 * t₀ / 8 * t) := by
  obtain ⟨-, hlo, hhi⟩ := support_rule hn hδ hν h
  have hdrop := chord_drop hn hδ hν hν1 hm hlo hhi h0 h1
  refine ⟨fun Z => ?_, hdrop⟩
  by_cases hZ : Z = Y
  · subst hZ
    have h2 : 0 ≤ δ ^ 2 * t₀ / 8 * t :=
      mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) t₀_pos.le) (by norm_num)) h0
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change g.noiseChord φ r.1 (tri hn g φ Z (t₀ * t) r).2 Z ^ 2 ≤
      g.noiseChord φ r.1 r.2 Z ^ 2
    linarith
  · refine le_of_eq ?_
    unfold Grid.noiseChord
    rw [tri_other hn g φ hZ]

variable {d : Tests}

theorem noiseMoves_rule (hd : d.Valid) (hν1 : 3 * d.ν₀ < 1)
    (hmean : ∀ q : Config g.X n, q ∈ chart d.τ → ∀ Z, 3 / 4 < ‖g.mean φ q Z‖) :
    g.NoiseMoves φ d (rule hn g φ d.δ d.ν₀ Y) (d.δ ^ 2 * t₀ / 8) true := by
  have hδ : 0 < d.δ := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hν : 0 < d.ν₀ := hd.2.2.2.2.2.2.1
  intro r mark hs hq
  have hm : 1 / 2 ≤ ‖g.mean φ r.1 Y‖ := by linarith [hmean r.1 hq Y]
  have hlong : ∀ Z, 1 / 2 < ‖g.mean φ r.1 Z‖ := fun Z => by linarith [hmean r.1 hq Z]
  have hmap : (rule hn g φ d.δ d.ν₀ Y).map mark r = tri hn g φ Y (t₀ * 1) r := by
    rw [mul_one, rule_map]
  obtain ⟨hle, hdrop⟩ := path_facts hn hδ hν hν1 hs hm zero_le_one le_rfl
  dsimp only
  rw [hmap]
  refine ⟨hlong, fun _ => ⟨rfl, Y, Finset.mem_singleton_self Y, ?_,
    fun Z hZ => tri_other hn g φ hZ _ r⟩, hle, fun h => absurd rfl h, fun _ t h0 h1 => ?_⟩
  · rw [tri_fst]
    linarith
  · obtain ⟨hle', -⟩ := path_facts hn hδ hν hν1 hs hm h0 h1
    rw [rule_path]
    exact ⟨hlong, fun _ => rfl, hle', fun h => absurd rfl h⟩

/-- The increment of the incoming energy along the path. -/
theorem increment_rule (hd : d.Valid) (hν1 : 3 * d.ν₀ < 1) (U : Config g.X n → ℝ)
    {r : Config g.X n × Config g.Y n} {mark : (rule hn g φ d.δ d.ν₀ Y).Mark}
    (hs : (r, mark) ∈ (rule hn g φ d.δ d.ν₀ Y).support) (hm : 1 / 2 ≤ ‖g.mean φ r.1 Y‖)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    g.Aincoming φ d U (tri hn g φ Y (t₀ * t) r) - g.Aincoming φ d U r ≤
      -(d.δ ^ 2 * t₀ / 8 * t) := by
  have hδ : 0 < d.δ := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hν : 0 < d.ν₀ := hd.2.2.2.2.2.2.1
  obtain ⟨hle, hdrop⟩ := path_facts hn hδ hν hν1 hs hm h0 h1
  exact energy_drop (Y := Y) hd U (tri_fst hn g φ Y _ r) hle hdrop

theorem descends_rule (hd : d.Valid) (hν1 : 3 * d.ν₀ < 1)
    (hmean : ∀ q : Config g.X n, q ∈ chart d.τ → ∀ Z, 3 / 4 < ‖g.mean φ q Z‖)
    (U : Config g.X n → ℝ) :
    (rule hn g φ d.δ d.ν₀ Y).Descends (g.Aincoming φ d U) {r | r.1 ∈ chart d.τ}
      (d.δ ^ 2 * t₀ / 8) := by
  intro r mark hs hq
  have hq' : r.1 ∈ chart d.τ := hq.elim id id
  have hm : 1 / 2 ≤ ‖g.mean φ r.1 Y‖ := by linarith [hmean r.1 hq' Y]
  have hmap : (rule hn g φ d.δ d.ν₀ Y).map mark r = tri hn g φ Y (t₀ * 1) r := by
    rw [mul_one, rule_map]
  rw [hmap]
  refine ⟨hq', hq', ?_⟩
  have h := increment_rule hn hd hν1 U hs hm zero_le_one le_rfl
  linarith

theorem pathDescent_rule (hd : d.Valid) (hν1 : 3 * d.ν₀ < 1)
    (hmean : ∀ q : Config g.X n, q ∈ chart d.τ → ∀ Z, 3 / 4 < ‖g.mean φ q Z‖)
    (U : Config g.X n → ℝ) {b B : ℝ} (hb : 1 ≤ b) (hB : 0 ≤ B) :
    (rule hn g φ d.δ d.ν₀ Y).PathDescent (g.Aincoming φ d U) {r | r.1 ∈ chart d.τ} b B
      (d.δ ^ 2 * t₀ / 8) := by
  intro r mark hs hq t h0 h1
  have hq' : r.1 ∈ chart d.τ := hq.elim id id
  have hm : 1 / 2 ≤ ‖g.mean φ r.1 Y‖ := by linarith [hmean r.1 hq' Y]
  rw [rule_path]
  refine ⟨hq', (increment_rule hn hd hν1 U hs hm h0 h1).trans ?_⟩
  have h2 : 0 ≤ B * b ^ (-1 / 2 : ℝ) * t :=
    mul_nonneg (mul_nonneg hB (Real.rpow_nonneg (zero_le_one.trans hb) _)) h0
  have h3 : d.δ ^ 2 * t₀ / 8 * t ^ 2 ≤ d.δ ^ 2 * t₀ / 8 * t :=
    mul_le_mul_of_nonneg_left (by nlinarith)
      (div_nonneg (mul_nonneg (sq_nonneg _) t₀_pos.le) (by norm_num))
  linarith

/-- On running inputs with chord at least `2δ` the weight is one. -/
theorem mass_rule (hd : d.Valid) (hν : d.ν₀ < d.τ / 32) (hT : (8 * d.T) ^ (1 / p) < d.τ / 32)
    (hmean : ∀ q : Config g.X n, q ∈ chart d.τ → ∀ Z, 3 / 4 < ‖g.mean φ q Z‖)
    {r : Config g.X n × Config g.Y n} (hr : r ∈ g.running φ d)
    (hc : 2 * d.δ ≤ g.noiseChord φ r.1 r.2 Y) :
    1 ≤ (rule hn g φ d.δ d.ν₀ Y).mass r := by
  have hδ : 0 < d.δ := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hν0 : 0 < d.ν₀ := hd.2.2.2.2.2.2.1
  have hτ : 0 < d.τ := hd.2.2.2.2.1
  have hT0 : 0 < d.T := hd.2.2.2.2.2.2.2.1
  have hchart : r.1 ∈ chart d.τ := by
    intro e
    have h1 := CompactMargins.chord_le_of_Ecut r.1 d.rate hr.1 e
    have h2 : (6 * d.T) ^ (1 / p) ≤ (8 * d.T) ^ (1 / p) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num [p])
    exact lt_of_le_of_lt (h1.trans h2) (hT.trans (by linarith))
  have hm : 1 / 2 ≤ ‖g.mean φ r.1 Y‖ := by linarith [hmean r.1 hchart Y]
  have hle : g.noiseChord φ r.1 r.2 Y ≤ 2 * d.ν₀ := hr.2 Y
  have hsq1 : (2 * d.δ) ^ 2 ≤ g.noiseChord φ r.1 r.2 Y ^ 2 :=
    pow_le_pow_left₀ (by positivity) hc 2
  have hsq2 : g.noiseChord φ r.1 r.2 Y ^ 2 ≤ (2 * d.ν₀) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hw : weight g φ d.δ d.ν₀ Y r = 1 := by
    have h1 : 1 ≤ (g.noiseChord φ r.1 r.2 Y ^ 2 - d.δ ^ 2) / (3 * d.δ ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h2 : 1 ≤ (9 * d.ν₀ ^ 2 - g.noiseChord φ r.1 r.2 Y ^ 2) / (5 * d.ν₀ ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    change chordWeight d.δ d.ν₀ (g.noiseChord φ r.1 r.2 Y ^ 2) *
      meanCut (g.mean φ r.1 Y) = 1
    rw [chordWeight, meanCut_eq_one hm, Real.smoothTransition.one_of_one_le h1,
      Real.smoothTransition.one_of_one_le h2, one_mul, one_mul]
  have hmass : (rule hn g φ d.δ d.ν₀ Y).mass r = weight g φ d.δ d.ν₀ Y r := by
    change ∫ _ : Unit, weight g φ d.δ d.ν₀ Y r ∂Measure.dirac () = _
    rw [integral_dirac]
  rw [hmass, hw]

end SigmaModel.CompactNoiseCandidate
