module

public import SigmaModel.Proofs.Cal.RestrictedLipschitz.NoiseDensity
public import SigmaModel.Proofs.Cal.RestrictedLipschitz.FibreChange
public import SigmaModel.Proofs.Cal.RestrictedLipschitz.WordEstimates
public import SigmaModel.Proofs.Cal.RestrictedLipschitz.OutsideDensities

/-!
# The output density of one word on the enlarged window

For one outcome word whose patches lie in `K`, the law of the output on `A ⊆ K`, from a fixed
input, has a density in the product of the output spheres which reads the input only near `K`.
It is Lipschitz in the input. Used for `CalRestrictedLipschitz` (P2:L4803–4807).
-/

public section

open MeasureTheory Set SigmaModel.Compact SigmaModel.Hist SigmaModel.HistoryJointLaw
open scoped ENNReal Topology

namespace SigmaModel.CalRestrictedLipschitz

variable {g : Grid} {n P : ℕ} [LinearOrder g.TestLabel] {C c₀ cPath : ℝ}
  {d : StepData g.X g.Y g.Y g.TestLabel n} {φ : ℝ → ℝ} {t : Tests}

/-- The normalized block mean. -/
@[expose] noncomputable def centre (g : Grid) (φ : ℝ → ℝ) (v : Config g.X n) (y : g.Y) : Amb n :=
  hat (g.mean φ v y)

/-- The inputs of the enlarged window: the closure of the fields with all cutoffs positive. -/
@[expose] def core (t : Tests) (n : ℕ) {R : ℕ} [NeZero R] : Set (Config (Site R R) n) :=
  closure {q | q ∈ chart t.τ ∧ ∀ x, 0 < t.χ q x}

/-- The facts on one forward step which are used. -/
structure StepFacts (d : StepData g.X g.Y g.Y g.TestLabel n) (φ : ℝ → ℝ) (t : Tests)
    (C c₀ cPath : ℝ) (P : ℕ) : Prop where
  obs : ∃ (U : Config g.X n → ℝ) (Sc : Config g.Y n → Config g.X n) (θ : ℝ)
    (a : Allocation g), ObservationStep g d φ t U Sc θ a
  prop : RuleProperties d C P c₀ cPath
  smooth : RuleSmooth d C P
  bump : IsBump φ
  valid : t.Valid
  hn : 3 ≤ n
  hR : 3 ≤ g.coarse

/-- The bounds of the noise density at strength `b`. -/
structure NoiseBounds (n : ℕ) (t : Tests) (b Mρ Lρ : ℝ) : Prop where
  pos : ∀ e : Amb n, ‖e‖ = 1 → 0 < noiseZ n t b e
  mem : ∀ e : Amb n, ‖e‖ = 1 → ∀ w, 0 ≤ noiseDens t b e w ∧ noiseDens t b e w ≤ Mρ
  lip : ∀ e e' : Amb n, ‖e‖ = 1 → ‖e'‖ = 1 → ∀ w w' : Sph n,
    |noiseDens t b e w - noiseDens t b e' w'| ≤ Lρ * (‖e - e'‖ + ‖(w : Amb n) - w'‖)

theorem productUnif_probability (I : Type*) [Fintype I] {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (productUnif I n) := by
  have : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  unfold productUnif
  infer_instance

theorem productUnif_openPos (I : Type*) [Fintype I] {n : ℕ} (hn : 2 ≤ n) :
    (productUnif I n).IsOpenPosMeasure := by
  have : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  have : Nontrivial (Amb n) := by
    have : NeZero n := ⟨by omega⟩
    infer_instance
  have : (sphUnif n).IsOpenPosMeasure := by
    unfold sphUnif SigmaModel.normalize
    exact Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  unfold productUnif
  exact Measure.pi.isOpenPosMeasure _

/-! ### The means -/

omit [LinearOrder g.TestLabel] in
private theorem Q_row {φ : ℝ → ℝ} (hφ : ∀ x, 0 ≤ φ x) (y : g.Y) :
    (∀ x, 0 ≤ g.Q φ y x) ∧ ∑ x, g.Q φ y x ≤ 1 := by
  have h0 : ∀ x, 0 ≤ g.raw φ y x := by
    intro x
    unfold Grid.raw
    split
    · exact mul_nonneg (hφ _) (hφ _)
    · exact le_rfl
  have hs : 0 ≤ ∑ z, g.raw φ y z := Finset.sum_nonneg fun x _ => h0 x
  refine ⟨fun x => div_nonneg (h0 x) hs, ?_⟩
  unfold Grid.Q
  rw [← Finset.sum_div]
  exact div_self_le_one _

omit [LinearOrder g.TestLabel] in
theorem mean_sub_le {φ : ℝ → ℝ} (hφ : ∀ x, 0 ≤ φ x) (v v' : Config g.X n) (y : g.Y) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (h : ∀ x, g.index x = y → ‖(v x : Amb n) - v' x‖ ≤ Δ) :
    ‖g.mean φ v y - g.mean φ v' y‖ ≤ Δ := by
  obtain ⟨h0, h1⟩ := Q_row (g := g) hφ y
  unfold Grid.mean
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have h2 : ∀ x ∈ Finset.univ, ‖g.Q φ y x • (v x : Amb n) - g.Q φ y x • (v' x : Amb n)‖ ≤
      g.Q φ y x * Δ := by
    intro x _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (h0 x)]
    by_cases hx : g.index x = y
    · exact mul_le_mul_of_nonneg_left (h x hx) (h0 x)
    · have : g.Q φ y x = 0 := by
        unfold Grid.Q Grid.raw
        rw [ite_eq_right hx, zero_div]
      rw [this, zero_mul, zero_mul]
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left hΔ h1

omit [LinearOrder g.TestLabel] in
private theorem continuous_mean (y : g.Y) : Continuous fun q : Config g.X n => g.mean φ q y :=
  continuous_finsetSum _ fun x _ =>
    (continuous_subtype_val.comp (continuous_apply x)).const_smul (g.Q φ y x)

section

variable (hf : StepFacts d φ t C c₀ cPath P)
include hf

theorem StepFacts.block_eq : d.block = g.index ∧ d.obsBlock = id := by
  obtain ⟨U, Sc, θ, a, h1, h2, -⟩ := hf.obs
  exact ⟨h1, h2⟩

theorem norm_centre {v : Config g.X n} (hv : v ∈ chart t.τ) (y : g.Y) :
    ‖centre g φ v y‖ = 1 := by
  obtain ⟨U, Sc, θ, a, h⟩ := hf.obs
  exact norm_hat_of_ne (mean_ne_zero h hv y)

theorem centre_sub_le {v v' : Config g.X n} (hv : v ∈ chart t.τ) (hv' : v' ∈ chart t.τ)
    (y : g.Y) {Δ : ℝ} (hΔ : 0 ≤ Δ) (h : ∀ x, g.index x = y → ‖(v x : Amb n) - v' x‖ ≤ Δ) :
    ‖centre g φ v y - centre g φ v' y‖ ≤ 2 * Δ := by
  obtain ⟨U, Sc, θ, a, -, -, -, -, -, -, -, hmean, -⟩ := hf.obs
  exact (CompactLocalCentres.hat_lipschitz_half _ _ (hmean v hv y).le (hmean v' hv' y).le).trans
    (mul_le_mul_of_nonneg_left (mean_sub_le hf.bump.nonneg v v' y hΔ h) zero_le_two)

/-- An input of the enlarged window with observations of positive density lies in the support of
the input law of the step. -/
theorem mem_inputSupport {v : Config g.X n} (hv : v ∈ core t n) (hvc : v ∈ chart t.τ)
    (hZ : ∀ y : g.Y, 0 < noiseZ n t d.b (centre g φ v y)) (V : Config g.Y n)
    (hV : ∀ y, 0 < noiseDens t d.b (centre g φ v y) (V y)) :
    ((v, V) : State g.X g.Y n) ∈ d.inputSupport := by
  obtain ⟨U, Sc, θ, a, h⟩ := hf.obs
  have hmz := mean_ne_zero h hvc
  obtain ⟨-, -, -, hchart, -, -, -, -, hcutx, hcuty, -⟩ := h
  have hpos : ∀ y, 0 < t.noiseCut.f ‖(V y : Amb n) - centre g φ v y‖ := by
    intro y
    have h1 := hV y
    unfold noiseDens noiseProfile at h1
    rw [div_pos_iff_of_pos_right (hZ y)] at h1
    exact pos_of_mul_pos_right h1 (Real.exp_pos _).le
  set O : Set (Config g.X n) :=
    {q | ∀ y : g.Y, 0 < t.noiseCut.f ‖(V y : Amb n) - hat (g.mean φ q y)‖} with hO
  have hOv : O ∈ 𝓝 v := by
    have : ∀ y : g.Y, ∀ᶠ q in 𝓝 v, 0 < t.noiseCut.f ‖(V y : Amb n) - hat (g.mean φ q y)‖ := by
      intro y
      have hm : ContinuousAt (fun q : Config g.X n => g.mean φ q y) v :=
        (continuous_mean y).continuousAt
      have hh : ContinuousAt (fun q : Config g.X n => hat (g.mean φ q y)) v := by
        unfold hat
        exact (hm.norm.inv₀ (norm_ne_zero_iff.mpr (hmz y))).smul hm
      have hc : ContinuousAt
          (fun q : Config g.X n => t.noiseCut.f ‖(V y : Amb n) - hat (g.mean φ q y)‖) v :=
        t.noiseCut.smooth.continuous.continuousAt.comp (continuousAt_const.sub hh).norm
      exact hc.eventually (lt_mem_nhds (hpos y))
    exact Filter.eventually_all.mpr this
  have h2 : v ∈ closure ({q | q ∈ chart t.τ ∧ ∀ x, 0 < t.χ q x} ∩ O) := by
    rw [mem_closure_iff_nhds]
    intro s hs
    have h3 := mem_closure_iff_nhds.mp hv _ (Filter.inter_mem hs hOv)
    obtain ⟨q, ⟨hqs, hqO⟩, hq⟩ := h3
    exact ⟨q, hqs, hq, hqO⟩
  unfold StepData.inputSupport
  refine map_mem_closure (f := fun q : Config g.X n => ((q, V) : State g.X g.Y n))
    (continuous_id.prodMk continuous_const) h2 fun q hq => ?_
  obtain ⟨⟨hq1, hq2⟩, hq3⟩ := hq
  have hmem : ((q, V) : State g.X g.Y n) ∈ d.chart := by
    rw [hchart]
    exact hq1
  change 0 < d.inWeight (q, V)
  unfold StepData.inWeight
  rw [ite_eq_left hmem]
  refine mul_pos (Real.exp_pos _) (Finset.prod_pos fun z _ => ?_)
  cases z with
  | inl x =>
    rw [hcutx x _ hmem]
    exact hq2 x
  | inr y =>
    rw [hcuty y _ hmem]
    exact hq3 y

/-- Undoing a run whose moving blocks lie in `K` does not change the observations outside `K`. -/
theorem undoList_obs_off {K : Finset g.Y} (L : List (Attempt d.rules))
    (hL : ∀ a ∈ L, (d.rules a.1).moving ⊆ K) (r : State g.X g.Y n) {y : g.Y} (hy : y ∉ K) :
    (undoList d L r).2 y = r.2 y := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have h1 := ih fun b hb => hL b (List.mem_cons_of_mem a hb)
    rw [← h1]
    obtain ⟨j, _ | mark⟩ := a
    · rfl
    · refine symm_off hf.prop.locality j mark (undoList d L r) (.inr y) fun hm =>
        hy (hL _ List.mem_cons_self ?_)
      have hb : d.blockOf (.inr y) = y := by
        change d.obsBlock y = y
        rw [hf.block_eq.2]
        rfl
      rwa [hb] at hm

/-- States with the same fine field and the same observations in `K` agree on `K`. -/
theorem near_of_obs_eq (K : Finset g.Y) (q : Config g.X n) {z z' : Config g.Y n}
    (h : ∀ y ∈ K, z y = z' y) : Near d K 0 (q, z) (q, z') := by
  intro s hs
  rw [mem_coords] at hs
  cases s with
  | inl x => simp [joinState]
  | inr y =>
    have hb : d.blockOf (.inr y) = y := by
      change d.obsBlock y = y
      rw [hf.block_eq.2]
      rfl
    rw [hb] at hs
    simp [joinState, h y hs]

theorem mem_coords_obs {K : Finset g.Y} {y : g.Y} (hy : y ∈ K) :
    (Sum.inr y : g.X ⊕ g.Y) ∈ coords d K := by
  rw [mem_coords]
  change d.obsBlock y ∈ K
  rw [hf.block_eq.2]
  exact hy

end

/-! ### The density of the output of one word -/

/-- The density, in the output spins, of the output of the word with attempts `L` from the input
`v`, without the noise factors outside `K`. -/
@[expose] noncomputable def kern (d : StepData g.X g.Y g.Y g.TestLabel n) (φ : ℝ → ℝ)
    (t : Tests) (K : Finset g.Y) (L : List (Attempt d.rules))
    (F : Config g.X n ≃ Config g.X n) (v : Config g.X n) (z : Config g.Y n) : ℝ :=
  (∏ y ∈ K, noiseDens t d.b (centre g φ v y) ((undoList d L (F v, z)).2 y)) *
    densList d L (F v, z) *
    (jacList d L (F v, z) / ∫ w, jacList d L (F v, w) ∂productUnif g.Y n)

/-- The density reads the output spins only in `K`. -/
theorem kern_congr_obs (hf : StepFacts d φ t C c₀ cPath P) {K : Finset g.Y}
    {L : List (Attempt d.rules)} {N : ℝ} (hN : 0 ≤ N) (hL : Inside d K N L)
    (F : Config g.X n ≃ Config g.X n) (v : Config g.X n) {z z' : Config g.Y n}
    (h : ∀ y ∈ K, z y = z' y) : kern d φ t K L F v z = kern d φ t K L F v z' := by
  have hnear : Near d K 0 (F v, z) (F v, z') := near_of_obs_eq hf K (F v) h
  have h1 := near_undoList hf.hn hf.prop hf.smooth hN le_rfl L hL hnear
  rw [mul_zero] at h1
  have h2 : ∀ y ∈ K, (undoList d L (F v, z)).2 y = (undoList d L (F v, z')).2 y := by
    intro y hy
    have h3 := h1 _ (mem_coords_obs hf hy)
    rw [norm_le_zero_iff, sub_eq_zero] at h3
    exact Subtype.ext h3
  have h3 := densList_sub_le hf.hn hf.prop hf.smooth hN le_rfl L hL hnear
  have h4 := jacList_sub_le hf.hn hf.prop hf.smooth hN le_rfl L hL hnear
  simp only [mul_zero, zero_mul] at h3 h4
  rw [abs_nonpos_iff, sub_eq_zero] at h3 h4
  unfold kern
  rw [h3, h4, Finset.prod_congr rfl fun y hy => by rw [h2 y hy]]

section

variable (hf : StepFacts d φ t C c₀ cPath P) {L : List (Attempt d.rules)}
  {F : Config g.X n ≃ Config g.X n} {G : Config g.X n → Config g.Y n ≃ Config g.Y n}
  (hFG : ∀ q V, runState (q, V) L = (F q, G q V))
include hf hFG

omit hf [LinearOrder g.TestLabel] in
private theorem undo_eq (q : Config g.X n) (z : Config g.Y n) :
    undoList d L (q, z) = (F.symm q, (G (F.symm q)).symm z) := by
  have h : runState (F.symm q, (G (F.symm q)).symm z) L = (q, z) := by
    rw [hFG, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have := undoList_runState d L (F.symm q, (G (F.symm q)).symm z)
  rwa [h] at this

omit hFG in
private theorem nonempty_sphere : Nonempty (Sph n) := by
  refine ⟨⟨EuclideanSpace.single ⟨0, by have := hf.hn; omega⟩ 1, ?_⟩⟩
  simp

private theorem continuous_F : Continuous F ∧ Continuous F.symm ∧
    Continuous (fun p : Config g.X n × Config g.Y n => G p.1 p.2) := by
  have := nonempty_sphere hf
  obtain ⟨V₀⟩ : Nonempty (Config g.Y n) := inferInstance
  have hr := continuous_runState hf.smooth L
  have h1 : (F : Config g.X n → Config g.X n) = fun q => (runState (q, V₀) L).1 := by
    funext q
    rw [hFG]
  have h2 : (F.symm : Config g.X n → Config g.X n) = fun q => (undoList d L (q, V₀)).1 := by
    funext q
    rw [undo_eq hFG]
  have h3 : (fun p : Config g.X n × Config g.Y n => G p.1 p.2) =
      fun p => (runState p L).2 := by
    funext p
    rw [hFG]
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]
    exact (hr.comp (continuous_id.prodMk continuous_const)).fst
  · rw [h2]
    exact ((continuous_undoList hf.smooth L).comp (continuous_id.prodMk continuous_const)).fst
  · rw [h3]
    exact hr.snd

omit hFG in
private theorem continuous_jac : Continuous (jacList d L) :=
  continuous_jacList hf.prop hf.smooth L

private theorem jac_change (w : d.Word) (hw : w.attempts = L)
    (ψ : State g.X g.Y n → ℝ≥0∞) (hψ : Measurable ψ) :
    ∫⁻ r, ψ r ∂(productUnif g.X n).prod (productUnif g.Y n) =
      ∫⁻ r, ENNReal.ofReal (jacList d L r) * ψ (F.symm r.1, (G (F.symm r.1)).symm r.2)
        ∂(productUnif g.X n).prod (productUnif g.Y n) := by
  have h := lintegral_area_word hf.prop w hψ
  refine h.trans (lintegral_congr fun r => ?_)
  rw [jacobian_eq_jacList, word_undo, hw, undo_eq hFG]

/-- The integral over the observations is an integral over the output spins. -/
theorem lintegral_noise (w : d.Word) (hw : w.attempts = L) {v : Config g.X n}
    (hv : v ∈ chart t.τ) {Mρ Lρ : ℝ} (hq : NoiseBounds n t d.b Mρ Lρ)
    {K A : Finset g.Y} (hAK : A ⊆ K) {N : ℝ} (hN : 0 ≤ N) (hL : Inside d K N L)
    (E : Set (Config A n)) (hE : MeasurableSet E) :
    ∫⁻ V, ENNReal.ofReal (∏ y, noiseDens t d.b (centre g φ v y) (V y)) *
        (ENNReal.ofReal (d.forwardDensity ∅ (v, V) w) *
          E.indicator 1 (Cal.restrictField A (runState (v, V) w.attempts).2))
          ∂productUnif g.Y n =
      ∫⁻ z, ENNReal.ofReal (kern d φ t K L F v z) *
        E.indicator 1 (Cal.restrictField A z) ∂productUnif g.Y n := by
  have hn := hf.hn
  have := productUnif_probability g.X (n := n) (by omega)
  have := productUnif_probability g.Y (n := n) (by omega)
  have := productUnif_openPos g.X (n := n) (by omega)
  have : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  obtain ⟨hFc, hFic, hGc⟩ := continuous_F hf hFG
  have hJc := continuous_jac hf (L := L)
  have hC : 0 ≤ C := zero_le_one.trans hf.prop.positive.1
  have hjpos : ∀ r, 0 < jacList d L r := fun r =>
    (pow_pos (inv_pos.mpr (zero_lt_one.trans_le (one_le_areaBound hC n))) _).trans_le
      (jacList_mem hf.hn hf.prop hf.smooth L r).1
  have hZpos : 0 < ∫ w, jacList d L (F v, w) ∂productUnif g.Y n := by
    have hsupp : Function.support (fun w => jacList d L (F v, w)) = univ :=
      Set.eq_univ_of_forall fun w => (hjpos _).ne'
    refine (integral_pos_iff_support_of_nonneg (fun w => (hjpos _).le)
      ((hJc.comp (Continuous.prodMk_right (F v))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).mpr ?_
    rw [hsupp, measure_univ]
    exact zero_lt_one
  have hdens : Continuous (densList d L) := continuous_densList hf.prop hf.smooth L
  have hρ : ∀ y : g.Y, Continuous (noiseDens t d.b (centre g φ v y)) := fun y =>
    ((continuous_noiseProfile t d.b).comp
      (continuous_subtype_val.sub continuous_const).norm).div_const _
  have hrestr : Measurable (fun z : Config g.Y n => E.indicator (1 : Config A n → ℝ≥0∞)
      (Cal.restrictField A z)) :=
    (measurable_one.indicator hE).comp
      (Measurable.of_eval fun x => measurable_pi_apply (x : g.Y))
  have hundo : Continuous (fun z : Config g.Y n => undoList d L (F v, z)) :=
    (continuous_undoList hf.smooth L).comp (Continuous.prodMk_right (F v))
  have hprod : ∀ s : Finset g.Y, Continuous (fun z : Config g.Y n =>
      ∏ y ∈ s, noiseDens t d.b (centre g φ v y) ((undoList d L (F v, z)).2 y)) := fun s =>
    continuous_finsetProd _ fun y _ => (hρ y).comp ((continuous_apply y).comp hundo.snd)
  set H : Config g.Y n → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (∏ y, noiseDens t d.b (centre g φ v y) ((undoList d L (F v, z)).2 y)) *
      (ENNReal.ofReal (densList d L (F v, z)) * E.indicator 1 (Cal.restrictField A z)) with hH
  have hHm : Measurable H :=
    (hprod Finset.univ).measurable.ennreal_ofReal.mul
      ((hdens.comp (Continuous.prodMk_right (F v))).measurable.ennreal_ofReal.mul hrestr)
  have hLHS : ∀ V, ENNReal.ofReal (∏ y, noiseDens t d.b (centre g φ v y) (V y)) *
      (ENNReal.ofReal (d.forwardDensity ∅ (v, V) w) *
        E.indicator 1 (Cal.restrictField A (runState (v, V) w.attempts).2)) = H (G v V) := by
    intro V
    have h1 : undoList d L (F v, G v V) = (v, V) := by
      rw [← hFG]
      exact undoList_runState d L (v, V)
    rw [hH]
    simp only [h1]
    rw [forwardDensity_eq_densList, hw, hFG]
  simp only [hLHS]
  rw [lintegral_fibre (productUnif g.X n) (productUnif g.Y n) F G hFc hFic.measurable hGc
    (jacList d L) hJc hjpos (fun ψ hψ => jac_change hf hFG w hw ψ hψ) v H hHm]
  -- remove the noise factors outside `K`
  set Z := ∫ w, jacList d L (F v, w) ∂productUnif g.Y n with hZ
  set f : Config g.Y n → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (kern d φ t K L F v z) * E.indicator 1 (Cal.restrictField A z) with hfdef
  have hfm : Measurable f := by
    refine Measurable.mul (Measurable.ennreal_ofReal ?_) hrestr
    exact (((hprod K).mul (hdens.comp (Continuous.prodMk_right (F v)))).mul
      ((hJc.comp (Continuous.prodMk_right (F v))).div_const _)).measurable
  have hoff : ∀ (z : Config g.Y n) (y : g.Y), y ∉ K → (undoList d L (F v, z)).2 y = z y :=
    fun z y hy => undoList_obs_off hf L
      (fun a ha => (hf.prop.locality a.1).1.trans (hL a ha).1) _ hy
  have hloc : ∀ z z' : Config g.Y n, (∀ y ∈ K, z y = z' y) → f z = f z' := by
    intro z z' hzz
    have h5 : E.indicator (1 : Config A n → ℝ≥0∞) (Cal.restrictField A z) =
        E.indicator 1 (Cal.restrictField A z') := by
      congr 1
      funext x
      exact hzz _ (hAK x.2)
    simp only [hfdef, h5, kern_congr_obs hf hN hL F v hzz]
  have hsplit : ∀ z, ENNReal.ofReal (jacList d L (F v, z) / Z) * H z =
      f z * ENNReal.ofReal (∏ y ∈ Kᶜ, noiseDens t d.b (centre g φ v y) (z y)) := by
    intro z
    have h1 : ∏ y, noiseDens t d.b (centre g φ v y) ((undoList d L (F v, z)).2 y) =
        (∏ y ∈ K, noiseDens t d.b (centre g φ v y) ((undoList d L (F v, z)).2 y)) *
          ∏ y ∈ Kᶜ, noiseDens t d.b (centre g φ v y) (z y) := by
      rw [← Finset.prod_mul_prod_compl K]
      congr 1
      exact Finset.prod_congr rfl fun y hy => by rw [hoff z y (Finset.mem_compl.mp hy)]
    have h2 : 0 ≤ ∏ y ∈ K, noiseDens t d.b (centre g φ v y) ((undoList d L (F v, z)).2 y) :=
      Finset.prod_nonneg fun y _ => (hq.mem _ (norm_centre hf hv y) _).1
    have h3 := (densList_mem hf.prop L (F v, z)).1
    have h4 : 0 ≤ jacList d L (F v, z) / Z := div_nonneg (hjpos _).le hZpos.le
    simp only [hH, hfdef, kern, ← hZ]
    rw [h1, ENNReal.ofReal_mul h2, ENNReal.ofReal_mul (mul_nonneg h2 h3), ENNReal.ofReal_mul h2]
    ring
  rw [lintegral_congr hsplit]
  unfold productUnif
  exact lintegral_mul_prod_compl (sphUnif n) K f hfm hloc
    (fun y w => noiseDens t d.b (centre g φ v y) w) (fun y => (hρ y).measurable)
    (fun y w => (hq.mem _ (norm_centre hf hv y) w).1)
    (fun y => (hρ y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun y => by
      simp only [noiseDens]
      rw [integral_div]
      exact div_self (hq.pos _ (norm_centre hf hv y)).ne')

end

end SigmaModel.CalRestrictedLipschitz
