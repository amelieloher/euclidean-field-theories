module

public import SigmaModel.Proofs.Bg.Sphere.Zonal.Smoothing
public import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.DilationProduct
public import SigmaModel.Proofs.Hist.Smooth.Jets
public import SigmaModel.Proofs.Lift.FlatScore.RotationPullback
public import SigmaModel.Proofs.Spin.Smoothing.Averaging
public import SigmaModel.Proofs.Spin.Smoothing.Patch
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback

/-!
# `CompactReplacementWeights`: the smoothed indicator of a set of fields (P2:L1736–1740)

`weight a K z` is the zonal average, at smoothing radius `a / 2`, of the indicator of `K`. It reads
`K` within distance `a` of `z` only: it has full weight where the whole `a`-neighbourhood lies in
`K`, it is positive only near `K`, and if `K` reads only the sites in the range of an injective map
`ι`, then the derivative bounds depend on the number of these sites and on `a` only.

The private lemma `zonal_jets` repeats the proof of
`SigmaModel.CompactObservationSelectors.zonalAverage_smoothBound` of this repository
(`SigmaModel/Proofs/Moves/ObservationSelectors/Smoothing.lean`).
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Bg Set Filter
open SigmaModel.LiftFlatScore

namespace SigmaModel.CompactReplacementWeights

variable {n : ℕ} {X X' Y : Type*} [Fintype X] [Fintype X'] [Fintype Y]

/-- The average of the indicator of `K` over caps of radius `a` about the spins of `z`. -/
@[expose] noncomputable def weight (a : ℝ) (K : Set (Config X n)) (z : Config X n) : ℝ :=
  zonalAverage (a / 2) (K.indicator (1 : Config X n → ℝ)) z

omit [Fintype X] in
private theorem indicator_bounds (K : Set (Config X n)) (p : Config X n) :
    0 ≤ K.indicator (1 : Config X n → ℝ) p ∧ K.indicator (1 : Config X n → ℝ) p ≤ 1 := by
  by_cases h : p ∈ K <;> simp [h]

private theorem weight_eq_integral {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (K : Set (Config X n))
    (z : Config X n) :
    weight a K z = ∫ v, K.indicator 1 v ∂ZonalWeighted.zonalProductLaw z (a / 2) :=
  ZonalWeighted.zonalAverage_eq_integral z (half_pos ha) (by linarith) _

/-- The smoothing law at `z` lives on the `a`-neighbourhood of `z`. -/
private theorem ae_near (hn : 0 < n) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (z : Config X n) :
    ∀ᵐ v ∂ZonalWeighted.zonalProductLaw z (a / 2), ∀ x, ‖(v x : Amb n) - z x‖ ≤ a := by
  have hε : 0 < a / 2 := half_pos ha
  have hε' : a / 2 ≤ 1 / 2 := by linarith
  rw [ZonalWeighted.zonalProductLaw_withDensity z hε hε']
  have hd : Continuous fun v : Config X n => ∏ x, zonalDensity (a / 2) (z x) (v x) :=
    continuous_finsetProd _ fun x _ =>
      (ZonalWeighted.continuous_zonalDensity (z x) (a / 2)).comp (continuous_apply x)
  refine (ae_withDensity_iff hd.measurable.ennreal_ofReal).mpr ?_
  filter_upwards with v hv x
  by_contra! hg
  have hg' : 2 * (a / 2) < dist (z x) (v x) := by
    have h : dist (z x) (v x) = ‖(v x : Amb n) - z x‖ := by
      rw [Subtype.dist_eq, dist_eq_norm']
    rw [h]
    linarith
  have h0 := ((ZonalDensity.proof n hn (a / 2) hε hε' (z x)).2.2.2 (v x)).2.2.1 hg'
  exact hv (by rw [Finset.prod_eq_zero (Finset.mem_univ x) h0, ENNReal.ofReal_zero])

theorem weight_nonneg {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (K : Set (Config X n))
    (z : Config X n) : 0 ≤ weight a K z := by
  rw [weight_eq_integral ha ha1]
  exact integral_nonneg fun v => (indicator_bounds K v).1

theorem weight_le_one {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {K : Set (Config X n)}
    (hK : MeasurableSet K) (z : Config X n) : weight a K z ≤ 1 := by
  rw [weight_eq_integral ha ha1]
  have := ZonalWeighted.zonalProductLaw_probability z (half_pos ha)
    (show a / 2 ≤ 1 / 2 by linarith)
  have hint : Integrable (K.indicator (1 : Config X n → ℝ))
      (ZonalWeighted.zonalProductLaw z (a / 2)) :=
    (integrable_const 1).indicator hK
  refine (integral_mono hint (integrable_const 1) fun v => (indicator_bounds K v).2).trans ?_
  simp

theorem weight_rot (hn : 0 < n) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {K : Set (Config X n)}
    (hK : MeasurableSet K)
    (hinv : ∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) (p : Config X n), rotConfig g p ∈ K ↔ p ∈ K)
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (z : Config X n) :
    weight a K (rotConfig g z) = weight a K z :=
  SpinSmoothing.zonalAverage_invariant hn (half_pos ha) (show a / 2 ≤ 1 / 2 by linarith)
    (measurable_one.indicator hK).stronglyMeasurable
    (fun q g => by
      by_cases h : q ∈ K
      · rw [indicator_of_mem h, indicator_of_mem ((hinv g q).mpr h)]
        rfl
      · rw [indicator_of_notMem h, indicator_of_notMem (mt (hinv g q).mp h)]) z g

theorem weight_eq_one {a : ℝ} (hn : 0 < n) (ha : 0 < a) (ha1 : a ≤ 1) {K : Set (Config X n)}
    (z : Config X n) (h : ∀ p : Config X n, (∀ x, ‖(p x : Amb n) - z x‖ ≤ a) → p ∈ K) :
    weight a K z = 1 := by
  rw [weight_eq_integral ha ha1]
  have := ZonalWeighted.zonalProductLaw_probability z (half_pos ha)
    (show a / 2 ≤ 1 / 2 by linarith)
  have he : K.indicator (1 : Config X n → ℝ) =ᵐ[ZonalWeighted.zonalProductLaw z (a / 2)]
      fun _ => 1 :=
    (ae_near hn ha ha1 z).mono fun v hv => by rw [indicator_of_mem (h v hv)]; rfl
  rw [integral_congr_ae he]
  simp

theorem near_of_weight_ne_zero (hn : 0 < n) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    {K : Set (Config X n)} {z : Config X n} (h : weight a K z ≠ 0) :
    ∃ p ∈ K, ∀ x, ‖(p x : Amb n) - z x‖ ≤ a := by
  by_contra hc
  apply h
  rw [weight_eq_integral ha ha1]
  refine integral_eq_zero_of_ae ((ae_near hn ha ha1 z).mono fun v hv => ?_)
  exact indicator_of_notMem (fun hmem => hc ⟨v, hmem, hv⟩) _

/-- A point in the closed support is within `2a` of `K`. -/
theorem near_of_mem_closure (hn : 0 < n) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    {K : Set (Config X n)} {z : Config X n} (h : z ∈ closure {z | 0 < weight a K z}) :
    ∃ p ∈ K, ∀ x, ‖(p x : Amb n) - z x‖ ≤ 2 * a := by
  have ho : IsOpen {w : Config X n | ∀ x, ‖(w x : Amb n) - z x‖ < a} := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun x => isOpen_lt
      (((continuous_subtype_val.comp (continuous_apply x)).sub continuous_const).norm)
      continuous_const
  obtain ⟨w, hw, hpos⟩ := mem_closure_iff.mp h _ ho (fun x => by simpa using ha)
  obtain ⟨p, hp, hpw⟩ := near_of_weight_ne_zero hn ha ha1 (ne_of_gt hpos)
  refine ⟨p, hp, fun x => ?_⟩
  have h1 := norm_sub_le_norm_sub_add_norm_sub (p x : Amb n) (w x) (z x)
  have h2 := hpw x
  have h3 := hw x
  linarith

/-! ### Sets that read finitely many sites -/

omit [Fintype X] in
private theorem indicator_eq_extend (hn : 0 < n) {ι : Y → X} (hι : Function.Injective ι)
    {K : Set (Config X n)} (hK : MeasurableSet K)
    (hread : ∀ p p' : Config X n, p ∘ ι = p' ∘ ι → (p ∈ K ↔ p' ∈ K)) :
    ∃ G : Config Y n → ℝ, Measurable G ∧ (∀ u, |G u| ≤ 1) ∧
      K.indicator (1 : Config X n → ℝ) = fun p => G (p ∘ ι) := by
  have e₀ : Sph n := ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩
  have hext : Measurable fun u : Config Y n => Function.extend ι u fun _ => e₀ := by
    refine Measurable.of_eval fun x => ?_
    by_cases h : ∃ y, ι y = x
    · obtain ⟨y, rfl⟩ := h
      simpa only [hι.extend_apply] using measurable_pi_apply y
    · simp only [Function.extend_apply' _ _ _ h, measurable_const]
  refine ⟨fun u => K.indicator 1 (Function.extend ι u fun _ => e₀),
    (measurable_one.indicator hK).comp hext, fun u => ?_, funext fun p => ?_⟩
  · rw [abs_of_nonneg (indicator_bounds K _).1]
    exact (indicator_bounds K _).2
  have h : Function.extend ι (p ∘ ι) (fun _ => e₀) ∘ ι = p ∘ ι :=
    Function.extend_comp hι _ _
  have := hread _ _ h
  by_cases hp : p ∈ K
  · simp only [indicator_of_mem hp, indicator_of_mem (this.mpr hp), Pi.one_apply]
  · simp only [indicator_of_notMem hp, indicator_of_notMem (mt this.mp hp)]

/-- Two sets which read corresponding sites in the same way give the same weight. -/
theorem weight_relabel (hn : 0 < n) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    {ι : Y → X} (hι : Function.Injective ι) {ι' : Y → X'} (hι' : Function.Injective ι')
    {K : Set (Config X n)} (hK : MeasurableSet K) {K' : Set (Config X' n)}
    (hK' : MeasurableSet K')
    (hread : ∀ p p' : Config X n, p ∘ ι = p' ∘ ι → (p ∈ K ↔ p' ∈ K))
    (hread' : ∀ p p' : Config X' n, p ∘ ι' = p' ∘ ι' → (p ∈ K' ↔ p' ∈ K'))
    (hKK : ∀ (p : Config X n) (p' : Config X' n), p ∘ ι = p' ∘ ι' → (p ∈ K ↔ p' ∈ K'))
    {z : Config X n} {z' : Config X' n} (hz : z ∘ ι = z' ∘ ι') :
    weight a K z = weight a K' z' := by
  obtain ⟨G, hG, -, hGK⟩ := indicator_eq_extend hn hι hK hread
  obtain ⟨G', hG', -, hGK'⟩ := indicator_eq_extend hn hι' hK' hread'
  have hGG : G = G' := by
    funext u
    have e₀ : Sph n := ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩
    let p : Config X n := Function.extend ι u fun _ => e₀
    let p' : Config X' n := Function.extend ι' u fun _ => e₀
    have h : p ∘ ι = u := Function.extend_comp hι _ _
    have h' : p' ∘ ι' = u := Function.extend_comp hι' _ _
    have he := hKK p p' (h.trans h'.symm)
    have e1 : G u = K.indicator 1 p := by rw [congrFun hGK p, h]
    have e2 : G' u = K'.indicator 1 p' := by rw [congrFun hGK' p', h']
    rw [e1, e2]
    by_cases hp : p ∈ K
    · simp only [indicator_of_mem hp, indicator_of_mem (he.mp hp), Pi.one_apply]
    · simp only [indicator_of_notMem hp, indicator_of_notMem (mt he.mpr hp)]
  have hε : 0 < a / 2 := half_pos ha
  have hε' : a / 2 ≤ 1 / 2 := by linarith
  have h1 := SpinSmoothing.zonalAverage_restrict ⟨ι, hι⟩ hε hε' hG.stronglyMeasurable z
  have h2 := SpinSmoothing.zonalAverage_restrict ⟨ι', hι'⟩ hε hε' hG'.stronglyMeasurable z'
  unfold weight
  rw [hGK, hGK']
  refine h1.trans (Eq.trans ?_ h2.symm)
  rw [hGG]
  exact congrArg _ hz

/-! ### Derivative bounds -/

private theorem hat_smoothOn :
    ContDiffOn ℝ (⊤ : ℕ∞) (hat : Amb n → Amb n) ({0}ᶜ : Set (Amb n)) := by
  have h : ∀ v ∈ ({0}ᶜ : Set (Amb n)), v ≠ 0 := fun _ h => h
  exact ((contDiffOn_id.norm ℝ h).inv fun v hv => norm_ne_zero_iff.mpr (h v hv)).smul
    contDiffOn_id

private theorem norm_hat {v : Amb n} (h : v ≠ 0) : ‖hat v‖ = 1 := by
  rw [hat, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- Ambient jets of a zonal average of a bounded test: polynomial in the number of sites. -/
private theorem zonal_jets (hn : 0 < n) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z : Type) [Fintype Z] (ε : ℝ) (F : Config Z n → ℝ),
      0 < ε → ε ≤ 1 / 2 → StronglyMeasurable F → (∀ q, ‖F q‖ ≤ 1) →
      smoothBound (zonalAverage ε F) m (C * (1 + Fintype.card Z) ^ m / ε ^ m) := by
  classical
  obtain ⟨A, hA, hjet⟩ :=
    HistoryRuleSmooth.exists_sitewise_jet_bound (hat : Amb n → Amb n) hat_smoothOn m
  obtain ⟨W, hW, hsm⟩ := ZonalSmoothing.proof n hn
  let D := 1 + ∑ k ∈ Finset.range (m + 1), W k
  let C₀ := 1 + (Fintype.card (RotPlane n) : ℝ) * (2 ^ m) ^ 2 * A ^ 2
  have hD : 0 < D :=
    (zero_lt_one' ℝ).trans_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => (hW _).le))
  have hC₀ : 1 ≤ C₀ := le_add_of_nonneg_right (by positivity)
  refine ⟨D * C₀ ^ m, mul_pos hD (pow_pos (zero_lt_one.trans_le hC₀) _), ?_⟩
  intro Z _ ε F hε hε' hF hbound
  obtain ⟨G, hG, hEq, hword⟩ := hsm ε 1 F hε hε' zero_le_one hF hbound
  let Q : (Z → Amb n) → Z → Amb n := fun v x => hat (v x)
  have hQs : ContDiffOn ℝ (⊤ : ℕ∞) Q (ambientChart (univ : Set (Config Z n))) :=
    contDiffOn_pi.mpr fun x => hat_smoothOn.comp
      (ContinuousLinearMap.proj x : (Z → Amb n) →L[ℝ] Amb n).contDiff.contDiffOn
      fun _ hv => hv.1 x
  have hEqOn : EqOn (normalizedExtension (zonalAverage ε F)) (G ∘ Q)
      (ambientChart (univ : Set (Config Z n))) := by
    intro v hv
    rw [normalizedExtension, dite_eq_left hv.1, ← hEq]
    rfl
  refine ⟨(hG.comp_contDiffOn hQs).congr hEqOn, fun q j hj => ?_⟩
  let v : Z → Amb n := fun x => (q x : Amb n)
  have hv : v ∈ ambientChart (univ : Set (Config Z n)) :=
    CompactLocalCentres.ambientChart_coe univ q (mem_univ _)
  have hqh : Q v = v := by
    funext x
    change ‖(q x : Amb n)‖⁻¹ • (q x : Amb n) = (q x : Amb n)
    rw [norm_eq_of_mem_sphere, inv_one, one_smul]
  have hU : ∀ᶠ w in nhds v, w ∈ ambientChart (univ : Set (Config Z n)) :=
    (CompactLocalCentres.isOpen_ambientChart univ isOpen_univ).mem_nhds hv
  have hQa (x : Z) : JetAt m (fun w => Q w x) v A :=
    ⟨((contDiffOn_pi.mp hQs x).contDiffAt hU).of_le (by simp),
      hjet Z v (fun i => norm_eq_of_mem_sphere (q i)) x⟩
  have hεm : 0 < ε ^ m := pow_pos hε m
  have hR := scaled_rotation_pullback Q G (p := v) m (A := A) (g := 1)
    (B := D / ε ^ m) hA one_pos (by positivity) hQa
    (fun i j _ hj => by simpa only [one_mul] using (hQa i).norm_le j hj)
    hG (hU.mono fun w hw x => norm_hat (hw.1 x)) ?_
  · have he : normalizedExtension (zonalAverage ε F) =ᶠ[nhds v] G ∘ Q :=
      Filter.eventually_of_mem hU hEqOn
    change ‖iteratedFDeriv ℝ j (normalizedExtension (zonalAverage ε F)) v‖ ≤ _
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
    refine (hR.norm_le j hj).trans ?_
    have hcard : 1 + (Fintype.card (Z × RotPlane n) : ℝ) * (2 ^ m) ^ 2 * A ^ 2
        ≤ C₀ * (1 + Fintype.card Z) := by
      rw [Fintype.card_prod, Nat.cast_mul]
      dsimp [C₀]
      nlinarith [show 0 ≤ (Fintype.card Z : ℝ) by positivity,
        show 0 ≤ (Fintype.card (RotPlane n) : ℝ) * (2 ^ m : ℝ) ^ 2 * A ^ 2 by positivity]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcard m)
      (by positivity)).trans_eq ?_
    rw [mul_pow]
    ring
  · intro w hw hl
    rw [hqh, one_pow, div_one]
    refine (hword w hw q).trans ?_
    have hWD : W w.length ≤ D := by
      have h := Finset.single_le_sum (f := W) (fun k _ => (hW k).le)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
      dsimp [D]
      linarith
    have hεm' : ε ^ m ≤ ε ^ w.length :=
      pow_le_pow_of_le_one hε.le (hε'.trans (by norm_num)) hl
    rw [mul_one]
    exact div_le_div_of_nonneg_left (hW _).le hεm hεm' |>.trans
      (div_le_div_of_nonneg_right hWD hεm.le)

/-- A jet bound is kept when the field is read through a map of sites. -/
theorem smoothBound_comap {Z W E : Type*} [Fintype Z] [Fintype W] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ι : W → Z) {F : Config W n → E} {m : ℕ} {C : ℝ}
    (h : smoothBound F m C) : smoothBound (fun q : Config Z n => F (q ∘ ι)) m C := by
  let L : (Z → Amb n) →L[ℝ] (W → Amb n) := CompactLocalCentres.readSites ι
  let UZ := ambientChart (univ : Set (Config Z n))
  let UW := ambientChart (univ : Set (Config W n))
  have hZ : IsOpen UZ := CompactLocalCentres.isOpen_ambientChart univ isOpen_univ
  have hW : IsOpen UW := CompactLocalCentres.isOpen_ambientChart univ isOpen_univ
  have hmaps : MapsTo L UZ UW := fun v hv =>
    ⟨fun y => by simpa [L] using hv.1 (ι y), mem_univ _⟩
  have he : EqOn (normalizedExtension fun q : Config Z n => F (q ∘ ι))
      (normalizedExtension F ∘ L) UZ := fun v hv =>
    CompactLocalCentres.normalizedExtension_pullback ι F v hv.1
  refine ⟨(h.1.comp L.contDiff.contDiffOn hmaps).congr he, fun q k hk => ?_⟩
  have ha : (fun x => (q x : Amb n)) ∈ UZ :=
    CompactLocalCentres.ambientChart_coe univ q (mem_univ _)
  have hcomp := L.iteratedFDerivWithin_comp_right h.1 hW.uniqueDiffOn
    (hW.preimage L.continuous).uniqueDiffOn (hmaps ha) (i := k)
    (WithTop.coe_le_coe.mpr le_top)
  have hs : L ⁻¹' UW ∈ nhds (fun x => (q x : Amb n)) :=
    (hW.preimage L.continuous).mem_nhds (hmaps ha)
  rw [iteratedFDerivWithin_of_isOpen k hW (hmaps ha),
    iteratedFDerivWithin_of_isOpen k (hW.preimage L.continuous) (hmaps ha)] at hcomp
  rw [(he.eventuallyEq_of_mem (hZ.mem_nhds ha)).iteratedFDeriv ℝ k |>.eq_of_nhds, hcomp]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hL : ‖L‖ ≤ 1 := by
    refine L.opNorm_le_bound zero_le_one fun v => ?_
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun y => by
      simpa [L] using norm_le_pi_norm v (ι y)
  have hprod : ∏ _i : Fin k, ‖L‖ ≤ 1 := by
    rw [Finset.prod_const]
    exact pow_le_one₀ (norm_nonneg _) hL
  exact (mul_le_of_le_one_right (norm_nonneg _) hprod).trans
    (h.2 (q ∘ ι) k hk)

/-- The derivative bounds depend on the number of sites read and on the radius only. -/
theorem exists_weight_smoothBound (hn : 0 < n) (m : ℕ) :
    ∃ E : ℝ, 0 < E ∧ ∀ (X Y : Type) [Fintype X] [Fintype Y] (ι : Y → X),
      Function.Injective ι → ∀ K : Set (Config X n), MeasurableSet K →
      (∀ p p' : Config X n, p ∘ ι = p' ∘ ι → (p ∈ K ↔ p' ∈ K)) →
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ N : ℕ, Fintype.card Y ≤ N →
        smoothBound (weight a K) m (E * (1 + N) ^ m / a ^ m) := by
  obtain ⟨C, hC, hjet⟩ := zonal_jets (n := n) hn m
  refine ⟨C * 2 ^ m, by positivity, fun X Y _ _ ι hι K hK hread a ha ha1 N hN => ?_⟩
  obtain ⟨G, hG, hG1, hGK⟩ := indicator_eq_extend hn hι hK hread
  have hε : 0 < a / 2 := half_pos ha
  have hε' : a / 2 ≤ 1 / 2 := by linarith
  have hw : weight a K = fun q : Config X n => zonalAverage (a / 2) G (q ∘ ι) := by
    funext q
    unfold weight
    rw [hGK]
    exact SpinSmoothing.zonalAverage_restrict ⟨ι, hι⟩ hε hε' hG.stronglyMeasurable q
  have h := smoothBound_comap ι (hjet Y (a / 2) G hε hε' hG.stronglyMeasurable
    fun u => by rw [Real.norm_eq_abs]; exact hG1 u)
  rw [hw]
  refine ⟨h.1, fun q k hk => (h.2 q k hk).trans ?_⟩
  have hN' : (Fintype.card Y : ℝ) ≤ N := by exact_mod_cast hN
  calc C * (1 + (Fintype.card Y : ℝ)) ^ m / (a / 2) ^ m
      ≤ C * (1 + (N : ℝ)) ^ m / (a / 2) ^ m := by gcongr
    _ = C * 2 ^ m * (1 + (N : ℝ)) ^ m / a ^ m := by
        rw [div_pow]
        field_simp

end SigmaModel.CompactReplacementWeights
