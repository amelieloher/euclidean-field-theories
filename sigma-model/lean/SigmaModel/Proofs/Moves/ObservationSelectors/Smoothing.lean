module

public import SigmaModel.Proofs.Bg.Sphere.Zonal.Smoothing
public import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.DilationProduct
public import SigmaModel.Proofs.Hist.Smooth.Jets
public import SigmaModel.Proofs.Lift.FlatScore.RotationPullback
public import SigmaModel.Proofs.Moves.InitialSelectors.Mixture
public import SigmaModel.Proofs.Spin.Smoothing.Patch
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback
public import SigmaModel.Proofs.Moves.InitialSelectors.Candidate

/-!
# Zonal smoothing of the tests of CompactObservationSelectors
P2:L1736–1738, L1760, L1769.

The ambient normalized derivative cost of a bounded test on a finite product of spheres is
polynomial in the number of coordinates and in the reciprocal smoothing radius. The spherical
word estimates come from this repository's `Bg.Sphere.Zonal.Smoothing`.
-/

public section

namespace SigmaModel.CompactObservationSelectors

open Filter MeasureTheory SigmaModel.Compact SigmaModel.Bg
open SigmaModel.LiftFlatScore SigmaModel.MovesMixture

noncomputable section

private theorem hat_smoothOn {n : ℕ} :
    ContDiffOn ℝ (⊤ : ℕ∞) (hat : Amb n → Amb n) ({0}ᶜ : Set (Amb n)) := by
  have hn : ∀ v ∈ ({0}ᶜ : Set (Amb n)), v ≠ 0 := fun _ h => h
  exact ((contDiffOn_id.norm ℝ hn).inv fun v hv => norm_ne_zero_iff.mpr (hn v hv)).smul
    contDiffOn_id

private theorem hats_smoothOn {X : Type} [Fintype X] {n : ℕ} :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun v : X → Amb n => fun x => hat (v x))
      (ambientChart (Set.univ : Set (Config X n))) :=
  contDiffOn_pi.mpr fun x => hat_smoothOn.comp
    (ContinuousLinearMap.proj x : (X → Amb n) →L[ℝ] Amb n).contDiff.contDiffOn
    fun _ hv => hv.1 x

private theorem hats_norm {n : ℕ} {v : Amb n} (h : v ≠ 0) : ‖hat v‖ = 1 := by
  rw [hat, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- Zonal averaging gives ambient jets, with a fixed power of the reciprocal smoothing radius
and a polynomial cost in the number of sphere coordinates. -/
theorem zonalAverage_smoothBound {n : ℕ} (hn : 0 < n) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X : Type) [Fintype X] [DecidableEq X] (ε M : ℝ) (F : Config X n → ℝ),
        0 < ε → ε ≤ 1 / 2 → 0 ≤ M → StronglyMeasurable F → (∀ q, ‖F q‖ ≤ M) →
        smoothBound (zonalAverage ε F) m (C * (1 + Fintype.card X) ^ m * M / ε ^ m) := by
  obtain ⟨A, hA, hjet⟩ :=
    HistoryRuleSmooth.exists_sitewise_jet_bound (hat : Amb n → Amb n) hat_smoothOn m
  obtain ⟨W, hW, hsm⟩ := ZonalSmoothing.proof n hn
  let D := 1 + ∑ k ∈ Finset.range (m + 1), W k
  let C₀ := 1 + (Fintype.card (RotPlane n) : ℝ) * (2 ^ m) ^ 2 * A ^ 2
  have hD : 0 < D :=
    (zero_lt_one' ℝ).trans_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => (hW _).le))
  have hC₀ : 1 ≤ C₀ := le_add_of_nonneg_right (by positivity)
  refine ⟨D * C₀ ^ m, mul_pos hD (pow_pos (zero_lt_one.trans_le hC₀) _), ?_⟩
  intro X _ _ ε M F hε hε' hM hF hbound
  obtain ⟨G, hG, hEq, hword⟩ := hsm ε M F hε hε' hM hF hbound
  let Q : (X → Amb n) → X → Amb n := fun v x => hat (v x)
  have hEqOn : Set.EqOn (normalizedExtension (zonalAverage ε F)) (G ∘ Q)
      (ambientChart (Set.univ : Set (Config X n))) := by
    intro v hv
    rw [normalizedExtension, dite_eq_left hv.1, ← hEq]
    rfl
  refine ⟨(hG.comp_contDiffOn hats_smoothOn).congr hEqOn, fun q j hj => ?_⟩
  let v := ambientConfig q
  have hv := coe_mem_ambientChart q
  have hqh : Q v = v := by
    funext x
    change ‖(q x : Amb n)‖⁻¹ • (q x : Amb n) = (q x : Amb n)
    rw [norm_eq_of_mem_sphere, inv_one, one_smul]
  have hU : ∀ᶠ w in nhds v, w ∈ ambientChart (Set.univ : Set (Config X n)) :=
    isOpen_ambientChart_univ'.mem_nhds hv
  have hQa (x : X) : JetAt m (fun w => Q w x) v A :=
    ⟨((contDiffOn_pi.mp hats_smoothOn x).contDiffAt hU).of_le (by simp),
      hjet X v (fun i => norm_eq_of_mem_sphere (q i)) x⟩
  have hεm : 0 < ε ^ m := pow_pos hε m
  have hR := scaled_rotation_pullback Q G (p := v) m (A := A) (g := 1)
    (B := D * M / ε ^ m) hA one_pos (by positivity) hQa
    (fun i j _ hj => by simpa only [one_mul] using (hQa i).norm_le j hj)
    hG (hU.mono fun w hw x => hats_norm (hw.1 x)) ?_
  · have he : normalizedExtension (zonalAverage ε F) =ᶠ[nhds v] G ∘ Q :=
      Filter.eventually_of_mem hU hEqOn
    change ‖iteratedFDeriv ℝ j (normalizedExtension (zonalAverage ε F)) v‖ ≤ _
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
    refine (hR.norm_le j hj).trans ?_
    have hcard : 1 + (Fintype.card (X × RotPlane n) : ℝ) * (2 ^ m) ^ 2 * A ^ 2
        ≤ C₀ * (1 + Fintype.card X) := by
      rw [Fintype.card_prod, Nat.cast_mul]
      dsimp [C₀]
      nlinarith [show 0 ≤ (Fintype.card X : ℝ) by positivity,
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
    exact div_le_div_of_nonneg_left (mul_nonneg (hW _).le hM) hεm hεm' |>.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hWD hM) hεm.le)

/-- A zonal average lies between bounds valid on its product of closed caps. -/
theorem zonalAverage_bounds {n : ℕ} (hn : 0 < n) {X : Type} [Fintype X]
    {ε M : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) {F : Config X n → ℝ}
    (hF : StronglyMeasurable F) (hM : ∀ v, ‖F v‖ ≤ M) (q : Config X n)
    {a b : ℝ} (h : ∀ v, (∀ x, dist (q x) (v x) ≤ 2 * ε) → a ≤ F v ∧ F v ≤ b) :
    a ≤ zonalAverage ε F q ∧ zonalAverage ε F q ≤ b := by
  let μ := ZonalWeighted.zonalProductLaw q ε
  have : IsProbabilityMeasure μ := ZonalWeighted.zonalProductLaw_probability q hε hε'
  have hae : ∀ᵐ v ∂μ, ∀ x, dist (q x) (v x) ≤ 2 * ε := by
    classical
    rw [show μ = ZonalWeighted.zonalProductLaw q ε from rfl,
      ZonalWeighted.zonalProductLaw_withDensity q hε hε']
    have hd : Continuous fun v : Config X n => ∏ x, zonalDensity ε (q x) (v x) :=
      continuous_finsetProd _ fun x _ =>
        (ZonalWeighted.continuous_zonalDensity (q x) ε).comp (continuous_apply x)
    refine (ae_withDensity_iff hd.measurable.ennreal_ofReal).mpr ?_
    filter_upwards with v hv x
    by_contra! hg
    have hz := ((ZonalDensity.proof n hn ε hε hε' (q x)).2.2.2 (v x)).2.2.1 hg
    exact hv (by rw [Finset.prod_eq_zero (Finset.mem_univ x) hz, ENNReal.ofReal_zero])
  have hint : Integrable F μ :=
    Integrable.of_bound hF.aestronglyMeasurable M (Filter.Eventually.of_forall hM)
  rw [ZonalWeighted.zonalAverage_eq_integral q hε hε']
  refine ⟨?_, ?_⟩
  · simpa using integral_mono_ae (integrable_const a) hint
      (hae.mono fun v hv => (h v hv).1)
  · simpa using integral_mono_ae hint (integrable_const b)
      (hae.mono fun v hv => (h v hv).2)

/-- Smoothing a test of selected coordinates is the pullback of its smaller product average.
In particular a relabelling of those coordinates preserves the averaged test. -/
theorem zonalAverage_on_patch {X Y P : Type} [Fintype X] [Fintype Y] [Fintype P] {n : ℕ}
    (e : P ↪ X) (e' : P ↪ Y) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    {F : Config X n → ℝ} {F' : Config Y n → ℝ} {G : Config P n → ℝ}
    (hG : StronglyMeasurable G) (hF : ∀ q, F q = G (q ∘ e))
    (hF' : ∀ q, F' q = G (q ∘ e'))
    {q : Config X n} {q' : Config Y n} (hq : ∀ x, q (e x) = q' (e' x)) :
    zonalAverage ε F q = zonalAverage ε F' q' := by
  rw [funext hF, funext hF']
  change zonalAverage ε (fun q => G (fun x => q (e x))) q =
    zonalAverage ε (fun q => G (fun x => q (e' x))) q'
  rw [SpinSmoothing.zonalAverage_restrict e hε hε' hG q,
    SpinSmoothing.zonalAverage_restrict e' hε hε' hG q', funext hq]

/-- Measurability in the pole configuration and a measurable parameter of the test. -/
theorem zonalAverage_measurable {X : Type} [Fintype X] {n : ℕ} {Z : Type*}
    [MeasurableSpace Z] {ε : ℝ} (hε : 0 < ε) (o : Sph n)
    {F : Config X n × Z → ℝ} (hF : Measurable F) :
    Measurable fun a : Config X n × Z => zonalAverage ε (fun v => F (v, a.2)) a.1 := by
  unfold zonalAverage
  have hF' : Measurable fun a : (Config X n × Z) × Config X n => F (a.2, a.1.2) :=
    hF.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hK (x : X) : Measurable fun a : (Config X n × Z) × Config X n =>
      zonalDensity ε (a.1.1 x) (a.2 x) := by
    simp_rw [← Zonal.oneSiteJet_nil hε o]
    have h := Zonal.smooth_oneSiteJet (n := n) ε (∫ v, zonalProfile ε o v ∂sphUnif n) []
    exact h.continuous.measurable.comp ((measurable_subtype_coe.comp ((measurable_pi_apply x).comp
      (measurable_fst.comp measurable_fst))).prodMk
      (measurable_subtype_coe.comp ((measurable_pi_apply x).comp measurable_snd)))
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  have : IsFiniteMeasure (productUnif X n) := by unfold productUnif; infer_instance
  have hi := (Finset.measurable_fun_prod (Finset.univ : Finset X) (fun x _ => hK x)).smul hF'
  exact (hi.stronglyMeasurable.integral_prod_right' (ν := productUnif X n)).measurable

/-- The norm of each configuration derivative does not increase under a read of selected sites. -/
theorem smoothBound_read {X Y E : Type*} [Fintype X] [Fintype Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n m : ℕ} {B : ℝ} (e : Y → X)
    {f : Config Y n → E} (hf : smoothBound f m B) :
    smoothBound (fun q : Config X n => f (q ∘ e)) m B := by
  let L : (X → Amb n) →L[ℝ] (Y → Amb n) := CompactLocalCentres.readSites e
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    exact fun y => norm_le_pi_norm v (e y)
  have hm : Set.MapsTo L (ambientChart (Set.univ : Set (Config X n)))
      (ambientChart (Set.univ : Set (Config Y n))) :=
    fun v hv => ⟨fun y => hv.1 (e y), Set.mem_univ _⟩
  have he : Set.EqOn (normalizedExtension (fun q : Config X n => f (q ∘ e)))
      (normalizedExtension f ∘ L) (ambientChart Set.univ) :=
    fun v hv => CompactLocalCentres.normalizedExtension_pullback e f v hv.1
  refine ⟨(hf.1.comp L.contDiff.contDiffOn hm).congr he, fun q j hj => ?_⟩
  have hq := coe_mem_ambientChart q
  have hq' := hm hq
  have hpre := isOpen_ambientChart_univ'.preimage L.continuous
  have h := L.iteratedFDerivWithin_comp_right hf.1 isOpen_ambientChart_univ'.uniqueDiffOn
    hpre.uniqueDiffOn hq' (i := j) (by simp)
  rw [iteratedFDerivWithin_of_isOpen j hpre hq',
    iteratedFDerivWithin_of_isOpen j isOpen_ambientChart_univ' hq'] at h
  have he' : normalizedExtension (fun q : Config X n => f (q ∘ e)) =ᶠ[nhds (fun x => (q x : Amb n))]
      normalizedExtension f ∘ L :=
    Filter.eventually_of_mem (isOpen_ambientChart_univ'.mem_nhds hq) he
  change ‖iteratedFDeriv ℝ j (normalizedExtension (fun q : Config X n => f (q ∘ e)))
    (fun x => (q x : Amb n))‖ ≤ _
  rw [(he'.iteratedFDeriv ℝ j).eq_of_nhds, h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hf.2 (q ∘ e) j hj)
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hL

/-- A rotation of the test, the input spins, and the mark together preserves the zonal average. -/
theorem zonalAverage_rot {X : Type} [Fintype X] {n : ℕ} (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (o : Amb n ≃ₗᵢ[ℝ] Amb n)
    {F F' : Config X n → ℝ} (hF' : StronglyMeasurable F')
    (h : ∀ v, F' (rotConfig o v) = F v) (q : Config X n) :
    zonalAverage ε F' (rotConfig o q) = zonalAverage ε F q := by
  have hp := ProductRotation.proof n (fun _ : X => o)
  have hK : Continuous fun v : Config X n => ∏ x, zonalDensity ε (rotConfig o q x) (v x) :=
    continuous_finsetProd _ fun x _ =>
      (ZonalWeighted.continuous_zonalDensity (rotConfig o q x) ε).comp (continuous_apply x)
  have hi := (hK.stronglyMeasurable.smul hF').aestronglyMeasurable (μ := productUnif X n)
  have hp' : MeasurePreserving (rotConfig o : Config X n → Config X n)
      (productUnif X n) (productUnif X n) := hp
  unfold zonalAverage
  calc
    _ = ∫ v, (∏ x, zonalDensity ε (rotConfig o q x) (rotConfig o v x)) •
        F' (rotConfig o v) ∂productUnif X n := by
      let J (v : Config X n) := (∏ x, zonalDensity ε (rotConfig o q x) (v x)) • F' v
      change (∫ v, J v ∂productUnif X n) = ∫ v, J (rotConfig o v) ∂productUnif X n
      have hJ : AEStronglyMeasurable J ((productUnif X n).map (rotConfig o)) := by
        rw [hp'.map_eq]
        exact hi
      rw [← integral_map hp'.measurable.aemeasurable hJ, hp'.map_eq]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with v
      have hd (x : X) := ((ZonalDensity.proof n hn ε hε hε' (q x)).2.2.2 (v x)).2.2.2 o
      simp only [h, rotConfig, hd]

end
end SigmaModel.CompactObservationSelectors

