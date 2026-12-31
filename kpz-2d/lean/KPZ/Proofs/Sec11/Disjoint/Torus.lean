module

import KPZ.Proofs.Sec11.Units.Scale
import KPZ.Proofs.Sec11.Kernels.Scale
public import KPZ.Proofs.Sec11.Disjoint.ChainEvents
public import KPZ.Proofs.Sec11.Disjoint.TorusSteps
import KPZ.Proofs.Sec11.Disjoint.Regions
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Closed.SampledPathTails

/-! The disjoint occurrence bound for the prelimit grid chains. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace KPZ.DisjointPaths

variable {η : Mollifier} {Cw ε M δ cs G : ℝ} {N m n : ℕ}

def torusSlices (S : KernelScale Cw) (η : Mollifier) (n : ℕ) (ω : S.Ω)
    (i : Fin (n + 1)) : KernelSlice :=
  S.continuousSlice η (times n i) ω

private def stepShift (S : KernelScale Cw) (η : Mollifier) (e : Step N m n ε) : ℝ :=
  Real.log (heatKernel (finish S e.1.1 - start S e.1.1)
    (endPoint S η e - startPoint S η e)) -
    velocity η S.d S.v S.Pp S.ξp * (finish S e.1.1 - start S e.1.1)

private def stepValue (S : KernelScale Cw) (η : Mollifier) (e : Step N m n ε) (f : ℝ) : ℝ :=
  (f + stepShift S η e) / S.size η S.T

private theorem torusSlice_step (S : KernelScale Cw) (hT : 2 ≤ S.T / (n + 1 : ℝ))
    (p : Chain N m n M ε) (i : Fin (n + 1)) (ω : S.Ω) :
    torusSlices S η n ω i (positions p i.castSucc, positions p i.succ) =
      stepValue S η (edge p i) (stepHeight S η (edge p i) ω) := by
  have ht : 2 ≤ S.T * ((times n i).1.2 - (times n i).1.1) := by
    change 2 ≤ S.T * (time n i.succ - time n i.castSucc)
    rwa [time_step, mul_one_div]
  rw [torusSlices, slice_apply S _ ht]
  unfold stepValue stepHeight stepShift KernelScale.landscape freeHeight
  have he : finish S i - start S i = S.T * ((times n i).1.2 - (times n i).1.1) := by
    change S.T * time n i.succ - S.T * time n i.castSucc = _
    rw [mul_sub]
    rfl
  change (_ + _ - velocity η S.d S.v S.Pp S.ξp *
    (S.T * ((times n i).1.2 - (times n i).1.1))) / S.size η S.T = _
  rw [← he]
  congr 1
  let H := stepHeight S η (edge p i) ω
  let k := Real.log (heatKernel (finish S i - start S i)
    (endPoint S η (edge p i) - startPoint S η (edge p i)))
  let v := velocity η S.d S.v S.Pp S.ξp * (finish S i - start S i)
  change H + k - v = H + (k - v)
  ring

private def restrictValue (S : KernelScale Cw) (η : Mollifier) (g : Step N m n ε → S.Ω → ℝ≥0∞)
    (p : Chain N m n M ε) (ω : S.Ω) : ℝ :=
  (∑ i, stepValue S η (edge p i) (Real.log (g (edge p i) ω).toReal)) +
    dist (positions p 0) (positions p (Fin.last (n + 1))) ^ 2 / 2

private def restrictEvent (S : KernelScale Cw) (η : Mollifier) (g : Step N m n ε → S.Ω → ℝ≥0∞)
    (p : Chain N m n M ε) (z : ℝ) : Set S.Ω :=
  {ω | (∀ i, g (edge p i) ω ≠ 0 ∧ g (edge p i) ω ≠ ⊤) ∧ z < restrictValue S η g p ω}

private theorem restrictEvent_measurable (S : KernelScale Cw) (g : Step N m n ε → S.Ω → ℝ≥0∞)
    (hg : ∀ e, Measurable[noiseSigma S.ξ (stepRegion S η e)] (g e))
    (p : Chain N m n M ε) (z : ℝ) :
    MeasurableSet[noiseSigma S.ξ (⋃ e : Set.range (edge p), stepRegion S η e.1)]
      (restrictEvent S η g p z) := by
  let mi := noiseSigma S.ξ (⋃ e : Set.range (edge p), stepRegion S η e.1)
  have he (i) : Measurable[mi] (g (edge p i)) := (hg _).mono
    (Foundations.Regional.noiseSigma_mono (subset_iUnion (fun e : Set.range (edge p) =>
      stepRegion S η e.1) ⟨edge p i, i, rfl⟩)) le_rfl
  have hm : Measurable[mi] (restrictValue S η g p) := by
    unfold restrictValue stepValue
    exact (Finset.measurable_sum _ fun i _ =>
      ((Real.measurable_log.comp ((he i).ennreal_toReal)).add_const _).div_const _).add_const _
  have hpos : MeasurableSet[mi] {ω | ∀ i, g (edge p i) ω ≠ 0 ∧ g (edge p i) ω ≠ ⊤} := by
    have H (i) : MeasurableSet[mi] {ω | g (edge p i) ω ≠ 0 ∧ g (edge p i) ω ≠ ⊤} :=
      (measurableSet_eq_fun (he i) measurable_const).compl.inter
        (measurableSet_eq_fun (he i) measurable_const).compl
    have hset : {ω | ∀ i, g (edge p i) ω ≠ 0 ∧ g (edge p i) ω ≠ ⊤} =
        ⋂ i, {ω | g (edge p i) ω ≠ 0 ∧ g (edge p i) ω ≠ ⊤} := by ext; simp
    rw [hset]
    exact MeasurableSet.iInter H
  exact hpos.inter (measurableSet_lt measurable_const hm)

private theorem log_restricted_le {a : ℝ≥0∞} {H : ℝ} (ha : a ≠ 0) (hat : a ≠ ⊤)
    (hle : a ≤ ENNReal.ofReal (Real.exp H)) : Real.log a.toReal ≤ H := by
  rw [← Real.log_exp H]
  exact Real.log_le_log (ENNReal.toReal_pos ha hat)
    (by simpa only [ENNReal.toReal_ofReal (Real.exp_pos H).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hle)

private theorem log_restricted_ge {a : ℝ≥0∞} {H : ℝ} (hat : a ≠ ⊤)
    (hge : (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.exp H) ≤ a) :
    a ≠ 0 ∧ H - Real.log 2 ≤ Real.log a.toReal := by
  have hex : (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.exp H) =
      ENNReal.ofReal (Real.exp (H - Real.log 2)) := by
    rw [Real.exp_sub, Real.exp_log (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num [div_eq_mul_inv, mul_comm]
  rw [hex] at hge
  have hpos := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).trans_le hge
  refine ⟨hpos.ne', (Real.le_log_iff_exp_le (ENNReal.toReal_pos hpos.ne' hat)).2 ?_⟩
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using ENNReal.toReal_mono hat hge

private theorem chain_compare (S : KernelScale Cw) (hT : 2 ≤ S.T / (n + 1 : ℝ))
    (g : Step N m n ε → S.Ω → ℝ≥0∞) (p : Chain N m n M ε) (ω : S.Ω)
    {d : ℝ} (h : ∀ i, Real.log (g (edge p i) ω).toReal ≤ stepHeight S η (edge p i) ω + d) :
    restrictValue S η g p ω ≤ chainValue (torusSlices S η n ω) (positions p) +
      (n + 1 : ℝ) * (d / S.size η S.T) := by
  have hsum : (∑ i, stepValue S η (edge p i) (Real.log (g (edge p i) ω).toReal)) ≤
      (∑ i, torusSlices S η n ω i (positions p i.castSucc, positions p i.succ)) +
        (n + 1 : ℝ) * (d / S.size η S.T) := by
    rw [← show (∑ _i : Fin (n + 1), d / S.size η S.T) = (n + 1 : ℝ) * (d / S.size η S.T) by
      simp [Finset.sum_const, nsmul_eq_mul], ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [torusSlice_step S hT, stepValue, stepValue, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [h i]) (Units.size_pos S _).le
  unfold restrictValue chainValue
  linarith only [hsum]

private theorem chain_compare_lower (S : KernelScale Cw) (hT : 2 ≤ S.T / (n + 1 : ℝ))
    (g : Step N m n ε → S.Ω → ℝ≥0∞) (p : Chain N m n M ε) (ω : S.Ω)
    (h : ∀ i, stepHeight S η (edge p i) ω - Real.log 2 ≤ Real.log (g (edge p i) ω).toReal) :
    chainValue (torusSlices S η n ω) (positions p) ≤ restrictValue S η g p ω +
      (n + 1 : ℝ) * (Real.log 2 / S.size η S.T) := by
  have hsum : (∑ i, torusSlices S η n ω i (positions p i.castSucc, positions p i.succ)) ≤
      (∑ i, stepValue S η (edge p i) (Real.log (g (edge p i) ω).toReal)) +
        (n + 1 : ℝ) * (Real.log 2 / S.size η S.T) := by
    rw [← show (∑ _i : Fin (n + 1), Real.log 2 / S.size η S.T) =
      (n + 1 : ℝ) * (Real.log 2 / S.size η S.T) by simp [Finset.sum_const, nsmul_eq_mul],
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [torusSlice_step S hT, stepValue, stepValue, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [h i]) (Units.size_pos S _).le
  unfold restrictValue chainValue
  linarith only [hsum]

def torusError (N m n : ℕ) (ε δ C c : ℝ) : ℝ≥0∞ :=
  ((n + 1) * (2 * N * m + 3) ^ 4 : ℕ) *
    ENNReal.ofReal (C * Real.exp (-c * ε ^ 2 * (n + 1 : ℝ) ^ (1 + δ)))

theorem torus_bound (hbox : PeriodicBoxBounds.Stmt) (hCw : 1 ≤ Cw)
    (hG : HasUniformGrowthBounds η Cw δ cs G) :
    ∃ K C c : ℝ, 1 ≤ K ∧ 0 < C ∧ 0 < c ∧
    ∀ (S : KernelScale Cw) (N m n : ℕ) (M ε z z' : ℝ), 0 < ε →
      2 ≤ S.T / (n + 1 : ℝ) →
      K * Real.sqrt G * S.radius η ≤ S.side.toReal →
      4 * (N + (1 : ℝ)) * S.radius η ≤ S.side.toReal → S.d ≤ ε * S.radius η →
      (n + 1 : ℝ) * (Real.log 2 / S.size η S.T) ≤ z - z' →
      S.P (torusSlices S η n ⁻¹' twoHigh N m n M ε z) ≤
        torusError N m n ε δ C c + (S.P (torusSlices S η n ⁻¹' oneHigh N m n M ε z')) ^ (2 : ℕ) := by
  classical
  obtain ⟨K, B, hK, hB, hbox'⟩ := box_size_le (η := η) hbox hCw
  obtain ⟨C, c, hC, hc, htail⟩ := sampledPathTails
  have hGpos : 0 < G := zero_lt_one.trans_le hG.2.2.2.1
  refine ⟨K, 2 * C, c / (256 * G * (1 + B)), hK, by positivity, by positivity, ?_⟩
  intro S N m n M ε z z' hε hT hside hside' hcut hloss
  have hw : 1 ≤ (n + 1 : ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hTp : 0 < S.T := by
    have h := (le_div_iff₀ (zero_lt_one.trans_le hw)).1 hT
    exact (mul_pos zero_lt_two (zero_lt_one.trans_le hw)).trans_le h
  have hscale := hbox' S (S.T / (n + 1 : ℝ)) hT
    ((mul_le_mul_of_nonneg_left (radius_short_le hG S hw hT) (zero_le_one.trans hK)).trans
      (by rwa [← mul_assoc]))
  choose g hgm hgeq using (fun e : Step N m n ε => stepMass_version (η := η) S hT e)
  let A (p : Chain N m n M ε) := restrictEvent S η g p z'
  let R (e : Step N m n ε) := stepRegion S η e
  let D (p : Chain N m n M ε) := ⋃ e : Set.range (edge p), R e.1
  let Good := {ω | ∃ p q, Disjoint (D p) (D q) ∧ ω ∈ A p ∧ ω ∈ A q}
  let Bad := ⋃ e : Step N m n ε,
    {ω | stepMass S η e ω < (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.exp (stepHeight S η e ω))}
  have hgood : S.P Good ≤ (S.P (⋃ p, A p)) ^ (2 : ℕ) :=
    noise_disjoint_events S.P S.white.toIsWhiteNoise R (fun _ => measurable_region ..)
      (fun p => Set.range (edge p)) A
      (fun p => (stepRegion_nonempty (η := η) S hε hT (edge p 0)).mono
        (subset_iUnion (fun e : Set.range (edge p) => R e.1) ⟨edge p 0, 0, rfl⟩))
      (fun p => restrictEvent_measurable S g hgm p z')
  have hupper : ∀ᵐ ω ∂S.P, ∀ e, g e ω ≤ ENNReal.ofReal (Real.exp (stepHeight S η e ω)) := by
    refine ae_all_iff.2 fun e => ?_
    filter_upwards [hgeq e, stepMass_upper S hT e] with ω he hu
    exact he ▸ hu
  have hsub : torusSlices S η n ⁻¹' twoHigh N m n M ε z ≤ᵐ[S.P] Bad ∪ Good := by
    filter_upwards [ae_all_iff.2 hgeq, hupper] with ω he hu hω
    by_cases hbad : ω ∈ Bad
    · exact Or.inl hbad
    · refine Or.inr ?_
      obtain ⟨p, q, hsep, hp, hq⟩ := hω
      have hlower (e) : g e ω ≠ 0 ∧ stepHeight S η e ω - Real.log 2 ≤ Real.log (g e ω).toReal := by
        have htop : g e ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hu e)
        apply log_restricted_ge htop
        rw [he e]
        exact le_of_not_gt fun h => hbad (mem_iUnion.2 ⟨e, h⟩)
      have hr (p : Chain N m n M ε) (hp : z < chainValue (torusSlices S η n ω) (positions p)) :
          ω ∈ A p := by
        refine ⟨fun i => ⟨(hlower _).1, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hu _)⟩, ?_⟩
        have h := chain_compare_lower S hT g p ω (fun _ => (hlower _).2)
        exact show z' < restrictValue S η g p ω by linarith only [hloss, hp, h]
      exact ⟨p, q, chain_regions_disjoint S hTp hε hcut hside' hsep, hr p hp, hr q hq⟩
  have hsingle : (⋃ p, A p) ≤ᵐ[S.P] torusSlices S η n ⁻¹' oneHigh N m n M ε z' := by
    filter_upwards [hupper] with ω hu hω
    obtain ⟨p, hp, hv⟩ := mem_iUnion.1 hω
    have h := chain_compare S hT g p ω (d := 0) fun i => by
      rw [add_zero]
      exact log_restricted_le (hp i).1 (hp i).2 (hu _)
    rw [zero_div, mul_zero, add_zero] at h
    exact ⟨p, hv.le.trans h⟩
  have hbad : S.P Bad ≤ torusError N m n ε δ (2 * C) (c / (256 * G * (1 + B))) := by
    apply (measure_iUnion_fintype_le _ _).trans
    have hb (e : Step N m n ε) :=
      stepMass_bad hG S hε hT hscale (by positivity : 0 < 1 + B) hC hc e
        (htail η S.d S.v S.side S.window.d_pos S.window.v_pos (KernelEstimates.cutoff_le_side S) S.Ω
          S.P S.ξ S.white
          _ _ (start_add_two S hT e.1.1) _ _).2
    refine (Finset.sum_le_sum (fun e _ => hb e)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, torusError]
    exact by gcongr; exact_mod_cast step_card_le N m n ε
  have hsingle' := measure_mono_ae hsingle
  exact (measure_mono_ae hsub).trans ((measure_union_le _ _).trans
    (add_le_add hbad (hgood.trans (by gcongr))))

end KPZ.DisjointPaths
