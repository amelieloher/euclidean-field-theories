module

public import SigmaModel.Statements.Loc.Rectangle
public import SigmaModel.Defs.Reflection.PeriodLemmas
public import SigmaModel.Proofs.Excess.HilbertSchmidt.RowKernel
public import SigmaModel.Proofs.Bg.Oper.Jentzsch.Top
public import SigmaModel.Proofs.Bg.Oper.Jentzsch.Tail
public import SigmaModel.Proofs.Bg.Oper.Powers.SpectralPowers
public import SigmaModel.Proofs.Bg.Oper.Insertion.Trace
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecificLimits.Basic

/-! `LocCylinderPressure` gives the cylinder limit used at L7286 and L7829.
`LocRectangleRealTime` gives the real-time excess comparison at L7115–L7119.
Both use the row transfer argument at L2779. -/

public section

open Filter
open scoped Topology

namespace SigmaModel

namespace CylinderPressure

open Bg ExcessHilbertSchmidt

private theorem row_power_sums {n w : ℕ} [NeZero w] {β : ℝ}
    (hn : 3 ≤ n) (hβ : 0 < β) (hw : 3 ≤ w)
    {K : OperatorL2 (productUnif (Fin w) n) →L[ℂ] OperatorL2 (productUnif (Fin w) n)}
    (hK : RepresentsKernel (productUnif (Fin w) n) (productUnif (Fin w) n) (rowTransferKernel β) K)
    {ι : Type} {e : HilbertBasis ι ℂ (OperatorL2 (productUnif (Fin w) n))} {s : ι → ℝ}
    (he : TraceClass.IsEigenbasis K e s) :
    (∀ t : ℝ, 2 ≤ t → Summable (fun i => s i ^ t)) ∧
    (∀ (t : ℕ) [NeZero t], 3 ≤ t →
      (∑' i, s i ^ (t : ℝ)) = partitionFn β t w n) := by
  obtain ⟨hs, htrace⟩ := (RowTrace.proof n hn β hβ w hw).2 K hK |>.2.2.2 ι e s he
  obtain ⟨P, hP⟩ := TraceSpectralPowers.proof _ K ι e s he
  have hpow := (TracePowerLaws.proof _ K ι e s P he hP).1
  have hreal := TraceRealPowers.proof _ K ι e s P he hP hs
  refine ⟨fun t ht => (hreal t ht).1, fun t _ ht => ?_⟩
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast (show 2 ≤ t by omega)
  have h := ((hreal t ht').2).symm
  rw [hpow, (htrace t ht).2] at h
  exact_mod_cast h

private theorem row_top_eigenvalue {n w : ℕ} [NeZero w] {β : ℝ}
    (hn : 3 ≤ n) (hβ : 0 < β) (hw : 3 ≤ w)
    {K : OperatorL2 (productUnif (Fin w) n) →L[ℂ] OperatorL2 (productUnif (Fin w) n)}
    (hK : RepresentsKernel (productUnif (Fin w) n) (productUnif (Fin w) n) (rowTransferKernel β) K)
    {ι : Type} {e : HilbertBasis ι ℂ (OperatorL2 (productUnif (Fin w) n))} {s : ι → ℝ}
    (he : TraceClass.IsEigenbasis K e s) :
    0 < ‖K‖ ∧ ∃ i, s i = ‖K‖ ∧
      Tendsto (fun m : ℕ => ∑' j : {j // j ≠ i}, (s j.val / ‖K‖) ^ (m + 2))
        atTop (𝓝 0) := by
  let μ := productUnif (Fin w) n
  let : MeasureTheory.IsProbabilityMeasure μ := isProbabilityMeasure_rows (by omega) w
  obtain ⟨hp, hc, _, htrace⟩ := (RowTrace.proof n hn β hβ w hw).2 K hK
  have hrep : RepresentsKernel μ μ (fun p => ((rowTransferKernel β p).re : ℂ)) K := by
    simpa only [ofReal_rowKernel] using hK
  obtain ⟨hKpos, _, v, _, _, hv, hKv, hspan⟩ :=
    Jentzsch.proof (Row n w) μ (MeasureTheory.IsProbabilityMeasure.ne_zero μ) _
      (continuous_rowKernelReal β) (rowKernelReal_pos β) K hc hp hrep
  obtain ⟨i, hi, _⟩ := JentzschTail.proof _ K v hKpos hv hKv hspan ι e s he (htrace ι e s he).1
  exact ⟨hKpos, i, hi⟩

private noncomputable def powerSum {ι : Type*} (s : ι → ℝ) (t : ℝ) : ℝ :=
  ∑' i, s i ^ t

private theorem power_le_sum {ι : Type*} {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i)
    {t : ℝ} (ht : Summable (fun i => s i ^ t)) (i : ι) : s i ^ t ≤ powerSum s t :=
  ht.le_tsum i fun j _ => Real.rpow_nonneg (hs j) t

private theorem power_sum_pos {ι : Type*} {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i)
    {t : ℝ} (ht : Summable (fun i => s i ^ t)) {i : ι} (hi : 0 < s i) :
    0 < powerSum s t :=
  (Real.rpow_pos_of_pos hi t).trans_le (power_le_sum hs ht i)

private theorem log_power_mean_antitone {ι : Type*} {s : ι → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hsum : ∀ t : ℝ, 2 ≤ t → Summable (fun i => s i ^ t))
    (hpos : ∀ t : ℝ, 2 ≤ t → 0 < powerSum s t) :
    AntitoneOn (fun t => Real.log (powerSum s t) / t) (Set.Ici 2) := by
  intro u hu v hv huv
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have hv0 := hu0.trans_le huv
  have hU := hpos u hu
  have hV := hpos v hv
  have hratio : 1 ≤ v / u := (le_div_iff₀ hu0).2 (by simpa using huv)
  have hterm (i : ι) : s i ^ v / powerSum s u ^ (v / u) ≤ s i ^ u / powerSum s u := by
    have hpow : (s i ^ u) ^ (v / u) = s i ^ v := by
      rw [← Real.rpow_mul (hs i), show u * (v / u) = v by field_simp]
    rw [← hpow, ← Real.div_rpow (Real.rpow_nonneg (hs i) _) hU.le]
    exact Real.rpow_le_self_of_le_one (div_nonneg (Real.rpow_nonneg (hs i) _) hU.le)
      ((div_le_one hU).2 (power_le_sum hs (hsum u hu) i)) hratio
  have htotal : powerSum s v / powerSum s u ^ (v / u) ≤ 1 := by
    unfold powerSum at ⊢
    rw [← tsum_div_const]
    calc
      _ ≤ ∑' i, s i ^ u / powerSum s u :=
        Summable.tsum_le_tsum hterm ((hsum v hv).div_const _) ((hsum u hu).div_const _)
      _ = 1 := by rw [tsum_div_const]; exact div_self hU.ne'
  have hlog := Real.log_le_log hV ((div_le_one (Real.rpow_pos_of_pos hU _)).1 htotal)
  rw [Real.log_rpow hU] at hlog
  dsimp only
  apply (div_le_div_iff₀ hv0 hu0).2
  calc
    _ ≤ v / u * Real.log (powerSum s u) * u := mul_le_mul_of_nonneg_right hlog hu0.le
    _ = _ := by field_simp

private theorem log_power_sum_convex {ι : Type*} {s : ι → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hsum : ∀ t : ℝ, 2 ≤ t → Summable (fun i => s i ^ t))
    (hpos : ∀ t : ℝ, 2 ≤ t → 0 < powerSum s t) :
    ConvexOn ℝ (Set.Ici 2) (fun t => Real.log (powerSum s t)) := by
  refine ⟨convex_Ici _, ?_⟩
  intro u hu v hv a b ha hb hab
  change Real.log (powerSum s (a * u + b * v)) ≤
    a * Real.log (powerSum s u) + b * Real.log (powerSum s v)
  rcases ha.eq_or_lt with ha | ha
  · have ha' : a = 0 := ha.symm
    have hb' : b = 1 := by linarith
    simp [ha', hb']
  rcases hb.eq_or_lt with hb | hb
  · have hb' : b = 0 := hb.symm
    have ha' : a = 1 := by linarith
    simp [ha', hb']
  have hscaled (x c : ℝ) (hc : 0 < c) (i : ι) :
      (s i ^ (c * x)) ^ (1 / c) = s i ^ x := by
    rw [← Real.rpow_mul (hs i), show c * x * (1 / c) = x by field_simp]
  have hprod (i : ι) : s i ^ (a * u) * s i ^ (b * v) = s i ^ (a * u + b * v) :=
    (Real.rpow_add_of_nonneg (hs i) (mul_nonneg ha.le (by linarith [show 2 ≤ u from hu]))
      (mul_nonneg hb.le (by linarith [show 2 ≤ v from hv]))).symm
  have hholder := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg
    (Real.holderConjugate_one_div ha hb hab)
    (fun i => Real.rpow_nonneg (hs i) (a * u))
    (fun i => Real.rpow_nonneg (hs i) (b * v))
    (by simpa only [hscaled u a ha] using hsum u hu)
    (by simpa only [hscaled v b hb] using hsum v hv)
  simp only [hprod, one_div_div, div_one, hscaled u a ha, hscaled v b hb] at hholder
  have hmix : 2 ≤ a * u + b * v := by
    calc
      2 = a * 2 + b * 2 := by linarith
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hu ha.le)
        (mul_le_mul_of_nonneg_left hv hb.le)
  have hlog : Real.log (powerSum s (a * u + b * v)) ≤
      Real.log (powerSum s u ^ a * powerSum s v ^ b) :=
    Real.log_le_log (hpos _ hmix) hholder
  rw [Real.log_mul (Real.rpow_pos_of_pos (hpos u hu) a).ne'
    (Real.rpow_pos_of_pos (hpos v hv) b).ne',
    Real.log_rpow (hpos u hu), Real.log_rpow (hpos v hv)] at hlog
  exact hlog

private theorem partition_per_site_le {n w u v : ℕ} [NeZero w] [NeZero u] [NeZero v]
    {β : ℝ} (hn : 3 ≤ n) (hβ : 0 < β) (hw : 3 ≤ w) (hu : 3 ≤ u) (huv : u ≤ v) :
    Real.log (partitionFn β v w n) / ((v : ℝ) * w) ≤
      Real.log (partitionFn β u w n) / ((u : ℝ) * w) := by
  obtain ⟨K, hK, _⟩ := (RowTrace.proof n hn β hβ w hw).1
  obtain ⟨ι, e, s, he⟩ := ((RowTrace.proof n hn β hβ w hw).2 K hK).2.2.1
  obtain ⟨hsum, hint⟩ := row_power_sums hn hβ hw hK he
  obtain ⟨hR, i, hi, _⟩ := row_top_eigenvalue hn hβ hw hK he
  have hs (j : ι) : 0 ≤ s j := (he j).1.1
  have hpos (t : ℝ) (ht : 2 ≤ t) : 0 < powerSum s t :=
    power_sum_pos hs (hsum t ht) (i := i) (by simpa only [hi] using hR)
  have hv : 3 ≤ v := hu.trans huv
  have hu' : (2 : ℝ) ≤ u := by
    exact_mod_cast (show 2 ≤ u by omega)
  have hv' : (2 : ℝ) ≤ v := by
    exact_mod_cast (show 2 ≤ v by omega)
  have h := log_power_mean_antitone hs hsum hpos hu' hv' (Nat.cast_le.mpr huv)
  have h' := div_le_div_of_nonneg_right h (Nat.cast_nonneg w)
  simpa only [powerSum, hint u hu, hint v hv, div_div] using h'

private theorem log_power_sum_tendsto {ι : Type*} {s : ι → ℝ} {R : ℝ} {i : ι}
    (hs : ∀ j, 0 ≤ s j) (hR : 0 < R) (hi : s i = R)
    (hsum : ∀ t : ℝ, 2 ≤ t → Summable (fun j => s j ^ t))
    (htail : Tendsto (fun m : ℕ => ∑' j : {j // j ≠ i}, (s j.val / R) ^ (m + 2))
      atTop (𝓝 0)) :
    Tendsto (fun m : ℕ => Real.log (powerSum s (m + 3 : ℕ)) / (m + 3 : ℕ))
      atTop (𝓝 (Real.log R)) := by
  classical
  let q (m : ℕ) := powerSum s (m + 3 : ℕ) / R ^ (m + 3)
  have hq (m : ℕ) : q m = 1 + ∑' j : {j // j ≠ i}, (s j.val / R) ^ (m + 3) := by
    have ht : (2 : ℝ) ≤ (m + 3 : ℕ) := by exact_mod_cast (show 2 ≤ m + 3 by omega)
    have hsum' := (hsum _ ht).div_const (R ^ (m + 3))
    simp only [Real.rpow_natCast, ← div_pow] at hsum'
    have h := hsum'.sum_add_tsum_compl (s := {i})
    rw [Finset.sum_singleton, hi, div_self hR.ne', one_pow] at h
    rw [show ((↑({i} : Finset ι) : Set ι)ᶜ) = {j | j ≠ i} by ext j; simp] at h
    change 1 + (∑' j : {j // j ≠ i}, (s j.val / R) ^ (m + 3)) = _ at h
    simpa only [q, powerSum, Real.rpow_natCast, div_pow, tsum_div_const] using h.symm
  have hq_lim : Tendsto q atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add (htail.comp (tendsto_add_atTop_nat 1))
    simpa only [Function.comp_def, Nat.add_assoc, Nat.reduceAdd, add_zero, ← hq] using h
  have hlog := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hq_lim
  have htime : Tendsto (fun m : ℕ => ((m + 3 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 3)
  have hlim : Tendsto (fun m : ℕ => Real.log R + Real.log (q m) / (m + 3 : ℕ))
      atTop (𝓝 (Real.log R)) := by
    simpa only [Function.comp_def, Real.log_one, zero_mul, add_zero, div_eq_mul_inv] using
      (tendsto_const_nhds (x := Real.log R)).add
        (hlog.mul ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp htime))
  refine hlim.congr fun m => ?_
  have ht : (0 : ℝ) < (m + 3 : ℕ) := by exact_mod_cast (show 0 < m + 3 by omega)
  have ht' : (2 : ℝ) ≤ (m + 3 : ℕ) := by exact_mod_cast (show 2 ≤ m + 3 by omega)
  have hsum_pos : 0 < powerSum s (m + 3 : ℕ) := by
    have hli := power_le_sum hs (hsum _ ht') i
    rw [hi] at hli
    exact (Real.rpow_pos_of_pos hR _).trans_le hli
  change Real.log R + Real.log (q m) / (m + 3 : ℕ) = _
  dsimp only [q]
  rw [Real.log_div hsum_pos.ne' (pow_ne_zero _ hR.ne'), Real.log_pow]
  field_simp
  ring

private theorem pressure_le_cylinder {n w : ℕ} [NeZero w] {β p R : ℝ}
    (hn : 3 ≤ n) (hβ : 0 < β) (hw : 3 ≤ w) (hp : IsPressure n β p)
    (hlim : Tendsto (fun m : ℕ => Real.log (partitionFn β (m + 3) w n) / (m + 3 : ℕ))
      atTop (𝓝 R)) : (w : ℝ) * p ≤ R := by
  unfold IsPressure at hp
  have hcofinal : Tendsto (fun m : ℕ => (m, m)) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun q => ⟨max q.1 q.2, fun m hm => ?_⟩
    exact ⟨(le_max_left _ _).trans hm, (le_max_right _ _).trans hm⟩
  have hdiag := hp.comp hcofinal
  have hstrip := hlim.div_const (w : ℝ)
  have horder : ∀ᶠ m : ℕ in atTop,
      Real.log (partitionFn β (m + 3) (m + 3) n) / (((m + 3 : ℕ) : ℝ) * (m + 3 : ℕ)) ≤
        Real.log (partitionFn β (m + 3) w n) / (m + 3 : ℕ) / w := by
    filter_upwards [eventually_ge_atTop w] with m hm
    have h := partition_per_site_le (w := m + 3) hn hβ (by omega) hw
      (show w ≤ m + 3 by omega)
    rwa [div_div, partitionFn_swap n (m + 3) w β, mul_comm ((m + 3 : ℕ) : ℝ) (w : ℝ)]
  have hwpos : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  have h := le_of_tendsto_of_tendsto hdiag hstrip horder
  rw [mul_comm]
  exact (le_div_iff₀ hwpos).1 h

end CylinderPressure

open CylinderPressure in
theorem LocCylinderPressure.proof : LocCylinderPressure.Stmt := by
  intro n hn β p hβ hp w _ hw μ K hK
  obtain ⟨ι, e, s, he⟩ := ((RowTrace.proof n hn β hβ w hw).2 K hK).2.2.1
  obtain ⟨hsum, hint⟩ := row_power_sums hn hβ hw hK he
  obtain ⟨hR, i, hi, htail⟩ := row_top_eigenvalue hn hβ hw hK he
  have hlim := log_power_sum_tendsto (fun j => (he j).1.1) hR hi hsum htail
  have hpartition : Tendsto
      (fun m : ℕ => Real.log (partitionFn β (m + 3) w n) / (m + 3 : ℕ))
      atTop (𝓝 (Real.log ‖K‖)) := by
    refine hlim.congr fun m => ?_
    rw [powerSum, hint (m + 3) (by omega)]
  exact ⟨hR, pressure_le_cylinder hn hβ hw hp hpartition, hpartition⟩

open CylinderPressure in
theorem LocRectangleRealTime.proof : LocRectangleRealTime.Stmt := by
  intro n hn β p hβ hp w _ hw μ K hK ι e s he tr g
  obtain ⟨hsum, hint⟩ := row_power_sums hn hβ hw hK he
  obtain ⟨hR, i, hi, _⟩ := row_top_eigenvalue hn hβ hw hK he
  have hs (j : ι) : 0 ≤ s j := (he j).1.1
  have hpos (t : ℝ) (ht : 2 ≤ t) : 0 < powerSum s t :=
    power_sum_pos hs (hsum t ht) (i := i) (by simpa only [hi] using hR)
  have hpressure := (LocCylinderPressure.proof n hn β p hβ hp w hw K hK).2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    have hlow : ‖K‖ ^ t ≤ tr t := by
      change ‖K‖ ^ t ≤ powerSum s t
      simpa only [hi] using power_le_sum hs (hsum t ht) i
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hR t) hlow
    rw [Real.log_rpow hR] at hlog
    refine ⟨hsum t ht, hpos t ht, sub_nonneg.mpr ?_⟩
    calc
      t * w * p = t * (w * p) := mul_assoc _ _ _
      _ ≤ t * Real.log ‖K‖ := mul_le_mul_of_nonneg_left hpressure (by linarith)
      _ ≤ Real.log (tr t) := hlog
  · intro t _ ht
    change Real.log (∑' j, s j ^ (t : ℝ)) - t * w * p = excess n β p t w
    rw [hint t ht]
    rfl
  · have hAffine : ConcaveOn ℝ (Set.Ici 2) (fun t : ℝ => t * w * p) := by
      refine ⟨convex_Ici _, ?_⟩
      intro u _ v _ a b _ _ _
      change a * (u * w * p) + b * (v * w * p) ≤ (a * u + b * v) * w * p
      apply le_of_eq
      ring
    exact (log_power_sum_convex hs hsum hpos).sub hAffine
  · have hwpos : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
    have hnormalize (t : ℝ) (ht : 0 < t) :
        g t / (t * w) = Real.log (powerSum s t) / t / w - p := by
      change (Real.log (powerSum s t) - t * w * p) / (t * w) = _
      rw [sub_div, div_div, mul_div_cancel_left₀ _ (mul_ne_zero ht.ne' hwpos.ne')]
    intro u hu v hv huv
    have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu
    change g v / (v * w) ≤ g u / (u * w)
    rw [hnormalize v (hu0.trans_le huv), hnormalize u hu0]
    have h := log_power_mean_antitone hs hsum hpos hu hv huv
    exact sub_le_sub_right (div_le_div_of_nonneg_right h hwpos.le) p

end SigmaModel
