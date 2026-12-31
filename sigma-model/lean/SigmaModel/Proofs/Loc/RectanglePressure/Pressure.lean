module

public import SigmaModel.Statements.Loc.Rectangle
import SigmaModel.Proofs.Model.Trace.RowTrace
import SigmaModel.Defs.Reflection.PeriodLemmas
import SigmaModel.Proofs.Bg.Oper.Powers.SpectralPowers
import SigmaModel.Proofs.Bg.Oper.Insertion.Trace
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Rectangular pressure and excess

`LocPressureExists` and `LocRectanglePressure` (L2770–L2771, L2779).
The row trace gives convexity and coordinatewise monotonicity. A uniform bond bound then
gives the joint pressure as the infimum of the normalized log partition functions.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace SigmaModel

namespace RectanglePressure

private theorem bond_energy_le {n t w : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (q : Config (Site t w) n) (x : Site t w) (i : Fin 2) :
    bondEnergy β q x i ≤ 2 * β := by
  have hn (s : Sph n) : ‖(s : Amb n)‖ = 1 := mem_sphere_zero_iff_norm.1 s.property
  have h := norm_sub_le (q x : Amb n) (q (x + step t w i) : Amb n)
  rw [hn, hn] at h
  unfold bondEnergy
  calc
    _ ≤ β / 2 * (1 + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) (by positivity)
    _ = 2 * β := by ring

private theorem torus_energy_le {n t w : ℕ} [NeZero t] [NeZero w] {β : ℝ}
    (hβ : 0 ≤ β) (q : Config (Site t w) n) :
    torusEnergy β q ≤ 4 * β * ((t : ℝ) * w) := by
  simp only [torusEnergy, energyOn, bondsMeeting_univ]
  calc
    _ ≤ ∑ _ : Fin 2, ∑ _ : Site t w, 2 * β :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => bond_energy_le hβ q _ _
    _ = _ := by
      simp [Fintype.card_prod, ZMod.card, nsmul_eq_mul]
      ring

private theorem partition_lower_bound {n t w : ℕ} [NeZero t] [NeZero w] {β : ℝ}
    (hn : 3 ≤ n) (hβ : 0 ≤ β) :
    Real.exp (-(4 * β * ((t : ℝ) * w))) ≤ partitionFn β t w n := by
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  let : IsProbabilityMeasure (productUnif (Site t w) n) := by
    unfold productUnif
    infer_instance
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hc : Continuous (fun q : Config (Site t w) n => Real.exp (-torusEnergy β q)) :=
    Real.continuous_exp.comp (continuous_energyOn β Finset.univ).neg
  have hi := hc.integrable_of_hasCompactSupport (μ := productUnif (Site t w) n)
    (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ _ : Config (Site t w) n, Real.exp (-(4 * β * ((t : ℝ) * w)))
        ∂productUnif (Site t w) n := by simp
    _ ≤ _ := integral_mono (integrable_const _) hi fun q =>
      Real.exp_le_exp.mpr (neg_le_neg (torus_energy_le hβ q))

private noncomputable def logDensity (n : ℕ) (β : ℝ) (t w : ℕ)
    [NeZero t] [NeZero w] : ℝ :=
  Real.log (partitionFn β t w n) / ((t : ℝ) * w)

private theorem area_pos (t w : ℕ) [NeZero t] [NeZero w] : 0 < (t : ℝ) * w :=
  mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne t)))
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne w)))

private theorem log_density_lower_bound {n t w : ℕ} [NeZero t] [NeZero w] {β : ℝ}
    (hn : 3 ≤ n) (hβ : 0 ≤ β) :
    -(4 * β) ≤ logDensity n β t w := by
  have harea := area_pos t w
  have h := Real.log_le_log (Real.exp_pos _)
    (partition_lower_bound (t := t) (w := w) hn hβ)
  rw [Real.log_exp] at h
  exact (le_div_iff₀ harea).2 (by simpa only [neg_mul] using h)

private noncomputable def powerSum {ι : Type*} (s : ι → ℝ) (a : ℝ) : ℝ :=
  ∑' i, s i ^ a

private theorem row_power_sums {n w : ℕ} [NeZero w] {β : ℝ}
    (hn : 3 ≤ n) (hβ : 0 < β) (hw : 3 ≤ w) :
    ∃ (ι : Type) (s : ι → ℝ), (∀ i, 0 ≤ s i) ∧
      (∀ a : ℝ, 2 ≤ a → Summable (fun i => s i ^ a)) ∧
      (∀ (t : ℕ) [NeZero t], 3 ≤ t → powerSum s (t : ℝ) = partitionFn β t w n) := by
  obtain ⟨K, hK, _⟩ := (RowTrace.proof n hn β hβ w hw).1
  obtain ⟨_, _, ⟨ι, e, s, he⟩, htrace⟩ := (RowTrace.proof n hn β hβ w hw).2 K hK
  obtain ⟨hs, htrace⟩ := htrace ι e s he
  obtain ⟨P, hP⟩ := Bg.TraceSpectralPowers.proof _ K ι e s he
  have hint := (Bg.TracePowerLaws.proof _ K ι e s P he hP).1
  have hreal := Bg.TraceRealPowers.proof _ K ι e s P he hP hs
  refine ⟨ι, s, fun i => (he i).1.1, fun a ha => (hreal a ha).1, ?_⟩
  intro t _ ht
  have ht' : (2 : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr (by omega : 2 ≤ t)
  have h := (hreal t ht').2.symm
  rw [hint t, (htrace t ht).2] at h
  exact Complex.ofReal_inj.mp h

private theorem log_power_mean_antitone {ι : Type*} {s : ι → ℝ}
    (hs : ∀ i, 0 ≤ s i) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (hU : 0 < powerSum s u) (hV : 0 < powerSum s v)
    (hSu : Summable (fun i => s i ^ u)) (hSv : Summable (fun i => s i ^ v)) :
    Real.log (powerSum s v) / v ≤ Real.log (powerSum s u) / u := by
  have hratio : 1 ≤ v / u := (le_div_iff₀ hu).2 (by simpa using huv)
  have hterm (i : ι) :
      s i ^ v / powerSum s u ^ (v / u) ≤ s i ^ u / powerSum s u := by
    have hpow : (s i ^ u) ^ (v / u) = s i ^ v := by
      rw [← Real.rpow_mul (hs i), show u * (v / u) = v by field_simp]
    have hi : s i ^ u ≤ powerSum s u :=
      hSu.le_tsum i fun j _ => Real.rpow_nonneg (hs j) u
    rw [← hpow, ← Real.div_rpow (Real.rpow_nonneg (hs i) _) hU.le]
    exact Real.rpow_le_self_of_le_one (div_nonneg (Real.rpow_nonneg (hs i) _) hU.le)
      ((div_le_one hU).2 hi) hratio
  have hbound : powerSum s v ≤ powerSum s u ^ (v / u) := by
    apply (div_le_one (Real.rpow_pos_of_pos hU _)).1
    rw [powerSum, ← tsum_div_const]
    calc
      _ ≤ ∑' i, s i ^ u / powerSum s u :=
        Summable.tsum_le_tsum hterm (hSv.div_const _) (hSu.div_const _)
      _ = 1 := by
        rw [tsum_div_const]
        exact div_self hU.ne'
  have hlog := Real.log_le_log hV hbound
  rw [Real.log_rpow hU] at hlog
  apply (div_le_div_iff₀ (hu.trans_le huv) hu).2
  calc
    _ ≤ (v / u * Real.log (powerSum s u)) * u := mul_le_mul_of_nonneg_right hlog hu.le
    _ = _ := by field_simp

private theorem log_power_sum_midpoint {ι : Type*} {s : ι → ℝ}
    (hs : ∀ i, 0 ≤ s i) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hU : 0 < powerSum s u) (hV : 0 < powerSum s v)
    (hM : 0 < powerSum s ((u + v) / 2))
    (hSu : Summable (fun i => s i ^ u)) (hSv : Summable (fun i => s i ^ v)) :
    2 * Real.log (powerSum s ((u + v) / 2)) ≤
      Real.log (powerSum s u) + Real.log (powerSum s v) := by
  have hsq (a : ℝ) (i : ι) : (s i ^ (a / 2)) ^ (2 : ℝ) = s i ^ a := by
    rw [← Real.rpow_mul (hs i), div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hmul (i : ι) : s i ^ (u / 2) * s i ^ (v / 2) = s i ^ ((u + v) / 2) := by
    rw [← Real.rpow_add_of_nonneg (hs i) (by positivity) (by positivity), add_div]
  have hcs := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
    (fun i => Real.rpow_nonneg (hs i) (u / 2)) (fun i => Real.rpow_nonneg (hs i) (v / 2))
    (by simpa only [hsq] using hSu) (by simpa only [hsq] using hSv)
  simp only [hsq, hmul] at hcs
  have hlog : Real.log (powerSum s ((u + v) / 2)) ≤
      Real.log (powerSum s u ^ (1 / 2 : ℝ) * powerSum s v ^ (1 / 2 : ℝ)) :=
    Real.log_le_log hM hcs
  rw [Real.log_mul (Real.rpow_pos_of_pos hU _).ne' (Real.rpow_pos_of_pos hV _).ne',
    Real.log_rpow hU, Real.log_rpow hV] at hlog
  linarith

/-- The row spectrum controls log partition functions at fixed width. -/
private theorem row_log_estimates {n w : ℕ} [NeZero w] {β : ℝ}
    (hn : 3 ≤ n) (hβ : 0 < β) (hw : 3 ≤ w) :
    (∀ (t : ℕ) [NeZero t], 3 ≤ t →
      2 * Real.log (partitionFn β (t + 1) w n) ≤
        Real.log (partitionFn β t w n) + Real.log (partitionFn β (t + 2) w n)) ∧
    (∀ (t v : ℕ) [NeZero t] [NeZero v], 3 ≤ t → t ≤ v →
      logDensity n β v w ≤ logDensity n β t w) := by
  obtain ⟨ι, s, hs, hsum, hpart⟩ := row_power_sums hn hβ hw
  have hpos (t : ℕ) [NeZero t] (ht : 3 ≤ t) : 0 < powerSum s (t : ℝ) := by
    rw [hpart t ht]
    exact (Real.exp_pos _).trans_le (partition_lower_bound hn hβ.le)
  have hsums (t : ℕ) (ht : 3 ≤ t) : Summable (fun i => s i ^ (t : ℝ)) :=
    hsum t (Nat.cast_le.mpr (by omega : 2 ≤ t))
  constructor
  · intro t _ ht
    have havg : ((t : ℝ) + ((t + 2 : ℕ) : ℝ)) / 2 = ((t + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    have hm := log_power_sum_midpoint hs (Nat.cast_nonneg t) (Nat.cast_nonneg (t + 2))
      (hpos t ht) (hpos (t + 2) (by omega))
      (by rw [havg]; exact hpos (t + 1) (by omega))
      (hsums t ht) (hsums (t + 2) (by omega))
    rwa [havg, hpart t ht, hpart (t + 1) (by omega), hpart (t + 2) (by omega)] at hm
  · intro t v _ _ ht htv
    have hv := ht.trans htv
    have htpos : 0 < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have h := log_power_mean_antitone hs htpos (Nat.cast_le.mpr htv) (hpos t ht) (hpos v hv)
      (hsums t ht) (hsums v hv)
    rw [hpart t ht, hpart v hv] at h
    simpa only [logDensity, div_div] using div_le_div_of_nonneg_right h (Nat.cast_nonneg w)

private theorem log_density_le {n t w t' w' : ℕ}
    [NeZero t] [NeZero w] [NeZero t'] [NeZero w'] {β : ℝ}
    (hn : 3 ≤ n) (hβ : 0 < β) (ht : 3 ≤ t) (hw : 3 ≤ w) (htt' : t ≤ t') (hww' : w ≤ w') :
    logDensity n β t' w' ≤ logDensity n β t w := by
  have hswap (a b : ℕ) [NeZero a] [NeZero b] :
      logDensity n β a b = logDensity n β b a := by
    unfold logDensity
    rw [partitionFn_swap n a b β, mul_comm]
  calc
    _ ≤ logDensity n β t w' := (row_log_estimates hn hβ (hw.trans hww')).2 t t' ht htt'
    _ = logDensity n β w' t := hswap t w'
    _ ≤ logDensity n β w t := (row_log_estimates hn hβ ht).2 w w' hw hww'
    _ = _ := hswap w t

private theorem pressure_le_log_density {n t w : ℕ} [NeZero t] [NeZero w] {β p : ℝ}
    (hn : 3 ≤ n) (hβ : 0 < β) (ht : 3 ≤ t) (hw : 3 ≤ w) (hp : IsPressure n β p) :
    p ≤ logDensity n β t w := by
  apply le_of_tendsto hp
  filter_upwards [eventually_ge_atTop ((t, w) : ℕ × ℕ)] with a ha
  exact log_density_le hn hβ ht hw
    (ha.1.trans (Nat.le_add_right a.1 3)) (ha.2.trans (Nat.le_add_right a.2 3))

private theorem normalized_excess {n t w : ℕ} [NeZero t] [NeZero w] {β p : ℝ} :
    excess n β p t w / ((t : ℝ) * w) = logDensity n β t w - p := by
  rw [excess, logDensity, sub_div, mul_div_cancel_left₀ _ (area_pos t w).ne']

end RectanglePressure

open RectanglePressure in
theorem LocPressureExists.proof : LocPressureExists.Stmt := by
  intro n hn β hβ
  let f (s : ℕ × ℕ) := logDensity n β (s.1 + 3) (s.2 + 3)
  have hanti : Antitone f := by
    intro a b hab
    exact log_density_le hn hβ (by omega) (by omega)
      (Nat.add_le_add_right hab.1 3) (Nat.add_le_add_right hab.2 3)
  have hbdd : BddBelow (Set.range f) := by
    refine ⟨-(4 * β), ?_⟩
    rintro _ ⟨s, rfl⟩
    exact log_density_lower_bound (t := s.1 + 3) (w := s.2 + 3) hn hβ.le
  exact ⟨⨅ s, f s, tendsto_atTop_ciInf hanti hbdd⟩

open RectanglePressure in
theorem LocRectanglePressure.proof : LocRectanglePressure.Stmt := by
  intro n hn β p hβ hp t w _ _ ht hw
  dsimp only
  have hp' := (le_div_iff₀ (area_pos t w)).1 (pressure_le_log_density hn hβ ht hw hp)
  have hnonneg : 0 ≤ excess n β p t w := by
    unfold excess
    exact sub_nonneg.mpr (by simpa only [mul_comm p] using hp')
  have htconv := (row_log_estimates hn hβ hw).1 t ht
  have hwconv := (row_log_estimates hn hβ ht).1 w hw
  rw [← partitionFn_swap n t (w + 1) β, ← partitionFn_swap n t w β,
    ← partitionFn_swap n t (w + 2) β] at hwconv
  refine ⟨hnonneg, ?_, ?_, ?_, ?_⟩
  · unfold excess
    push_cast
    nlinarith only [htconv]
  · unfold excess
    push_cast
    nlinarith only [hwconv]
  · rw [normalized_excess, normalized_excess]
    exact sub_le_sub_right (log_density_le hn hβ ht hw (Nat.le_succ t) le_rfl) p
  · rw [normalized_excess, normalized_excess]
    exact sub_le_sub_right (log_density_le hn hβ ht hw le_rfl (Nat.le_succ w)) p

end SigmaModel
