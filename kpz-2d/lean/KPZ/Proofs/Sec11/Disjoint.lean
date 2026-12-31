module

import KPZ.Proofs.Sec11.Derivative.AreaScale
import KPZ.Proofs.Sec11.Kernels.GridCut
import KPZ.Proofs.Closed.GrowthUpperBound
import KPZ.Proofs.Closed.SizeGrows
import KPZ.Proofs.Common.Growth
import KPZ.Proofs.Sec11.Units.Scale
public import KPZ.Statements.Sec11.Meetings
public import KPZ.Statements.Sec11.Existence
public import KPZ.Statements.Sec11.Units
public import KPZ.Statements.Sec10.Boxes
import KPZ.Proofs.Sec11.Disjoint.Approximation
import KPZ.Proofs.Sec11.Disjoint.Torus
import KPZ.Statements.Sec11.LimitInstances
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Continuity

/-! # Lemma 11.8: Two disjoint optimal paths

Round in the limit, apply disjoint occurrence and confinement on the torus, and
transfer the open and closed finite-slice events by portmanteau.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace KPZ.DisjointPaths

private theorem torusError_tendsto (N k : ℕ) {ε δ C c : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hC : 0 < C) (hc : 0 < c) :
    Tendsto (fun n => torusError N (mesh k n) n ε δ C c) atTop (𝓝 0) := by
  let w (n : ℕ) := (n : ℝ) + 1
  let D := (2 * (N : ℝ) + 3) ^ 4 * C
  have hw : Tendsto w atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(4 * k + 1 : ℕ))
    (c * ε ^ 2) (by positivity)).comp hw).const_mul D
  rw [mul_zero] at hlim
  have hu := (ENNReal.continuous_ofReal.tendsto 0).comp hlim
  rw [ENNReal.ofReal_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => bot_le) ?_
  intro n
  have hw1 : 1 ≤ w n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hk1 := one_le_pow₀ hw1 (n := k)
  have hpow : w n ≤ w n ^ (1 + δ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hw1
      (show (1 : ℝ) ≤ 1 + δ by linarith)
  have hmesh : (mesh k n : ℝ) = w n ^ k := by simp [mesh, w]
  change torusError N (mesh k n) n ε δ C c ≤
    ENNReal.ofReal (D * (w n ^ (↑(4 * k + 1 : ℕ) : ℝ) * Real.exp (-(c * ε ^ 2) * w n)))
  rw [torusError, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  change w n * (2 * (N : ℝ) * (mesh k n : ℝ) + 3) ^ 4 *
    (C * Real.exp (-c * ε ^ 2 * w n ^ (1 + δ))) ≤ _
  rw [hmesh]
  have hbase : 2 * (N : ℝ) * w n ^ k + 3 ≤ (2 * (N : ℝ) + 3) * w n ^ k := by
    nlinarith only [hk1]
  have hexp : -c * ε ^ 2 * w n ^ (1 + δ) ≤ -(c * ε ^ 2) * w n := by
    rw [show -c * ε ^ 2 = -(c * ε ^ 2) by ring]
    exact mul_le_mul_of_nonpos_left hpow (neg_nonpos.2 (by positivity))
  calc
    _ ≤ w n * ((2 * (N : ℝ) + 3) * w n ^ k) ^ 4 *
        (C * Real.exp (-(c * ε ^ 2) * w n)) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase 4) (zero_le_one.trans hw1))
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hC.le) (by positivity) (by positivity)
    _ = _ := by
      have hcast : 4 * (k : ℝ) + 1 = ((4 * k + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast, Real.rpow_natCast, mul_pow, ← pow_mul, Nat.mul_comm k 4, pow_succ (w n) (4 * k)]
      dsimp only [D]
      ring

private theorem measure_of_eventually_mem {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    {A : Set Ω} {E : ℕ → Set Ω} {e : ℕ → ℝ≥0∞} {b : ℝ≥0∞}
    (hA : ∀ᵐ ω ∂P, ω ∈ A → ∀ᶠ n in atTop, ω ∈ E n)
    (hE : ∀ n, P (E n) ≤ e n + b) (he : Tendsto e atTop (𝓝 0)) :
    P A ≤ b := by
  let F (i : ℕ) := ⋂ j ≥ i, E j
  have hsub : A ≤ᵐ[P] ⋃ i, F i := by
    filter_upwards [hA] with ω hω hmem
    obtain ⟨i, hi⟩ := eventually_atTop.1 (hω hmem)
    exact mem_iUnion.2 ⟨i, mem_iInter.2 fun j => mem_iInter.2 fun hj => hi j hj⟩
  have hmono : Monotone F := fun _ _ hij => iInter₂_mono' fun j hj => ⟨j, hij.trans hj, Subset.rfl⟩
  refine (measure_mono_ae hsub).trans ?_
  rw [hmono.measure_iUnion]
  refine iSup_le fun i => ?_
  have hlim := he.add tendsto_const_nhds (b := b)
  rw [zero_add] at hlim
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [eventually_ge_atTop i] with j hj
  exact (measure_mono (iInter₂_subset j hj)).trans (hE j)

private theorem eventually_torus {η : Mollifier} {Cw δ cs G : ℝ}
    (hG : HasUniformGrowthBounds η Cw δ cs G) {S : ℕ → KernelScale Cw}
    (h : IsJointScaling η S) (n N : ℕ) {K ε z z' : ℝ} (hε : 0 < ε) (hz : z' < z) :
    ∀ᶠ j in atTop,
      2 ≤ (S j).T / (n + 1 : ℝ) ∧
      K * Real.sqrt G * (S j).radius η ≤ (S j).side.toReal ∧
      4 * (N + (1 : ℝ)) * (S j).radius η ≤ (S j).side.toReal ∧
      (S j).d ≤ ε * (S j).radius η ∧
      (n + 1 : ℝ) * (Real.log 2 / (S j).size η (S j).T) ≤ z - z' := by
  have hw : 0 < (n + 1 : ℝ) := by positivity
  have hL := KernelEstimates.size_tendsto_atTop hG h
  have hR := DerivativeProof.radius_tendsto_atTop h
  filter_upwards [h.1.eventually_ge_atTop (2 * (n + 1 : ℝ)),
    h.2.eventually_ge_atTop (max (K * Real.sqrt G) (4 * (N + (1 : ℝ)))),
    hR.eventually_ge_atTop (1 / ε),
    hL.eventually_ge_atTop ((n + 1 : ℝ) * Real.log 2 / (z - z'))] with j ht hs hr hsize
  have htpos : 0 < (S j).T := (mul_pos zero_lt_two hw).trans_le ht
  have hrad := Units.radius_pos (η := η) (S j) htpos
  refine ⟨(le_div_iff₀ hw).2 ht, (le_div_iff₀ hrad).1 ((le_max_left _ _).trans hs),
    (le_div_iff₀ hrad).1 ((le_max_right _ _).trans hs), ?_, ?_⟩
  · exact (S j).window.d_le_one.trans (by simpa only [mul_comm] using (div_le_iff₀ hε).1 hr)
  · rw [← mul_div_assoc, div_le_iff₀ (Units.size_pos (η := η) (S j) _)]
    exact (div_le_iff₀ (sub_pos.2 hz)).1 hsize |>.trans_eq (mul_comm _ _)

private def gainEvent {Ω : Type} (L : Ω → Landscape) (M z' : ℝ) : Set Ω :=
  {ω | (z' : EReal) ≤
    ⨆ (x : Plane) (y : Plane) (_ : ‖x‖ < M + 1 ∧ ‖y‖ < M + 1),
      (landscapeGain (L ω) 0 1 zero_lt_one x y : EReal)}

private theorem fixed_grid_bound {η : Mollifier} {Cw : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Landscape × LimitHeight} {S : ℕ → StationaryScale η Cw}
    (hS : StrongLimitAlong P Z S)
    (hmax : ∀ᵐ ω ∂P, ∀ (s u t : ℝ) (hsu : s < u) (hut : u < t),
      HasMaxCompositionAt (Z ω).1 s u t hsu hut)
    (N m n : ℕ) {M ε z z' : ℝ} {e : ℝ≥0∞}
    (hpre : ∀ᶠ j in atTop,
      (S j).toKernelScale.P (torusSlices (S j).toKernelScale η n ⁻¹' twoHigh N m n M ε z) ≤
        e + ((S j).toKernelScale.P
          (torusSlices (S j).toKernelScale η n ⁻¹' oneHigh N m n M ε z')) ^ (2 : ℕ)) :
    P ((fun ω => slices (Z ω).1 n) ⁻¹' twoHigh N m n M ε z) ≤
      e + (P (gainEvent (fun ω => (Z ω).1) M z')) ^ (2 : ℕ) := by
  let v (ω : Ω) := slices (Z ω).1 n
  have hconv := (hS.2.2 (n + 1) 0 (times n) (fun _ => 0)).continuous_comp continuous_fst
  have hp := portmanteau_bound hconv (isOpen_twoHigh N m n M ε z)
    (isClosed_oneHigh N m n M ε z') e hpre
  have hu : v ⁻¹' oneHigh N m n M ε z' ≤ᵐ[P] gainEvent (fun ω => (Z ω).1) M z' := by
    filter_upwards [hmax] with ω hω hmem
    obtain ⟨p, hp⟩ := hmem
    have hg := hp.trans (chainValue_le_gain hω (positions p))
    have hx : ‖positions p 0‖ < M + 1 := p.2.2.1.trans_lt (by linarith)
    have hy : ‖positions p (Fin.last (n + 1))‖ < M + 1 := p.2.2.2.1.trans_lt (by linarith)
    exact (EReal.coe_le_coe_iff.2 hg).trans
      (le_iSup_of_le _ (le_iSup_of_le _ (le_iSup_of_le ⟨hx, hy⟩ le_rfl)))
  exact hp.trans (add_le_add_right (pow_le_pow_left' (measure_mono_ae hu) 2) e)

end KPZ.DisjointPaths

namespace KPZ

open DisjointPaths

/-- Lemma 11.8, using max composition, the window estimate, and periodic box bounds. -/
public theorem strong_limit_disjoint_path_probability_le_sq_holds_of
    (h1 : KPZ.strong_limit_max_composition_all_times.Stmt)
    (h2 : KPZ.strong_limit_window_bounds.Stmt) (h3 : KPZ.PeriodicBoxBounds.Stmt) :
    KPZ.strong_limit_disjoint_path_probability_le_sq.Stmt := by
  intro η Cw hCw Ω _ P _ Z hz M z z' _hM hzz event
  obtain ⟨S, hS⟩ := hz
  obtain ⟨δ, cs, G, hG⟩ := KPZ.uniformGrowthBounds_of_statements sizeGrows growthUpperBound η Cw hCw
  have hcs : 0 ≤ cs := hG.1.le.trans hG.2.1
  let α := δ / (2 + 2 * cs)
  have hα : 0 < α := div_pos hG.1 (by positivity)
  obtain ⟨C, c, _hC, _hc, hwindow⟩ := h2 η Cw δ cs G α hCw hG hα le_rfl
  obtain ⟨U, _, hU, _, hwin⟩ := hwindow Ω P Z ⟨S, hS⟩ (Icc 0 1) ordConnected_Icc
    (fun s hs t ht => by linarith only [hs.1, ht.2])
  have hmax := (h1 η Cw hCw Ω P Z ⟨S, hS⟩).mono fun _ h => h.1
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((C + 1) / (δ / 6))
  let k := k₀ + 1
  have hk : 0 < k := Nat.succ_pos _
  have hδ6 : 0 < δ / 6 := div_pos hG.1 (by norm_num)
  have hkC : C + 1 < (k : ℝ) * (δ / 6) := by
    have hh := (div_lt_iff₀ hδ6).1 hk₀
    exact hh.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k₀) hδ6.le)
  let r := (z + z') / 2
  have hr : r < z := by dsimp [r]; linarith
  have hr' : z' < r := by dsimp [r]; linarith
  obtain ⟨K, D, d, _, hD, hd, ht⟩ := torus_bound h3 hCw hG
  let b := (P (gainEvent (fun ω => (Z ω).1) M z')) ^ (2 : ℕ)
  have hloc (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
      P {ω | localized (Z ω).1 M N (2 * ε) z} ≤ b := by
    let E n := (fun ω => slices (Z ω).1 n) ⁻¹' twoHigh N (mesh k n) n M ε r
    have hE (n : ℕ) : P (E n) ≤ torusError N (mesh k n) n ε δ D d + b := by
      apply fixed_grid_bound hS hmax
      filter_upwards [eventually_torus hG hS.1 n N (K := K) hε hr'] with j hj
      exact ht (S j).toKernelScale N (mesh k n) n M ε r z' hε
        hj.1 hj.2.1 hj.2.2.1 hj.2.2.2.1 hj.2.2.2.2
    refine measure_of_eventually_mem P ?_ hE (torusError_tendsto N k hε hG.1 hD hd)
    filter_upwards [hwin] with ω hω hlocω
    apply eventually_rounded_pair hε hr (hU ω) hG.1 hk hkC ?_ hlocω
    intro W s t hs hW hs' ht' hdt x y x' y' hx hy hx' hy' hdist
    simpa only [sub_self, abs_zero, add_zero, zero_add] using
      hω.2 W s t s t hs hs hW hs' ht' hs' ht' hdt hdt x y x' y' hx hy hx' hy'
        (by simpa only [sub_self, abs_zero, add_zero, zero_add] using hdist)
  let A (j : ℕ) := {ω | localized (Z ω).1 M j (1 / ((j : ℝ) + 1)) z}
  have he : event = ⋃ j, A j := by
    ext ω
    constructor
    · rintro ⟨X, Y, hX, hY, hend, hno, hGX, hGY⟩
      exact mem_iUnion.2 (exists_localized hX hY hend hno hGX hGY)
    · intro h
      obtain ⟨j, X, Y, hX, hY, hend, _, hsep, hGX, hGY⟩ := mem_iUnion.1 h
      refine ⟨X, Y, hX, hY, hend, ?_, hGX, hGY⟩
      rintro ⟨u, hu, heq⟩
      have hh := hsep u hu
      rw [heq, dist_self] at hh
      exact (not_le_of_gt (by positivity : 0 < 1 / ((j : ℝ) + 1))) hh
  have hmono : Monotone A := by
    intro i j hij ω hw
    exact localized_mono (by exact_mod_cast hij)
      (one_div_le_one_div_of_le (by positivity) (add_le_add_left (by exact_mod_cast hij) _)) hw
  rw [he]
  refine ⟨NullMeasurableSet.iUnion (fun j => localized_nullMeasurable P hS.2.1.fst _ _ _ _), ?_⟩
  change P (⋃ j, A j) ≤ b
  rw [hmono.measure_iUnion]
  apply iSup_le
  intro j
  have hh := hloc j (1 / (2 * ((j : ℝ) + 1))) (by positivity)
  rwa [show 2 * (1 / (2 * ((j : ℝ) + 1))) = 1 / ((j : ℝ) + 1) by field_simp] at hh

end KPZ
