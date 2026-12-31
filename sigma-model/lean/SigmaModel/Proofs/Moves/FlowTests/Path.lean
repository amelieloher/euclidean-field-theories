module

public import SigmaModel.Proofs.Moves.FlowTests.EnergyPath
public import SigmaModel.Proofs.Moves.FlowTests.Geometry
public import SigmaModel.Proofs.Compact.Quartic.Normalized

/-!
# The configurations along the projected flow (CompactRegularFlowTests)

P2:L1594, L1640–1647. Slope and curvature of an energy read along the path, the change of the
chord powers, and the local tests which follow from it.
-/

public section

open SigmaModel.Compact SigmaModel.PairTrace Set
open scoped Topology

namespace SigmaModel.CompactRegularFlowTests

variable {n R : ℕ} [NeZero R]

omit [NeZero R] in
theorem path_eq_flowConfig {η : Site R R → ℝ} {z : Sph n} {q : Config (Site R R) n}
    {Q : ℝ → Config (Site R R) n} (hQ : IsProjectedPath η z q Q) (t : ℝ) :
    Q t = flowConfig η z q t := by
  funext x
  exact Subtype.ext (hQ t x)

omit [NeZero R] in
/-- The slope and curvature of an energy are the derivatives of it along the path. -/
theorem flow_first_second {η : Site R R → ℝ} {z : Sph n} {q : Config (Site R R) n}
    {B : Config (Site R R) n → ℝ} {f1 f2 : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (h0 : (0 : ℝ) ∈ J) (h1 : ∀ t ∈ J, HasDerivAt (fun t => B (flowConfig η z q t)) (f1 t) t)
    (h2 : ∀ t ∈ J, HasDerivAt f1 (f2 t) t) [Fintype (Site R R)] :
    flowFirst η B q z = f1 0 ∧ flowSecond η B q z = f2 0 := by
  have he : (fun t => normalizedExtension B (fun x => projectedFlow (η x) t z (q x))) =
      fun t => B (flowConfig η z q t) :=
    funext fun t => normalizedExtension_flow η z q B t
  have hd : deriv (fun t => B (flowConfig η z q t)) =ᶠ[𝓝 0] f1 := by
    filter_upwards [hJ.mem_nhds h0] with t ht
    exact (h1 t ht).deriv
  rw [flowFirst, flowSecond, he]
  exact ⟨(h1 0 h0).deriv, hd.deriv_eq.trans (h2 0 h0).deriv⟩

/-! ### Smoothness of the energies on the sphere product -/

theorem smooth_sum {U V : Config (Site R R) n → ℝ} {q : Config (Site R R) n}
    (hU : ContDiffAt ℝ 2 (normalizedExtension U) (fun x => (q x : Amb n)))
    (hV : ContDiffAt ℝ 2 (normalizedExtension V) (fun x => (q x : Amb n))) (s : ℝ) :
    ContDiffAt ℝ 2 (normalizedExtension (fun v => s * (U v + V v)))
      (fun x => (q x : Amb n)) := by
  refine ((hU.add hV).const_smul s).congr_of_eventuallyEq ?_
  have hne : ∀ᶠ v in 𝓝 (fun x => (q x : Amb n)), ∀ x, v x ≠ 0 := by
    rw [Filter.eventually_all]
    exact fun x => (continuous_apply x).continuousAt.eventually_ne
      (CompactLocalCentres.spin_ne_zero (q x))
  filter_upwards [hne] with v hv
  simp [normalizedExtension, hv]

theorem smooth_energy {τ C c : ℝ} {U : Config (Site R R) n → ℝ}
    (hU : IsRegularEnergy τ C c U) {q : Config (Site R R) n} (hq : q ∈ chart τ) :
    ContDiffAt ℝ 2 (normalizedExtension U) (fun x => (q x : Amb n)) :=
  (CompactQuartic.smooth_at_config hU.1 hq).of_le (by decide)

/-! ### The chord powers along the path -/

variable (η : Site R R → ℝ) (z : Sph n) (q : Config (Site R R) n)

omit [NeZero R] in
theorem chord_flow (t : ℝ) (e : Bond R) :
    chord (flowConfig η z q t) e ^ p =
      bondP (η e.1) (η e.tip) z (q e.1) (q e.tip) t := rfl

omit [NeZero R] in
theorem chord_start (e : Bond R) :
    chord q e ^ p = bondP (η e.1) (η e.tip) z (q e.1) (q e.tip) 0 := by
  rw [bondP, bondDiff_zero]
  rfl

/-- The sum of the sizes of the bonds to the power `5/2`. -/
@[expose] noncomputable def totalSize : ℝ :=
  ∑ e : Bond R, bondSize (η e.1) (η e.tip) (q e.1) (q e.tip) ^ (5 / 2 : ℝ)

theorem total_change (hη : ∀ x, η x ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 8)) :
    ∑ e : Bond R, |chord (flowConfig η z q t) e ^ p - chord q e ^ p| ≤
      bondConst * totalSize η q * t := by
  rw [totalSize, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [chord_flow, chord_start η z q]
  exact (bond_estimates _ _ z _ _ (hη _) (hη _) ht).2.2.2

omit [NeZero R] in
private theorem chord_still {P : Finset (Site R R)} {q q' : Config (Site R R) n}
    (h : ∀ x ∉ P, q' x = q x) (e : Bond R) (he : ¬ (e.1 ∈ P ∨ e.tip ∈ P)) :
    chord q' e ^ p - chord q e ^ p = 0 := by
  rw [not_or] at he
  unfold chord
  rw [h _ he.1, h _ he.2, sub_self]

theorem change_eq {P : Finset (Site R R)} {q q' : Config (Site R R) n}
    (h : ∀ x ∉ P, q' x = q x) :
    localPowerChange q q' P = ∑ e : Bond R, (chord q' e ^ p - chord q e ^ p) := by
  unfold localPowerChange
  refine Finset.sum_congr rfl fun e _ => ?_
  split
  · rfl
  · rename_i he
    rw [chord_still h e he]

theorem variation_eq {P : Finset (Site R R)} {q q' : Config (Site R R) n}
    (h : ∀ x ∉ P, q' x = q x) :
    localPowerVariation q q' P = ∑ e : Bond R, |chord q' e ^ p - chord q e ^ p| := by
  unfold localPowerVariation
  refine Finset.sum_congr rfl fun e _ => ?_
  split
  · rfl
  · rename_i he
    rw [chord_still h e he, abs_zero]

theorem energy_rise {rate : ℝ} (hr : 0 ≤ rate) (q q' : Config (Site R R) n) (x : Site R R) :
    weightedEnergy rate q' x ≤
      weightedEnergy rate q x + ∑ e : Bond R, |chord q' e ^ p - chord q e ^ p| := by
  unfold weightedEnergy
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  have h1 : Real.exp (-rate * bondDistance x e) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hr (Nat.cast_nonneg _))
  have h2 : Real.exp (-rate * bondDistance x e) * (chord q' e ^ p - chord q e ^ p) ≤
      |chord q' e ^ p - chord q e ^ p| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_nonneg _)).trans
      (mul_le_of_le_one_left (abs_nonneg _) h1)
  linarith

end SigmaModel.CompactRegularFlowTests
