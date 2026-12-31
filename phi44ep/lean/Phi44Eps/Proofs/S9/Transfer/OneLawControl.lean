module

public import Phi44Eps.Proofs.S9.Transfer.Cancel
public import Phi44Eps.Proofs.S9.Transfer.DriftControl
public import Phi44Eps.Proofs.S9.Transfer.Trace
public import Phi44Eps.Proofs.S9.Transfer.ValueBound
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S9.PathPosed.Kernels
import Phi44Eps.Proofs.S9.PathPosed.Systems
import Phi44Eps.Proofs.S9.Transfer.Decay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The control of a solution of the linear equation, situation (b)

The factor `ϰ_{r,b}` removes the term `-ϰT` of the equation e.src.linear (`hasDerivAt_lossFactor`). By e.src.point the derivatives of the orders at most 7 of `T_r` and `S_r` are controlled families, with the power 120 of the diameter (`IsLossSolution.control`), and so are the
trace and the drift term of the equation (`IsLossSolution.control_rhs`).
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Transfer

open PathPosed

/-! ### The factor of the loss -/

section Loss

variable {ϰ : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hϰ : ContinuousOn ϰ (Set.Icc a b))
include ha hϰ

private theorem continuousOn_rate : ContinuousOn (fun u => ϰ u / u) (Set.Icc a b) := hϰ.div continuousOn_id fun _ hu => (ha.trans_le hu.1).ne'

theorem hasDerivAt_lossFactor {r : ℝ} (hr : r ∈ Set.Ioo a b) : HasDerivAt (fun r => lossFactor ϰ r b) (lossFactor ϰ r b * (ϰ r / r)) r := by
  have hc := continuousOn_rate ha hϰ
  have hab := (hr.1.trans hr.2).le
  have h1 : IntervalIntegrable (fun u => ϰ u / u) volume r b := (hc.mono (by rw [Set.uIcc_of_le hr.2.le]; exact Set.Icc_subset_Icc_left hr.1.le)).intervalIntegrable
  have hmem : Set.Icc a b ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
  have h2 := intervalIntegral.integral_hasDerivAt_left h1 ((hc.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr) (hc.continuousAt hmem)
  refine h2.neg.exp.congr_deriv ?_
  rw [neg_neg]
  rfl

theorem continuousOn_lossFactor (hab : a ≤ b) : ContinuousOn (fun r => lossFactor ϰ r b) (Set.Icc a b) := by
  have hc := continuousOn_rate ha hϰ
  have h1 : IntervalIntegrable (fun u => ϰ u / u) volume a b := (hc.mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable
  have h2 := intervalIntegral.continuousOn_primitive_interval_left (μ := volume) (f := fun u => ϰ u / u) (a := a) (b := b) (by rw [Set.uIcc_of_le hab]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 h1)
  rw [Set.uIcc_of_le hab] at h2
  exact h2.neg.rexp

end Loss

/-! ### The kernel -/

theorem exists_flowKernel_decay (ε : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (M : ℕ) : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ r ∈ Set.Icc a b, ∀ y, |flowKernel ε r y| ≤ κ * (siteWeight y ^ M)⁻¹ := by
  have hb := ha.trans_le hab
  obtain ⟨C, hC, h⟩ := exists_flowKernel_le ε ha hab
  obtain ⟨C', hC', h'⟩ := exists_exp_le (c := 1 / (b + 1)) (by positivity) M
  refine ⟨b * (C * C'), by positivity, fun r hr y => ?_⟩
  have hr0 := ha.trans_le hr.1
  have h1 := h r hr y
  rw [abs_div, abs_of_pos hr0, div_le_iff₀ hr0] at h1
  have hw : 0 ≤ (siteWeight y ^ M)⁻¹ := inv_nonneg.2 (pow_nonneg (siteWeight_pos _).le _)
  calc _ ≤ C * Real.exp (-(1 / (b + 1) * siteNorm y)) * r := h1
    _ ≤ C * (C' * (siteWeight y ^ M)⁻¹) * b := mul_le_mul (mul_le_mul_of_nonneg_left (h' y) hC) hr.2 hr0.le (by positivity)
    _ = _ := by ring

theorem flowKernel_neg (ε r : ℝ) (y : Site) : flowKernel ε r (-y) = flowKernel ε r y := by
  rw [flowKernel, flowKernel, FlowRunning.smoothingKernel_neg]

theorem continuousOn_kernel (ε : ℝ) {a b : ℝ} (ha : 0 < a) (y : Site) : ContinuousOn (fun r => flowKernel ε r y) (Set.Icc a b) := by
  refine ((continuousOn_flowKernel ε (b := b) ha y).mul continuousOn_id).congr fun u hu => ?_
  exact (div_mul_cancel₀ _ (ha.trans_le hu.1).ne').symm

/-! ### The families -/

/-- Local functions of the source with bounds of all orders up to `n₀` are controlled. -/
theorem control_of_bounds {T : ℝ → SourceJet} {a b : ℝ} {n₀ N p : ℕ} (hJ : ∀ r ∈ Set.Icc a b, IsSourceJet (T r) ∧ IsLocalJet (T r)) (hb : ∀ n, 1 ≤ n → n ≤ n₀ → ∃ C, ∀ r ∈ Set.Icc a b, JetBound (T r) n N p C) (hN : 4 * n₀ ≤ N) {φ : Space → ℝ} (hφ : IsCutoffProfile φ)
    {n : ℕ} (hn : 1 ≤ n) (hn' : n + 1 ≤ n₀) : Control (cutSeq φ) (Set.Icc a b) T n N p := by
  refine ⟨fun r hr h hh => (hJ r hr).1.linear n hn h hh, hb n hn (by omega), fun r hr => measAt_of_local (hJ r hr).1 (hJ r hr).2 hn (N := N) (by omega) (fun m h1 h2 => ?_) hφ, fun r hr h hh x => IsLocalJet.tendsto_cut (hJ r hr).2 hφ hn hh x⟩
  obtain ⟨C, hC⟩ := hb m h1 (by omega)
  exact ⟨p, C, hC r hr⟩

section Solution

variable {ε : ℝ} {g : ℝ≥0∞} {lam a b : ℝ} {R₁ : ℝ≥0∞} {ϰ : ℝ → ℝ} {T S : ℝ → SourceJet} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (H : IsLossSolution ε g lam a R₁ ϰ T S) (ha : 1 ≤ a) (hb : ENNReal.ofReal b < R₁)
include hb

theorem lossSolution_mem {r : ℝ} (hr : r ∈ Set.Icc a b) : a ≤ r ∧ ENNReal.ofReal r < R₁ := ⟨hr.1, (ENNReal.ofReal_le_ofReal hr.2).trans_lt hb⟩

include H

include hε ha in
theorem lossSolution_bounds {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 7) : (∃ C, ∀ r ∈ Set.Icc a b, JetBound (T r) n 120 280 C) ∧ ∃ C, ∀ r ∈ Set.Icc a b, JetBound (S r) n 120 280 C := by
  obtain ⟨M, hM⟩ := H.bounded n hn b hb
  rcases le_or_gt 1 b with h1 | h1
  · obtain ⟨C, hC⟩ := exists_jetBound hε h1 (n := n) (N := 120) hn (by omega) M
    exact ⟨⟨C, fun r hr => (hC r ⟨ha.trans hr.1, hr.2⟩ (T r) (fun h hh => (H.jet r hr.1 (lossSolution_mem hb hr).2).1.linear n hn h hh) (hM r hr).1).mono le_rfl (by omega) le_rfl⟩,
      C, fun r hr => (hC r ⟨ha.trans hr.1, hr.2⟩ (S r) (fun h hh => (H.jet r hr.1 (lossSolution_mem hb hr).2).2.linear n hn h hh) (hM r hr).2).mono le_rfl (by omega) le_rfl⟩
  · exact ⟨⟨0, fun r hr => absurd (ha.trans (hr.1.trans hr.2)) (not_le.2 h1)⟩, 0, fun r hr => absurd (ha.trans (hr.1.trans hr.2)) (not_le.2 h1)⟩

include hε ha in
theorem lossSolution_control {φ : Space → ℝ} (hφ : IsCutoffProfile φ) {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 6) : Control (cutSeq φ) (Set.Icc a b) T n 120 280 ∧ Control (cutSeq φ) (Set.Icc a b) S n 120 280 :=
  ⟨control_of_bounds (n₀ := 7) (fun r hr => ⟨(H.jet r hr.1 (lossSolution_mem hb hr).2).1, (H.isLocal r hr.1 (lossSolution_mem hb hr).2).1⟩) (fun n h1 h2 => (lossSolution_bounds hε H ha hb h1 h2).1) (by norm_num) hφ hn (by omega),
    control_of_bounds (n₀ := 7) (fun r hr => ⟨(H.jet r hr.1 (lossSolution_mem hb hr).2).2, (H.isLocal r hr.1 (lossSolution_mem hb hr).2).2⟩) (fun n h1 h2 => (lossSolution_bounds hε H ha hb h1 h2).2) (by norm_num) hφ hn (by omega)⟩

include hε ha in
theorem lossSolution_tame {n₀ : ℕ} (hn₀ : n₀ ≤ 7) : TameFamily T a b n₀ 120 := by
  refine ⟨fun r hr => (H.jet r hr.1 (lossSolution_mem hb hr).2).1, fun n hn hn' => ?_, fun n hn h hh q hq => (H.continuous n hn h hh q hq).mono fun r hr => lossSolution_mem hb hr⟩
  obtain ⟨C, hC⟩ := (lossSolution_bounds hε H ha hb hn (hn'.trans hn₀)).1
  exact ⟨280, C, hC⟩

/-- The right side of the equation for `ϰ_{r,b} T_r`, without the loss. -/
@[expose] noncomputable def lossRhs (ε : ℝ) (g : ℝ≥0∞) (lam b : ℝ) (ϰ : ℝ → ℝ) (T S : ℝ → SourceJet) (r : ℝ) : SourceJet := fun l h q =>
  lossFactor ϰ r b * (1 / 2 * jetTrace (flowKernel ε r) (T r) l h q + jetDrift (flowKernel ε r) (logZJet ε g lam r) (T r) l h q + S r l h q)

include hε ha in
theorem lossSolution_rhs {C : ℝ} {Cl cl : ℕ → ℝ} (HL : LawBounds ε g lam C Cl cl (Set.Icc a b)) (hab : a ≤ b) {φ : Space → ℝ} (hφ : IsCutoffProfile φ) {l : ℕ} (hl : 1 ≤ l) (hl' : l ≤ 4) :
    Control (cutSeq φ) (Set.Icc a b) (lossRhs ε g lam b ϰ T S) l 100 281 := by
  have ha0 := one_pos.trans_le ha
  have hψ := isCutSeq hφ
  have hϰ : ContinuousOn ϰ (Set.Icc a b) := H.continuous_loss.mono fun r hr => lossSolution_mem hb hr
  have hc (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 6) := lossSolution_control hε H ha hb hφ h1 h2
  obtain ⟨κ, hκ, hQ⟩ := exists_flowKernel_decay ε ha0 hab 385
  have h1 : Control (cutSeq φ) (Set.Icc a b) (fun r => jetTrace (flowKernel ε r) (T r)) l 100 281 := by
    refine (Control.wTrace (N := 100) hψ ((hc (l + 1 + 1) (by omega) (by omega)).1.mono (by norm_num) le_rfl) hl (K := fun r p => flowKernel ε r (p.1 - p.2)) (κ := κ) fun r hr p => ?_).mono le_rfl (by norm_num)
    exact (hQ r hr _).trans (mul_le_of_le_one_right hκ (inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_weight _))))
  have hW (m : ℕ) (_ : m ≤ l) : Control (cutSeq φ) (Set.Icc a b) (logZJet ε g lam) (m + 1) 384 1 := by
    have h := control_logZ (a := a) (b := b) (ν := 1) hε (by simpa only [one_mul] using HL) one_pos (by simpa only [one_mul] using ha) hφ (n := m + 1) (by omega) 384
    simpa only [one_mul] using h
  have h2 : Control (cutSeq φ) (Set.Icc a b) (fun r => jetDrift (flowKernel ε r) (logZJet ε g lam r) (T r)) l 100 281 :=
    Control.drift (N := 100) (u := 1) (p := 280) (M := 385) hψ hW (fun m hm => (hc (m + 1) (by omega) (by omega)).1.mono (by norm_num) le_rfl) (by norm_num) (by norm_num) hQ hl
  have h3 := (hc l hl (by omega)).2.mono (N' := 100) (p' := 281) (by norm_num) (by norm_num)
  obtain ⟨c₀, hc₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_lossFactor ha0 hϰ hab)
  exact (((h1.smul (c := fun _ => 1 / 2) (c₀ := 1 / 2) fun r _ => by norm_num).add h2).add h3).smul hc₀

include ha in
theorem lossSolution_deriv {r : ℝ} (hr : r ∈ Set.Ioo a b) {l : ℕ} (hl : 1 ≤ l) {h : Field} (hh : IsSource h) {q : Fin l → Field} (hq : ∀ i, (q i).support.Finite) :
    HasDerivAt (fun r => lossFactor ϰ r b * T r l h q) (r⁻¹ * lossRhs ε g lam b ϰ T S r l h q) r := by
  have ha0 := one_pos.trans_le ha
  have hϰ : ContinuousOn ϰ (Set.Icc a b) := H.continuous_loss.mono fun r hr => lossSolution_mem hb hr
  have hr0 : r ≠ 0 := (ha0.trans hr.1).ne'
  refine ((hasDerivAt_lossFactor ha0 hϰ hr).mul (H.equation l hl h hh q hq r hr.1 (lossSolution_mem hb (Set.Ioo_subset_Icc_self hr)).2)).congr_deriv ?_
  rw [lossRhs]
  field_simp
  ring

end Solution

end Phi44Eps.Proofs.Transfer
