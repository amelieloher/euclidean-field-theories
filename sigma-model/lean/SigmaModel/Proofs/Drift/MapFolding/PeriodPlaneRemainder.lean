module

public import SigmaModel.Proofs.Drift.MapFolding.TimePlaneTransfer
public import SigmaModel.Proofs.Drift.MapFolding.PeriodTaylor
public import SigmaModel.Proofs.Drift.MapFolding.TensorFoldEstimate

/-!
# Plane Taylor remainder for a matched trajectory

L2424–L2433. Construct the plane entry by the uniform diagram limits
on an open time interval. The matching hypothesis identifies its jets
with those of the comparison path at zero.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace SigmaModel.DriftMapFold

theorem plane_matched_remainder {d L q : ℕ} [NeZero L]
    {φ : ℝ → ℝ} (hq : q = 1 ∨ q = 3 ∨ q = 5)
    {a b J H B δ t α ζ : ℝ} (ha : 0 ≤ a) (hJ : 0 ≤ J)
    (hB : 0 ≤ B) (hαζ : |α| + |ζ| ≤ B) (hδ : 0 < δ)
    (ht : 0 < t) (htδ : t < δ) (ht₁ : t ≤ 1)
    (hr : 1/2 ≤ driftCoupling α ζ t)
    (T T' : DriftSeries d Lattice) (M : ℝ → DriftTensors d Lattice)
    (hmatch : DriftMapMatches M T' α ζ)
    (hM : ∀ᶠ u in 𝓝 (0 : ℝ), IsDriftPlaneMap φ L (T.eval u) u (M u))
    (U : ℝ → DriftTensor d Lattice (q+1))
    (hU : ∀ u ∈ Ioo (-δ) δ, TensorFoldEstimate b (H * |u|)
      (fun s _ => driftSquareMap φ L s (T.eval u) u (q+1)) (U u))
    (hfinite : ∀ (s : ℕ) [NeZero s] (I : Fin (q+1) → Site s s) (w : Fin (q+1) → Amb d),
      (∀ i, ‖w i‖ ≤ 1) → ∀ u ∈ Ioo (-δ) δ,
      ContDiffAt ℝ 4 (fun v => driftSquareMap φ L s (T.eval v) v (q+1) I w) u ∧
      ∀ j ≤ 4, Real.exp (a * ⨆ i, ⨆ l, (Periods.square s s).dist (I i) (I l)) *
        |iteratedDeriv j (fun v => driftSquareMap φ L s (T.eval v) v (q+1) I w) u| ≤ J) :
    driftTensorNorm (fun x y => euclNorm (y-x)) a (fun I w =>
      let r := driftCoupling α ζ t
      U t I w - r * (T'.eval (t/r)).entry (q+1) I w) ≤
      ENNReal.ofReal ((1 + 2*B*(1+B) + B) * J * t ^ (4 - (q+1)/2)) := by
  classical
  refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ENNReal.ofReal_le_ofReal ?_
  let W := Real.exp (a * ⨆ i, ⨆ l, euclNorm (I l-I i))
  have hW : 0 < W := Real.exp_pos _
  let f (v : ℝ) := U v I w
  let F (s : ℕ) (v : ℝ) := driftSquareMap φ L (s+3) (T.eval v) v (q+1)
    (fun i => (Periods.square (s+3) (s+3)).proj (I i)) w
  have hfinite' (s : ℕ) (u : ℝ) (hu : u ∈ Ioo (-δ) δ) := hfinite (s+3)
    (fun i => (Periods.square (s+3) (s+3)).proj (I i)) w hw u hu
  obtain ⟨hf, hb⟩ := plane_time_entry_transfer (fun s => s+3) (tendsto_add_atTop_nat 3)
    I hδ ha hJ zero_le_one F f
    (fun s u hu => (hfinite' s u hu).1)
    (fun s j hj u hu => by simpa only [one_pow, mul_one] using (hfinite' s u hu).2 j hj)
    (fun u hu => (hU u hu).limit I w)
  have hmem (u : ℝ) (hu : u ∈ Icc 0 t) : u ∈ Ioo (-δ) δ := by
    exact ⟨by linarith [hu.1], hu.2.trans_lt htδ⟩
  have hdiff (u : ℝ) (hu : u ∈ Icc 0 t) : ContDiffAt ℝ 3 f u :=
    hf.contDiffAt (isOpen_Ioo.mem_nhds (hmem u hu))
  have hbd (u : ℝ) (hu : u ∈ Icc 0 t) (j : ℕ) (hj : j ≤ 3) :
      W * |iteratedDeriv j f u| ≤ J := by
    simpa only [one_pow, mul_one] using hb j hj u (hmem u hu)
  have he : f =ᶠ[𝓝 0] fun v => (M v).entry (q+1) I w := by
    filter_upwards [hM, isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-δ) δ from
      ⟨by linarith, hδ⟩)] with v hv hv'
    exact tendsto_nhds_unique ((hU v hv').limit I w) (hv (q+1) (by omega) I w)
  have hj (j : ℕ) (hj : j < 4 - (q+1)/2) :=
    (he.iteratedDeriv_eq j).trans (hmatch (q+1) (by omega) I w j hj)
  let r := driftCoupling α ζ t
  change W * |f t - r * (T'.eval (t/r)).entry (q+1) I w| ≤ _
  rcases hq with rfl | rfl | rfl
  · let k (j : Fin 3) := T'.K j (I 0) (I 1) * inner ℝ (w 0) (w 1)
    have hEval (x : ℝ) : (T'.eval x).entry 2 I w = k 0 + x*k 1 + x^2*k 2 := by
      simp only [DriftTensors.entry, DriftSeries.eval, Fin.sum_univ_three,
        Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, one_mul, pow_one, k]
      ring
    simp_rw [hEval] at hj
    rw [hEval]
    have h := weighted_quadratic_taylor ht ht₁ hW hJ hB hαζ hr hdiff hbd
      (fun j => hj j.val j.isLt)
    exact h.trans (by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) hJ) (pow_nonneg ht.le 3))
  · let k (j : Fin 2) := T'.F j I w
    have hEval (x : ℝ) : (T'.eval x).entry 4 I w = k 0 + x*k 1 := by
      simp [DriftTensors.entry, DriftSeries.eval, Fin.sum_univ_two, k]
    simp_rw [hEval] at hj
    rw [hEval]
    have h := weighted_quartic_taylor ht hW hJ hαζ hr
      (fun u hu => (hdiff u hu).of_le (by decide))
      (fun u hu j hj => hbd u hu j (by omega)) (fun j => hj j.val j.isLt)
    exact h.trans (by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by nlinarith) hJ) (pow_nonneg ht.le 2))
  · have heval (x : ℝ) : (T'.eval x).entry 6 I w = T'.G I w := rfl
    simp_rw [heval] at hj
    rw [heval]
    have hz : f 0 = T'.G I w := by simpa [iteratedDeriv_zero, driftCoupling] using hj 0 (by decide)
    have h := weighted_sextic_taylor ht ht₁ hW hJ hαζ
      (fun u hu => (hdiff u hu).of_le (by decide))
      (fun u hu j hj => hbd u hu j (by omega)) hz
    exact h.trans (by
      rw [show 4 - (5+1)/2 = 1 by decide, pow_one]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith) hJ) ht.le)

end SigmaModel.DriftMapFold
