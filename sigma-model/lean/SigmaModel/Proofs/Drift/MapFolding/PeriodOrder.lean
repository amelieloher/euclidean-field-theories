module

public import SigmaModel.Proofs.Drift.MapFolding.PeriodPlaneRemainder
public import SigmaModel.Proofs.Drift.MapFolding.PeriodFoldCombine

/-!
# Uniform period estimate in a fixed degree

L2430–L2438. Construct the plane path by absolutely convergent
lift sums and pass the time estimates to it before periodizing
the Taylor remainder.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace SigmaModel.DriftMapFold

theorem period_order_bound {d L q : ℕ} [NeZero L] {φ : ℝ → ℝ}
    (hq : q = 1 ∨ q = 3 ∨ q = 5)
    {a b c H J B δ : ℝ} (hc : 0 ≤ c) (hca : c < a) (hcb : c ≤ b)
    (hH : 0 < H) (hJ : 0 < J) (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T T' : DriftSeries d Lattice) (M : ℝ → DriftTensors d Lattice)
      (α ζ : ℝ), |α| + |ζ| ≤ B → DriftMapMatches M T' α ζ →
      (∀ᶠ u in 𝓝 (0 : ℝ), IsDriftPlaneMap φ L (T.eval u) u (M u)) →
      (∀ u ∈ Ioo (-δ) δ, ∃ U, TensorFoldEstimate b (H * |u|)
        (fun s _ => driftSquareMap φ L s (T.eval u) u (q+1)) U) →
      (∀ (s : ℕ) [NeZero s] (I : Fin (q+1) → Site s s) (w : Fin (q+1) → Amb d),
        (∀ i, ‖w i‖ ≤ 1) → ∀ u ∈ Ioo (-δ) δ,
        ContDiffAt ℝ 4 (fun v => driftSquareMap φ L s (T.eval v) v (q+1) I w) u ∧
        ∀ j ≤ 4, Real.exp (a * ⨆ i, ⨆ l, (Periods.square s s).dist (I i) (I l)) *
          |iteratedDeriv j (fun v => driftSquareMap φ L s (T.eval v) v (q+1) I w) u| ≤ J) →
      ∀ (t : ℝ), 0 < t → t < δ → t ≤ 1 → 1/2 ≤ driftCoupling α ζ t →
      ∀ (s : ℕ) [NeZero s], let P := Periods.square s s
        let r := driftCoupling α ζ t
        driftTensorNorm P.dist c (fun I w => driftSquareMap φ L s (T.eval t) t (q+1) I w -
          r * ((T'.eval (t/r)).fold P).entry (q+1) I w) ≤
          ENNReal.ofReal (C * (t ^ (4 - (q+1)/2) + t * Real.exp (-c*s))) := by
  classical
  obtain ⟨D, hD, hcombine⟩ := period_fold_combine (d := d) hq hc hca hcb
  let E := (1 + 2*B*(1+B) + B) * J
  have hE : 0 < E := by positivity
  refine ⟨D*E + H, by positivity, ?_⟩
  intro T T' M α ζ hαζ hmatch hM hlim hfinite t ht htδ ht₁ hr s _ P r
  let U (u : ℝ) : DriftTensor d Lattice (q+1) :=
    if hu : u ∈ Ioo (-δ) δ then (hlim u hu).choose else 0
  have hU (u : ℝ) (hu : u ∈ Ioo (-δ) δ) :
      TensorFoldEstimate b (H * |u|)
        (fun s _ => driftSquareMap φ L s (T.eval u) u (q+1)) (U u) := by
    simp only [U, dite_eq_left hu]
    exact (hlim u hu).choose_spec
  have hR := plane_matched_remainder hq (hc.trans hca.le) hJ.le hB hαζ hδ
    ht htδ ht₁ hr T T' M hmatch hM U hU hfinite
  have hd : (fun x y : Lattice => euclNorm (y-x)) = fun x y => euclNorm (x-y) := by
    funext x y
    rw [← ObsTorus.euclNorm_neg, neg_sub]
  rw [hd] at hR
  have h := hcombine (fun s _ => driftSquareMap φ L s (T.eval t) t (q+1))
    (U t) (T'.eval (t/r)) r (H * |t|) (E * t ^ (4 - (q+1)/2))
    (by positivity) (by positivity) (hU t ⟨by linarith, htδ⟩) hR s
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [abs_of_pos ht]
  dsimp only [E]
  nlinarith only [mul_nonneg hH.le (pow_nonneg ht.le (4 - (q+1)/2)),
    mul_nonneg (mul_nonneg hD.le hE.le) (mul_nonneg ht.le (Real.exp_pos (-c*s)).le)]

end SigmaModel.DriftMapFold
