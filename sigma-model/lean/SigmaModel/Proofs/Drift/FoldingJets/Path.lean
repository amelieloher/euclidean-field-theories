module

public import SigmaModel.Proofs.Drift.FoldingJets.PlaneJets
public import SigmaModel.Proofs.Drift.MapFolding.TensorFoldEstimate
import SigmaModel.Proofs.Drift.MapRegularity.TensorLineInputs
import SigmaModel.Proofs.Obs.TorusStep.SiteDist

/-!
# Time jets of the plane limits

Paper L2238–L2241 and L2430–L2439. Uniform square time derivatives
transfer to the plane. The value folding estimate gives the time jet
defects after a loss of exponential rate.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace SigmaModel.DriftFoldingJets

open DriftMapFold DriftMapRegularity

theorem path_plane_bounds {d n : ℕ} {r a J : ℝ} (ha : 0 < a) (hJ : 0 ≤ J)
    (V : ∀ s : ℕ, [NeZero s] → ℝ → DriftTensor d (Site s s) (n+1))
    (U : ℝ → DriftTensor d Lattice (n+1))
    (hlim : ∀ u ∈ Ioo (-r) r, ∀ I w, Tendsto (fun s : ℕ => V (s+3) u
      (fun i => (Periods.square (s+3) (s+3)).proj (I i)) w) atTop (𝓝 (U u I w)))
    (hfinite : ∀ (s : ℕ) [NeZero s] I w u, u ∈ Ioo (-r) r →
      ContDiffAt ℝ 4 (fun t => V s t I w) u ∧
      (∀ j ≤ 4, (∀ i, ‖w i‖ ≤ 1) →
        Real.exp (a * ⨆ i, ⨆ l, (Periods.square s s).dist (I i) (I l)) *
          |iteratedDeriv j (fun t => V s t I w) u| ≤ J) ∧
      ∀ j ≤ 4, Real.exp (a * ⨆ i, ⨆ l, (Periods.square s s).dist (I i) (I l)) *
        |iteratedDeriv j (fun t => V s t I w) u| ≤ directionFactor w * J) :
    (∀ I w u, u ∈ Ioo (-r) r → ContDiffAt ℝ 3 (fun t => U t I w) u) ∧
    ∀ j ≤ 3, ∀ u ∈ Ioo (-r) r,
      driftTensorNorm (fun x y => euclNorm (y-x)) a
        (fun I w => iteratedDeriv j (fun t => U t I w) u) ≤ ENNReal.ofReal J := by
  let _ : NeZero (n+1) := ⟨by omega⟩
  constructor
  · intro I w u hu
    let F (s : ℕ) (t : ℝ) := V (s+3) t
      (fun i => (Periods.square (s+3) (s+3)).proj (I i)) w
    have h := plane_time_entry I ha.le (mul_nonneg (directionFactor_pos w).le hJ)
      F (fun t => U t I w)
      (fun s u hu => (hfinite (s+3) _ w u hu).1)
      (fun s j hj u hu => (hfinite (s+3) _ w u hu).2.2 j hj)
      (fun u hu => hlim u hu I w)
    exact h.1.contDiffAt (isOpen_Ioo.mem_nhds hu)
  · intro j hj u hu
    refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ENNReal.ofReal_le_ofReal ?_
    let F (s : ℕ) (t : ℝ) := V (s+3) t
      (fun i => (Periods.square (s+3) (s+3)).proj (I i)) w
    have h := plane_time_entry I ha.le hJ F (fun t => U t I w)
      (fun s u hu => (hfinite (s+3) _ w u hu).1)
      (fun s j hj u hu => (hfinite (s+3) _ w u hu).2.1 j hj hw)
      (fun u hu => hlim u hu I w)
    exact (h.2 j hj u hu).2

theorem path_fold_bound {d n : ℕ} {r a b J A : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (ha : 0 < a) (hb : 0 < b) (hJ : 0 ≤ J) (hA : 0 ≤ A)
    (V : ∀ s : ℕ, [NeZero s] → ℝ → DriftTensor d (Site s s) (n+1))
    (U : ℝ → DriftTensor d Lattice (n+1))
    (hU : ∀ u ∈ Ioo (-r) r,
      TensorFoldEstimate b (A * |u|) (fun s _ => V s u) (U u))
    (hUs : ∀ I w u, u ∈ Ioo (-r) r → ContDiffAt ℝ 3 (fun t => U t I w) u)
    (hUb : ∀ j ≤ 3, ∀ u ∈ Ioo (-r) r,
      driftTensorNorm (fun x y => euclNorm (y-x)) a
        (fun I w => iteratedDeriv j (fun t => U t I w) u) ≤ ENNReal.ofReal J)
    (hfinite : ∀ (s : ℕ) [NeZero s] I w u, u ∈ Ioo (-r) r →
      ContDiffAt ℝ 4 (fun t => V s t I w) u ∧
      ∀ j ≤ 4, (∀ i, ‖w i‖ ≤ 1) →
        Real.exp (a * ⨆ i, ⨆ l, (Periods.square s s).dist (I i) (I l)) *
          |iteratedDeriv j (fun t => V s t I w) u| ≤ J) :
    let R := (∑' z : Lattice, Real.exp (-(a / (2 * (n+1))) * euclNorm z)) ^ n
    ∀ (s : ℕ) [NeZero s] j, j ≤ 2 →
      let P := Periods.square s s
      driftTensorNorm P.dist 0
        (fun I w => iteratedDeriv j (fun t => V s t I w) 0 -
          driftFoldTensor P (fun K v => iteratedDeriv j (fun t => U t K v) 0) I w) ≤
        ENNReal.ofReal ((8*A/(r/3)^2 + 20*(J+J*R)*(r/3)) * Real.exp (-(b/3)*s)) := by
  intro R s _ j hj P
  let _ : NeZero (n+1) := ⟨by omega⟩
  obtain ⟨_,_,hm⟩ := TorusSiteDist.proof
  refine finite_fold_jet_error U (V s) hr hr₁ ha hb hJ hA hUs hUb
    (fun I w u hu => (hfinite s I w u hu).1.of_le (by norm_num)) ?_ ?_ j hj
  · intro k hk u hu
    refine (tensor_norm_rate_mono P.dist (hm _ P).nonneg ha.le _).trans ?_
    exact iSup_le fun I => iSup_le fun w => iSup_le fun hw =>
      ENNReal.ofReal_le_ofReal ((hfinite s I w u hu).2 k (by omega) hw)
  · intro u hu
    refine (tensor_norm_rate_mono P.dist (hm _ P).nonneg hb.le _).trans ?_
    refine ((hU u hu).bound s).trans (ENNReal.ofReal_le_ofReal ?_)
    have hu₁ : |u| ≤ 1 := (abs_lt.mpr hu).le.trans hr₁
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hA hu₁) (Real.exp_nonneg _)

end SigmaModel.DriftFoldingJets
