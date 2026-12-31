module

public import SigmaModel.Proofs.Drift.MapMatching.FormalTrajectory
public import SigmaModel.Proofs.Drift.MapMatching.RawSeries
import all SigmaModel.Proofs.Drift.MapMatching.RawLeading
import all SigmaModel.Proofs.Drift.FiniteSide.Moment
import SigmaModel.Proofs.Drift.MapMatching.RawSquare
import SigmaModel.Proofs.Drift.MapMatching.RawAffine
import SigmaModel.Proofs.Drift.MapMatching.RawJet

/-!
# Local scalar and tensor data of each formal energy, L2181–L2192, L2304–L2308
-/

public section

namespace SigmaModel.DriftMapMatching

private theorem rawSeries_correction {d : ℕ} (hd : 0 < d)
    (κ : Lattice → ℝ) (a : PolyCoef) (k : Fin 2) (x : Lattice) :
    (rawSeries d hd κ a).K k.succ 0 x =
      rawPolynomialFamily (m := 1) a (k.val+1,1) ![0,x]
        (fun _ => EuclideanSpace.single ⟨0,hd⟩ 1) := by
  fin_cases k
  · norm_num [rawSeries,rawEnergyTensor,polyOrders,Finset.filter_insert,
      Finset.filter_singleton, rawPolynomialFamily_hessian_zero]
  · norm_num [rawSeries,rawEnergyTensor,polyOrders,Finset.filter_insert,
      Finset.filter_singleton]

private theorem rawSeries_square {d : ℕ} (hd : 0 < d) {κ : Lattice → ℝ}
    (hturn : ∀ x, κ (quarterTurn x) = κ x) (hswap : ∀ x, κ (swapAxes x) = κ x)
    (a : PolyCoef) (j : Fin 3) (x : Lattice) :
    (rawSeries d hd κ a).K j 0 (quarterTurn x) = (rawSeries d hd κ a).K j 0 x ∧
      (rawSeries d hd κ a).K j 0 (swapAxes x) = (rawSeries d hd κ a).K j 0 x := by
  have he : (fun i : Fin 2 => quarterTurn ((![0,x] : Fin 2 → Lattice) i)) =
      ![0,quarterTurn x] := by
    funext i
    fin_cases i <;> simp [quarterTurn]
  have hf : (fun i : Fin 2 => swapAxes ((![0,x] : Fin 2 → Lattice) i)) =
      ![0,swapAxes x] := by
    funext i
    fin_cases i <;> simp [swapAxes]
  have H := rawEnergyTensor_square κ a j.val hturn hswap ![0,x]
    (fun _ => (EuclideanSpace.single ⟨0,hd⟩ 1 : Amb d))
  rw [he,hf] at H
  exact H

theorem rawEnergy_data {d : ℕ} (hd : 0 < d) {F : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm F κ) (hswap : ∀ x, κ (swapAxes x) = κ x)
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {K : ℝ}
    (ha : CoefBound a σ K) {h : ℝ} (hh : 0 < h) (hr : 3*h ≤ F.rate)
    (hσ : ∀ p ∈ polyOrders, 6*h ≤ σ p.1 p.2) :
    IsDriftJetLocal h (rawSeries d hd κ a) ∧ EnergyData κ a (rawSeries d hd κ a) := by
  have hr' : h ≤ F.rate := by linarith
  have hσ' (p : ℕ × ℕ) (hp : p ∈ polyOrders) : 2*h ≤ σ p.1 p.2 :=
    (by linarith : 2*h ≤ 6*h).trans (hσ p hp)
  have hlead := rawSeries_leading hd hκ ha hh.le hr' hσ'
  have h0 : (rawSeries d hd κ a).K 0 0 = κ := by
    rw [hlead]
    funext x
    simp [convKer]
  have hm (k : Fin 2) :
      (∑' x, (rawSeries d hd κ a).K k.succ 0 x) = 0 ∧
        driftAffine ((rawSeries d hd κ a).K k.succ 0) = 0 := by
    have hp : (k.val+1,1) ∈ polyOrders := by fin_cases k <;> decide
    have he := funext (rawSeries_correction hd κ a k)
    rw [he]
    exact rawPolynomialFamily_one_moments (EuclideanSpace.single ⟨0,hd⟩ 1 : Amb d)
      (by simp) ha (k.val+1) hp hh (hσ' _ hp)
  have hsum (j : Fin 3) : (∑' x, (rawSeries d hd κ a).K j 0 x) = 0 := by
    fin_cases j
    · change (∑' x, (rawSeries d hd κ a).K 0 0 x) = 0
      rw [h0]
      exact DriftFiniteSide.form_sum_zero hκ
    · exact (hm 0).1
    · exact (hm 1).1
  refine ⟨⟨?_,?_,?_⟩,⟨?_,hlead,?_,(hm 0).2,(hm 1).2,?_,?_⟩⟩
  · intro j
    refine ⟨(rawSeries d hd κ a).K j 0, rawSeries_conv hd hκ ha hh.le hr' hσ' j,
      rawSeries_weighted hd hκ ha hh.le (show 2*h < 3*h by linarith) hr
        (fun p hp => by linarith [hσ p hp]) j, hsum j, ?_⟩
    exact rawSeries_square hd hκ.turn hswap a j
  · intro j
    exact rawEnergyTensor_local hκ ha hh.le hr' hσ' j.val
  · exact rawEnergyTensor_local hκ ha hh.le hr' hσ' 0
  · exact rawSeries_jet hd hκ ha hh hr' hσ'
  · rw [h0]
    exact DriftFiniteSide.form_affine_one hκ
  · intro j
    exact rawEnergyTensor_iso κ a j.val
  · exact rawEnergyTensor_iso κ a 0

end SigmaModel.DriftMapMatching
