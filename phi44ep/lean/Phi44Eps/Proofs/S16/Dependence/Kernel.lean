module

public import Phi44Eps.Statements.S16.Dependence
import Phi44Eps.Proofs.S16.Dependence.Compare
import Phi44Eps.Proofs.S16.Dependence.Static
import Phi44Eps.Proofs.S16.Dependence.Weights
import Phi44Eps.Proofs.S16.Laws.Covariance
import Phi44Eps.Proofs.S16.MobilityBounds.Setting
import Phi44Eps.Proofs.S16.Response.Signs

/-!
# Lemma 16.12, the bound of the kernel and its dependence on the observation

Paper `paper/phi44eps.tex`, e.obs.gammabound and e.obs.cont, lines 6661–6664, proof lines 6676–6693. The target is `responseDependenceKernel`. The difference of the kernels at `(x,z)` is at most
`C ρ^{α-3} e_ρ(x-z)^{-1/3} Θ_x^{1/3}` and at most `C ρ^{α-3} e_ρ(x-z)`; the geometric mean leaves the summable weight `e_ρ(x-z)^{1/12}`.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

namespace Dependence

variable {M : ObsModel}

/-- `0 ≤ Γ̃_κ^{ρ,h}(x,y) ≤ C ρ^{α-3} e_ρ(x-y)` (e.obs.gammabound). -/
private theorem smoothResponse_mem (hM : M.IsAdmissible) {c₁ C Rmax : ℝ} (hS : StaticBounds c₁ C M Rmax) {ρ : ℝ} (hρ : 4 * M.s₀ ≤ ρ) (hR : ρ ≤ Rmax) {κ : ℝ} (hκ : 0 < κ) (h : M.Fld)
    (x y : TorusSite M.N) : M.smoothResponse ρ h κ x y ∈ Set.Icc 0 (C * ρ ^ (M.α - 3) * decayWeight c₁ ρ (x - y)) := by
  have h0 := hM.s₀_pos
  have hρ0 : 0 < ρ := by linarith
  have hb : M.IsBase (.ofReal ρ) h := ⟨⟨ENNReal.ofReal_pos.2 hρ0, fun h => absurd h ENNReal.ofReal_ne_top⟩, (ENNReal.ofReal_lt_ofReal_iff hρ0).2 (by linarith)⟩
  have hK := smooth_nonneg M ρ
  have h1 := (obsOrderSigns M hM _ h ⟨hb, ENNReal.ofReal_le_ofReal hρ⟩ κ hκ).2
  have h2 (z w : TorusSite M.N) : M.responseMat (.ofReal ρ) h κ z w ≤ M.xi (.ofReal ρ) z w := (h1 z w).2.trans ((obsCovariance M hM _ h hb).2 z w).2.2
  refine ⟨?_, le_trans ?_ ((hS ρ hρ hR).1 x y)⟩
  · exact Finset.sum_nonneg fun z _ => mul_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg (hK x w) (h1 w z).1) (hK z y)
  · exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h2 w z) (hK x w)) (hK z y)

/-- `e_ρ(x-y) Θ_y ≤ Θ_x` (line 6693). -/
private theorem obsDist_shift {c₁ ρ : ℝ} (hc : 0 ≤ c₁) (hρ : 0 ≤ ρ) (x y : TorusSite M.N) (h h' : M.Fld) : decayWeight c₁ ρ (x - y) * M.obsDist c₁ ρ y h h' ≤ M.obsDist c₁ ρ x h h' := by
  rw [ObsModel.obsDist, ObsModel.obsDist, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hρ _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (decayWeight_mul_le hc hρ x y z) (abs_nonneg _)

/-- One term of the sum (lines 6691–6693). -/
private theorem term_le (hM : M.IsAdmissible) {c₁ C Rmax : ℝ} (hc : 0 < c₁) (hC : 0 < C) (hS : StaticBounds c₁ C M Rmax) {ρ : ℝ} (hρ : 4 * M.s₀ ≤ ρ) (hR : ρ ≤ Rmax) {κ : ℝ} (hκ : 0 < κ)
    (h h' : M.Fld) (x z : TorusSite M.N) :
    |M.smoothResponse ρ h κ x z - M.smoothResponse ρ h' κ x z| * decayWeight c₁ ρ (x - z) ^ (-(1 / 4) : ℝ) ≤
      (C + 8 * C ^ 2) * ρ ^ (M.α - 3) * M.obsDist c₁ ρ x h h' ^ (1 / 6 : ℝ) * decayWeight (c₁ * (1 / 12)) ρ (x - z) := by
  have hρ0 : 0 < ρ := by linarith [hM.s₀_pos]
  have hq : 0 < ρ ^ (M.α - 3) := Real.rpow_pos_of_pos hρ0 _
  set e := decayWeight c₁ ρ (x - z) with he
  have he0 : 0 < e := decayWeight_pos _ _ _
  have he1 : e ≤ 1 := decayWeight_le_one hc.le hρ0.le _
  have hT := obsDist_nonneg (c₁ := c₁) hρ0.le x h h'
  have hT' := obsDist_nonneg (c₁ := c₁) hρ0.le z h h'
  rw [← decayWeight_rpow]
  refine geometric_mean (abs_nonneg _) (by positivity) he0 hT ?_ ?_
  · have a1 := smoothResponse_mem hM hS hρ hR hκ h x z
    have a2 := smoothResponse_mem hM hS hρ hR hκ h' x z
    have a3 : C * ρ ^ (M.α - 3) * e ≤ (C + 8 * C ^ 2) * ρ ^ (M.α - 3) * e :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hq.le) he0.le
    refine le_trans (abs_le.2 ⟨?_, ?_⟩) a3
    · linarith [a1.1, a2.2]
    · linarith [a1.2, a2.1]
  · refine (abs_smoothResponse_sub_le hM hC hS hρ hR hκ h h' x z).trans ?_
    set T := M.obsDist c₁ ρ x h h'
    set T' := M.obsDist c₁ ρ z h h'
    have b0 : 0 ≤ T ^ (1 / 3 : ℝ) := Real.rpow_nonneg hT _
    have b1 : 1 ≤ e ^ (-(1 / 3) : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos he0 he1 (by norm_num)
    have b2 : T' ^ (1 / 3 : ℝ) ≤ e ^ (-(1 / 3) : ℝ) * T ^ (1 / 3 : ℝ) := by
      rw [Real.rpow_neg he0.le, ← Real.inv_rpow he0.le, ← Real.mul_rpow (inv_nonneg.2 he0.le) hT]
      refine Real.rpow_le_rpow hT' ?_ (by norm_num)
      rw [le_inv_mul_iff₀ he0]
      exact obsDist_shift hc.le hρ0.le x z h h'
    have b3 : T ^ (1 / 3 : ℝ) ≤ e ^ (-(1 / 3) : ℝ) * T ^ (1 / 3 : ℝ) := le_mul_of_one_le_left b0 b1
    calc _ ≤ 4 * C ^ 2 * ρ ^ (M.α - 3) * (2 * (e ^ (-(1 / 3) : ℝ) * T ^ (1 / 3 : ℝ))) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 8 * C ^ 2 * ρ ^ (M.α - 3) * (e ^ (-(1 / 3) : ℝ) * T ^ (1 / 3 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) hq.le) (by positivity)

end Dependence

open Dependence in
/-- **Lemma 16.12, the kernel** (`Phi44Eps.ResponseDependence.partKernel.Stmt`, line 6663). -/
theorem responseDependenceKernel : Phi44Eps.ResponseDependence.partKernel.Stmt := by
  refine MobilityBounds.forObsSettings_of staticBounds staticBounds fun c₁ C _ hc hc1 hC _ => ?_
  set A : ℝ := 512 * (6 / (c₁ * (1 / 12))) ^ 3 with hA
  have hA0 : 0 < A := by positivity
  refine ⟨C + (C + 8 * C ^ 2) * A, by positivity, fun M _ Rmax hM hs2 _ hS _ ρ hρ hR κ hκ h h' => ⟨fun x y => ?_, fun x => ?_⟩⟩
  · have hρ0 : 0 < ρ := by linarith
    have h1 := smoothResponse_mem hM hS hρ hR hκ h x y
    refine ⟨h1.1, h1.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.rpow_nonneg hρ0.le _)) (decayWeight_pos _ _ _).le
  · have hρ0 : 0 < ρ := by linarith
    have hT := obsDist_nonneg (c₁ := c₁) hρ0.le x h h'
    have e : ρ ^ (M.α - 3) * ρ ^ 3 = ρ ^ M.α := by
      rw [← Real.rpow_natCast ρ 3, ← Real.rpow_add hρ0]
      norm_num
    calc _ ≤ ∑ z, (C + 8 * C ^ 2) * ρ ^ (M.α - 3) * M.obsDist c₁ ρ x h h' ^ (1 / 6 : ℝ) * decayWeight (c₁ * (1 / 12)) ρ (x - z) :=
          Finset.sum_le_sum fun z _ => term_le hM hc hC hS hρ hR hκ h h' x z
      _ ≤ (C + 8 * C ^ 2) * ρ ^ (M.α - 3) * M.obsDist c₁ ρ x h h' ^ (1 / 6 : ℝ) * (A * ρ ^ 3) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_decayWeight_le (by positivity) (by linarith) (by linarith) x) (by positivity)
      _ = (C + 8 * C ^ 2) * A * ρ ^ M.α * M.obsDist c₁ ρ x h h' ^ (1 / 6 : ℝ) := by rw [← e]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (Real.rpow_nonneg hρ0.le _)) (Real.rpow_nonneg hT _)

end Phi44Eps.Proofs
