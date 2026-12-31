module

public import SigmaModel.Proofs.Stiff.MatchedChangeGrid.Coordinates
public import SigmaModel.Proofs.Stiff.MatchedChangeGrid.SecondDifference
public import SigmaModel.Proofs.Stiff.DiskExtension.Main

/-!
# Derivative from oscillation inside a disk (P2:L2851–2855)
Both segments stay in the open disk, even when the starting point is near its edge.
-/

public section

namespace SigmaModel.MatchedChangeGrid

open Stiff GluedCovariance CentreDiskExtension

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

private theorem lower_radius {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1/2) :
    σ ≤ diskRadius σ := by
  unfold diskRadius
  have hq : σ ^ 2 ≤ 1/4 := by nlinarith
  have hk := mul_le_mul_of_nonneg_right hq (sq_nonneg σ)
  exact Real.le_sqrt_of_sq_le (by nlinarith only [hk, sq_nonneg σ])

/-- A small site oscillation and a bounded site Hessian give a small site gradient. -/
theorem disk_gradient_of_oscillation {σ t K : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1/8)
    (ht : 0 < t) (ht' : t ≤ 1) (hK : 0 ≤ K)
    {f : EuclidCoords ι d → ℝ} (x : ι) {z : EuclidCoords ι d} (hz : z ∈ diskDomain σ)
    (hsmooth : ∀ z ∈ diskDomain σ, ContDiffAt ℝ 2 f z)
    (hhess : ∀ z ∈ diskDomain σ, ∀ v : Amb d, ‖v‖ ≤ 1 →
      |hess f z (siteIns x v) (siteIns x v)| ≤ K)
    (hsmall : ∀ z' ∈ diskDomain σ,
      (∀ y ≠ x, euclidSite z y = euclidSite z' y) → |f z' - f z| ≤ 2*t^2) :
    ‖euclidSite (euclidGrad f z) x‖ ≤ (4+2*K)*(1+σ⁻¹)*t := by
  let r := diskRadius σ
  have hσr : σ ≤ r := lower_radius hσ (by linarith)
  have hr : 0 < r := hσ.trans_le hσr
  have hr' : r ≤ 1/4 := (diskRadius_le_two_mul hσ.le).trans (by linarith)
  apply norm_siteGrad_le
  intro e he
  let a := euclidSite z x
  let p := (r/2) • e
  let vp := p - a
  let vm := -p - a
  let wp := siteIns x vp
  let wm := siteIns x vm
  have hp : ‖p‖ ≤ r/2 := by
    rw [show p = (r/2) • e from rfl, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) he
  have ha : ‖a‖ < r := hz x
  have hdir : wp - wm = r • siteIns x e := by
    have hpa : vp - vm = r • e := by
      dsimp [vp, vm, p]
      module
    rw [show wp - wm = siteIns x (vp-vm) by rw [map_sub], hpa, map_smul]
  have hline (v : Amb d) (hv : ‖v+a‖ < r) (q : ℝ) (hq : q ∈ Set.Icc 0 t) :
      q • siteIns x v + z ∈ diskDomain σ := by
    intro y
    rw [← map_smul, site_add_siteIns]
    by_cases hy : y = x
    · subst y
      rw [ite_eq_left rfl]
      have h₁ : a ∈ Metric.ball 0 r := by simpa using ha
      have h₂ : v + a ∈ Metric.ball 0 r := by simpa using hv
      have h := (convex_ball (0 : Amb d) r).add_smul_sub_mem h₁ h₂
        (show q ∈ Set.Icc 0 1 from ⟨hq.1, hq.2.trans ht'⟩)
      have hEq : a + q • (v+a-a) = q • v + a := by rw [add_sub_cancel_right, add_comm]
      rwa [hEq, Metric.mem_ball, dist_zero_right] at h
    · rw [ite_eq_right hy, zero_add]
      exact hz y
  have hUnits (v : Amb d) (hv : v ∈ ({vp, vm} : Set (Amb d))) : ‖v‖ ≤ 1 := by
    rcases Set.mem_insert_iff.mp hv with h | h
    · subst v
      exact (norm_sub_le _ _).trans (by linarith only [hp, ha, hr'])
    · rw [Set.mem_singleton_iff] at h
      subst v
      exact (norm_sub_le _ _).trans (by rw [norm_neg]; linarith only [hp, ha, hr'])
  have hEnds (v : Amb d) (hv : v ∈ ({vp, vm} : Set (Amb d))) : ‖v+a‖ < r := by
    rcases Set.mem_insert_iff.mp hv with h | h
    · rw [h, show vp + a = p by exact sub_add_cancel _ _]
      linarith
    · rw [Set.mem_singleton_iff] at h
      rw [h, show vm + a = -p by exact sub_add_cancel _ _, norm_neg]
      linarith
  have hend (w : EuclidCoords ι d) (hw : w ∈ ({wp, wm} : Set (EuclidCoords ι d))) :
      ∃ v ∈ ({vp, vm} : Set (Amb d)), w = siteIns x v := by
    rcases Set.mem_insert_iff.mp hw with h | h
    · exact ⟨vp, by simp, h⟩
    · exact ⟨vm, by simp, Set.mem_singleton_iff.mp h⟩
  have hD := abs_fderiv_le_of_two_segments (f := f) (z := z) ht hr hdir
    (fun w hw q hq => by
      obtain ⟨v, hv, rfl⟩ := hend w hw
      exact hsmooth _ (hline v (hEnds v hv) q hq))
    (fun w hw q hq => by
      obtain ⟨v, hv, rfl⟩ := hend w hw
      exact hhess _ (hline v (hEnds v hv) q hq) v (hUnits v hv))
    (fun w hw => by
      obtain ⟨v, hv, rfl⟩ := hend w hw
      refine hsmall _ (hline v (hEnds v hv) t ⟨ht.le, le_rfl⟩) (fun y hy => ?_)
      rw [← map_smul, site_add_siteIns, ite_eq_right hy, zero_add])
  refine hD.trans ?_
  have hm : 0 ≤ (4+2*K)*t := by positivity
  calc
    _ = ((4+2*K)*t) * r⁻¹ := by field_simp; ring
    _ ≤ ((4+2*K)*t) * (1+σ⁻¹) := by
      have h := inv_anti₀ hσ hσr
      exact mul_le_mul_of_nonneg_left (h.trans (by linarith)) hm
    _ = (4+2*K)*(1+σ⁻¹)*t := by ring

end SigmaModel.MatchedChangeGrid

