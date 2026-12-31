module

public import Phi44.Statements.S8b.Shooting
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Proofs.S8b.Fixed.FlowCoordinates
import Phi44.Proofs.S8b.Fixed.Comparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Locating the comparison masses in a common shooting window, as at
paper line 2430. -/

open Filter Set
open scoped Topology ContDiff

namespace Phi44.Proofs.Fixed

variable {b Q M : ℕ} [NeZero b] [NeZero Q]

omit [NeZero b] in
public theorem sched_le {θ : ℝ} (s : Stop b θ M) {m : ℕ} (hm : m ≤ s.n) : s.sched m ≤ θ := by
  have hb : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b from by have := s.three_le_b; omega)
  have he : 2 * ((m : ℤ) - s.n) ≤ 0 := by omega
  unfold Stop.sched
  exact (mul_le_of_le_one_right s.θ'_pos.le (zpow_le_one_of_nonpos₀ hb he)).trans s.upper

public theorem wall_at_earlier_level {θ g nθ Cbar K' l : ℝ} {n i : ℕ} (hi : i ≤ n)
    (h : IsStopMass b Q M θ g n nθ Cbar K' l) :
    l ∈ WallSet b Q M θ g n nθ i 0 Cbar K' i := by
  refine ⟨h.1.1, ?_⟩
  intro m hm
  obtain ⟨ν, r, gm, hc, hlo, hhi⟩ := h.1.2 m (hm.trans hi)
  exact ⟨ν, r, gm, hc, by simpa only [zero_mul, neg_zero] using hlo, hhi⟩

/-- All masses in a shooting wall set lie in the initial mass range,
once the band radius is sufficiently small. -/
public theorem wall_mass_range {θ g Cbar K' l : ℝ} (s : Stop b θ M) {i : ℕ}
    (hθ : θ ≤ 1 / 2) (hg : Cbar * g ≤ 1 / 4)
    (h : l ∈ WallSet b Q M θ g s.n s.θ' i 0 Cbar K' i) :
    l ∈ Ioo (-1 : ℝ) 1 := by
  have ht := s.sched_pos 0
  have htu := (sched_le s (Nat.zero_le _)).trans hθ
  have hden : 0 < 1 - s.sched 0 / 64 := by linarith only [htu]
  have hlow : 0 ≤ bandCentre (s.sched 0) := div_nonneg ht.le hden.le
  have hupp : bandCentre (s.sched 0) ≤ 2 / 3 :=
    (div_le_iff₀ hden).2 (by linarith only [htu])
  have hb := abs_le.mp (h.1.trans hg)
  rw [← s.sched_eq] at hb
  exact ⟨by linarith only [hb.1, hlow], by linarith only [hb.2, hupp]⟩

omit [NeZero b] in
/-- Pointwise readout of the equality of two local fitted families. -/
public theorem flowCoords_point_eq {i : ℕ} {l : ℝ} {ν r gm ν' r' gm' : ℕ → ℝ → ℝ}
    (h : (fun u => (ν i u, r i u, gm i u)) =ᶠ[𝓝 l] (fun u => (ν' i u, r' i u, gm' i u))) :
    ν i l = ν' i l ∧ gm i l = gm' i l ∧
      zCoord b i (ν i) (r i) l = zCoord b i (ν' i) (r' i) l := by
  have he := fixed_flow_distance_eq_zero (b := b) h
  have h₁ := abs_nonneg (ν i l - ν' i l)
  have h₂ := abs_nonneg (gm i l - gm' i l)
  have h₃ := abs_nonneg (zCoord b i (ν i) (r i) l - zCoord b i (ν' i) (r' i) l)
  refine ⟨sub_eq_zero.mp (abs_eq_zero.mp ?_), sub_eq_zero.mp (abs_eq_zero.mp ?_),
    sub_eq_zero.mp (abs_eq_zero.mp ?_)⟩ <;> linarith only [he, h₁, h₂, h₃]

/-- At a tuned mass the earlier shooting window has the half-wall
margin from e.margin. -/
public theorem margin_from_tuning {C K' g : ℝ} {i : ℕ} {r gm : ℝ}
    (hC : 0 < C) (hK : 2 * C ^ 3 ≤ K')
    (hgm : 0 ≤ gm) (hgm' : gm ≤ C / (g⁻¹ + i)) (hr : |r| ≤ C * gm ^ 2) :
    |r| ≤ K' * couplingScale g i ^ 2 / 2 := by
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hgm hgm' 2) hC.le
  have h2 := mul_le_mul_of_nonneg_right hK (sq_nonneg (couplingScale g i))
  refine hr.trans (h1.trans ?_)
  rw [div_eq_mul_inv]
  change _ ≤ K' * (g⁻¹ + (i : ℝ))⁻¹ ^ 2 / 2
  simp only [couplingScale] at h2
  nlinarith only [h2]

/-- The window forces a strict interior stiffness. -/
public theorem window_stiffness_interior {v : ℝ} (hv : |v - 1| ≤ 1 / 4) :
    v ∈ Ioo (1 / 2 : ℝ) 2 := by
  obtain ⟨hl, hh⟩ := abs_le.mp hv
  exact ⟨by linarith only [hl], by linarith only [hh]⟩

end Phi44.Proofs.Fixed
