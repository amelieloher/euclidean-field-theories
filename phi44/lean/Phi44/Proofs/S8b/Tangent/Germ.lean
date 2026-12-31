module

public import Phi44.Statements.S8b.TunedMass
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Linarith

/-! Identification of the tuned coordinates and their derivatives on
overlapping neighborhoods of the bare mass. -/

namespace Phi44.Proofs

open Filter Set
open scoped Topology

variable {b Q M n : ℕ} [NeZero b] [NeZero Q]

/-- Coordinate values and the derivative of their product depend only on
the local fitted family. -/
public theorem tangent_coordinate_germ {θ g l : ℝ} {t : ℕ → ℝ} {S S' : Set ℝ}
    (hS : S ∈ 𝓝 l) (hS' : S' ∈ 𝓝 l)
    (hu : UniqueFlowCoords b Q M θ g t n S)
    {ν r G ν' r' G' : ℕ → ℝ → ℝ}
    (hco : IsFlowCoords b Q M θ g t n S ν r G)
    (hco' : IsFlowCoords b Q M θ g t n S' ν' r' G')
    {m : ℕ} (hm : m ≤ n) :
    ν m =ᶠ[𝓝 l] ν' m ∧ r m =ᶠ[𝓝 l] r' m ∧ G m =ᶠ[𝓝 l] G' m ∧
      zCoord b m (ν m) (r m) l = zCoord b m (ν' m) (r' m) l := by
  have heq : ∀ᶠ u in 𝓝 l, (ν m u, r m u, G m u) = (ν' m u, r' m u, G' m u) := by
    filter_upwards [hS, hS'] with u hs hs'
    exact (hu m hm u hs).unique (hco m hm u hs) (hco' m hm u hs')
  have hv : ν m =ᶠ[𝓝 l] ν' m := heq.mono fun _ h => congrArg Prod.fst h
  have hr : r m =ᶠ[𝓝 l] r' m := heq.mono fun _ h => congrArg (fun x => x.2.1) h
  have hg : G m =ᶠ[𝓝 l] G' m := heq.mono fun _ h => congrArg (fun x => x.2.2) h
  refine ⟨hv, hr, hg, ?_⟩
  unfold zCoord
  change _ * deriv (ν m * r m) l = _ * deriv (ν' m * r' m) l
  rw [(hv.mul hr).deriv_eq]

/-- When both the desired band and a band of half its width admit unique
tuned masses, the tuned mass lies strictly inside the desired band. -/
public theorem tangent_band_margin {θ g t Cbar K' l : ℝ} (hg : 0 < g) (hC : 0 < Cbar)
    (hu : ∃! q, IsStopMass b Q M θ g n t Cbar K' q)
    (hv : ∃ q, IsStopMass b Q M θ g n t (Cbar / 2) K' q)
    (hl : IsStopMass b Q M θ g n t Cbar K' l) :
    |l - bandCentre (schedAt b n t 0)| < Cbar * g := by
  obtain ⟨l', hh⟩ := hv
  have hb : (Cbar / 2) * g < Cbar * g :=
    mul_lt_mul_of_pos_right (half_lt_self hC) hg
  have hl' : IsStopMass b Q M θ g n t Cbar K' l' :=
    ⟨⟨hh.1.1.trans hb.le, hh.1.2⟩, hh.2⟩
  rw [hu.unique hl hl']
  exact hh.1.1.trans_lt hb

/-- At the final level of a stop, uniqueness identifies the fitted mass
coordinate with zero. -/
public theorem tangent_stop_zero {θ g Cbar K' l : ℝ} (s : Stop b θ M)
    (hl : IsStopMass b Q M θ g s.n s.θ' Cbar K' l)
    {S : Set ℝ} (hS : l ∈ S)
    (hu : UniqueFlowCoords b Q M θ g s.sched s.n S)
    {ν r G : ℕ → ℝ → ℝ} (hco : IsFlowCoords b Q M θ g s.sched s.n S ν r G) :
    r s.n l = 0 := by
  obtain ⟨v, w, hw⟩ := hl.2
  rw [← s.sched_n] at hw
  exact congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
    ((hu s.n le_rfl l hS).unique (y₁ := (ν s.n l, r s.n l, G s.n l))
      (y₂ := (v, 0, w)) (hco s.n le_rfl l hS) hw)

/-- The normalization in paper line 2373 cancels against the scale in
the definition of the bare-mass coordinate derivative. -/
public theorem tangent_z_at_zero {ν r : ℝ → ℝ} {l d : ℝ}
    (hν : DifferentiableAt ℝ ν l) (hdr : HasDerivAt r d l) (hr : r l = 0) :
    ((b : ℝ) ^ n) ^ 2 * zCoord b n ν r l = ν l * d := by
  have hb : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
  unfold zCoord
  change _ * (_ * deriv (ν * r) l) = _
  rw [(hν.hasDerivAt.mul hdr).deriv, hr, mul_zero, zero_add, ← mul_assoc, inv_pow ((b : ℝ) ^ n) 2,
    mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hb)), one_mul]

end Phi44.Proofs
