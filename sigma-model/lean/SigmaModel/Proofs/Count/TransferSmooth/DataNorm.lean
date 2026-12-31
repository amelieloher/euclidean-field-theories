module

public import SigmaModel.Proofs.Count.TransferSmooth.Energy
public import SigmaModel.Proofs.Count.TransferSmooth.Polynomial
public import SigmaModel.Proofs.Count.TransferSmooth.Retained
public import SigmaModel.Proofs.Count.TransferSmooth.RegularAlgebra

/-! # Full weighted continuity of the root and polynomial terms (L7015–L7021, L7071). -/

public section

namespace SigmaModel.CountTransfer

private theorem plane_stepNorm_le (Y x : Lattice) {D : ℕ}
    (hd : Periods.plane.graphDist x Y ≤ D) : stepNorm (x - Y) ≤ D := by
  obtain ⟨z,hz,hlen⟩ := ObsLoads.graphDist_witness Periods.plane Y x
  change z = x - Y at hz
  subst z
  rw [hlen, ObsLoads.graphDist_symm]
  exact hd

private theorem shrink_tolerance {τ C : ℝ} (hτ : 0 < τ) (hC : 0 ≤ C) :
    ∃ t : ℝ, 0 < t ∧ ∀ d, 0 ≤ d → d ≤ t → C*d ≤ τ := by
  refine ⟨τ/(C+1), by positivity, ?_⟩
  intro d hd ht
  refine (mul_le_mul_of_nonneg_left ht hC).trans ?_
  calc
    _ = τ * (C/(C+1)) := by ring
    _ ≤ τ * 1 := mul_le_mul_of_nonneg_left (div_le_one (by linarith) |>.mpr (by linarith)) hτ.le
    _ = _ := mul_one _

/-- The high-weight energy bound and the entrywise root-product difference imply closeness
in the lower anchored norm, uniformly in the data. -/
theorem energy_norm_transfer (n r M : ℕ) (u p N ε : ℝ)
    (sym : Finset (Bool × Bool × Bool)) (hSym : (false, false, false) ∈ sym)
    (hM : 0 < M) (hu : 0 < u) (hp : 0 ≤ p) (hε : 0 < ε) [Nonempty (Sph n)] :
    ∃ t : ℝ, 0 < t ∧ ∀ (R S : Restoration ℂ n),
      R.sym = sym → S.sym = sym → R.geom.c₀ = S.geom.c₀ →
      R.energyRaw.IsRegular Periods.plane r M u (p+1) N →
      S.energyRaw.IsRegular Periods.plane r M u (p+1) N →
      (∀ Y l, |rootCoefficient R Y l - rootCoefficient S Y l| ≤ t) →
      (R.energyRaw - S.energyRaw).NormLe Periods.plane r M u p ε := by
  obtain ⟨D,K,τ,hτ,hRet⟩ := retained_norm_transfer (𝕜 := ℂ) (n := n) Periods.plane
    r M u p (N+N) ε hM hu hp hε
  obtain ⟨C,hC,hjet⟩ := energyRaw_data_jet n r sym u hu D K
  obtain ⟨t,ht,hsmall⟩ := shrink_tolerance hτ hC
  refine ⟨t,ht,?_⟩
  intro R S hR hS hc₀ hRE hSE hcoef
  apply hRet _ (regular_sub hRE hSE)
  intro Y P E hcard hd
  exact Tools.jetLe_mono (hjet R S hR hS hSym hc₀ t ht.le hcoef Y P E hcard
    (fun x hx => plane_stepNorm_le Y x (hd x hx))) (hsmall t ht.le le_rfl)

/-- The high-weight polynomial bound and the entrywise tensor difference imply closeness at
the common strength, uniformly in the data and the strength prefactors. -/
theorem polynomial_norm_transfer (n r M : ℕ) (u p N ε B₀ : ℝ)
    (sym : Finset (Bool × Bool × Bool)) (hSym : (false, false, false) ∈ sym)
    (hM : 0 < M) (hu : 0 < u) (hp : 0 ≤ p) (hε : 0 < ε) (hB₀ : 0 ≤ B₀)
    [Nonempty (Sph n)] :
    ∃ t : ℝ, 0 < t ∧ ∀ (R S : Restoration ℂ n) (B : ℂ),
      R.sym = sym → S.sym = sym →
      (∀ p' ∈ polyOrders, ‖B ^ ((p'.2 : ℤ) - p'.1)‖ ≤ B₀) →
      (R.polyRaw B).IsRegular Periods.plane r M u (p+1) N →
      (S.polyRaw B).IsRegular Periods.plane r M u (p+1) N →
      (∀ p' ∈ polyOrders, ∀ d, |R.poly p'.1 p'.2 d - S.poly p'.1 p'.2 d| ≤ t) →
      (R.polyRaw B - S.polyRaw B).NormLe Periods.plane r M u p ε := by
  obtain ⟨D,K,τ,hτ,hRet⟩ := retained_norm_transfer (𝕜 := ℂ) (n := n) Periods.plane
    r M u p (N+N) ε hM hu hp hε
  obtain ⟨C,hC,hjet⟩ := polyRaw_data_jet n r sym u hu D K B₀ hB₀
  obtain ⟨t,ht,hsmall⟩ := shrink_tolerance hτ hC
  refine ⟨t,ht,?_⟩
  intro R S B hR hS hB hRE hSE hcoef
  apply hRet _ (regular_sub hRE hSE)
  intro Y P E hcard hd
  exact Tools.jetLe_mono (hjet R S hR hS hSym B t ht.le hB hcoef Y P E hcard
    (fun x hx => plane_stepNorm_le Y x (hd x hx))) (hsmall t ht.le le_rfl)

end SigmaModel.CountTransfer

