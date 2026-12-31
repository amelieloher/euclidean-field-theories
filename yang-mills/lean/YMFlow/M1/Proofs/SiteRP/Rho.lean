module

public import YMFlow.Defs.Group
import YMFlow.Lib.Haar.Haar01

/-!
# `ρ` is invariant under inversion and conjugation (helper of SiteRP)
-/

@[expose] public section

namespace YMFlow.M1.SiteRP

open YMFlow

variable {N : ℕ}

theorem rho_aux1 (A B C D : SU N) : rho (A⁻¹ * B * C⁻¹⁻¹ * D⁻¹) = rho (A * D * C⁻¹ * B⁻¹) := by
  have : A⁻¹ * B * C⁻¹⁻¹ * D⁻¹ = A⁻¹ * (A * D * C⁻¹ * B⁻¹)⁻¹ * A⁻¹⁻¹ := by group
  rw [this, Lib.Haar.rho_conj_inv]

theorem rho_aux2 (A B C D : SU N) : rho (C * D⁻¹ * A⁻¹ * B⁻¹⁻¹) = rho (A * D * C⁻¹ * B⁻¹) := by
  have : C * D⁻¹ * A⁻¹ * B⁻¹⁻¹ = B⁻¹ * (A * D * C⁻¹ * B⁻¹)⁻¹ * B⁻¹⁻¹ := by group
  rw [this, Lib.Haar.rho_conj_inv]

end YMFlow.M1.SiteRP
