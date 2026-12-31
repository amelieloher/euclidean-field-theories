module

public import Phi44.Defs.S12.Tuned
import Phi44.Proofs.S12.Exist.Sobolev

/-! Linearity of the scalar pairings, always on square-integrable data. -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Phi44.Proofs.S12Step

open S12Exist

variable {ι : Type*} {μ : Measure (ι → ℝ)} {f u v : (ι → ℝ) → ℂ}

theorem scalar_pairing_lincomb (hf : MemLp f 2 μ) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (a b : ℂ) :
    l2Inner μ f (fun φ => a * u φ + b * v φ) = a * l2Inner μ f u + b * l2Inner μ f v := by
  have huv : MemLp (fun φ => a * u φ + b * v φ) 2 μ := (hu.const_mul a).add (hv.const_mul b)
  rw [l2Inner_toLp hf huv, l2Inner_toLp hf hu, l2Inner_toLp hf hv]
  change ⟪hf.toLp f, (hu.const_smul a |>.add (hv.const_smul b)).toLp (a • u + b • v)⟫_ℂ = _
  rw [MemLp.toLp_add (hu.const_smul a) (hv.const_smul b), MemLp.toLp_const_smul, MemLp.toLp_const_smul, inner_add_right, inner_smul_right,
    inner_smul_right]

theorem scalar_pairing_neg_left (hf : MemLp f 2 μ) (hu : MemLp u 2 μ) :
    l2Inner μ (fun φ => -f φ) u = -l2Inner μ f u := by
  have hn : MemLp (fun φ => -f φ) 2 μ := hf.neg
  rw [l2Inner_toLp hn hu, l2Inner_toLp hf hu]
  change ⟪hf.neg.toLp (-f), hu.toLp u⟫_ℂ = _
  rw [MemLp.toLp_neg, inner_neg_left]

theorem sectorPerp_lincomb {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    {k : TorusSite N} {u v : TorusField N → ℂ}
    (hu : u ∈ sectorPerp μ k) (hv : v ∈ sectorPerp μ k) (a b : ℂ) :
    (fun φ => a * u φ + b * v φ) ∈ sectorPerp μ k := by
  refine ⟨hu.1, (hu.2.1.const_mul a).add (hv.2.1.const_mul b), ?_, ?_⟩
  · intro x
    filter_upwards [hu.2.2.1 x, hv.2.2.1 x] with φ hφ hφ'
    rw [hφ, hφ']
    ring
  · exact (scalar_pairing_lincomb hu.1 hu.2.1 hv.2.1 a b).trans (by
      rw [hu.2.2.2, hv.2.2.2, mul_zero, mul_zero, add_zero])

end Phi44.Proofs.S12Step
