module

public import Phi44.Proofs.S1314.Generator.CylinderIto
public import Phi44.Proofs.S1314.Generator.BoxFlow
public import Phi44.Defs.P1b.Critical
import Phi44.Proofs.P1.Grad.Moments

/-! Local moments of the box initial spins and of the full drift. -/

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace Phi44.Proofs.Generator

private theorem spin_power_four {g m : ℝ} {μ : Measure Field} (hμ : IsFreeState g m μ)
    (x : Site) (k : ℕ) : MemLp (fun φ => φ x ^ k) 4 μ := by
  apply (memLp_norm_rpow_iff (q := 2) ((measurable_pi_apply x).pow_const k).aestronglyMeasurable
    (by norm_num) (by norm_num)).mp
  have H := Grad.spin_power_memLp hμ x (k * 2)
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, ← pow_mul]
  rw [show (4 : ℝ≥0∞) / 2 = 2 by
    rw [← ENNReal.coe_ofNat 4, ← ENNReal.coe_ofNat 2, ← ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0)]
    norm_num]
  exact H

private theorem euclidean_readout_four {μ : Measure Field} [IsFiniteMeasure μ] (S : Finset Site) {b : Field → Field}
    (hb : ∀ i : S, MemLp (fun φ => b φ i) 4 μ) :
    MemLp (fun φ => ‖spinVec S (b φ)‖) 4 μ := by
  let e := EuclideanSpace.basisFun S ℝ
  have hsum : MemLp (fun φ => ∑ i : S, b φ i • e i) 4 μ :=
    memLp_finsetSum _ fun i _ => (hb i).smul (memLp_const (p := ∞) (e i))
  have he (φ : Field) : spinVec S (b φ) = ∑ i : S, b φ i • e i := by
    conv_lhs => rw [← e.sum_repr (spinVec S (b φ))]
    rfl
  simpa only [he] using hsum.norm

/-- Spin norms and drift norms lie in (L^4), giving the mixed (L^2) envelope
needed for a box function with linearly growing derivatives. -/
public theorem critical_box_graph_moments (S : Finset Site) {g : ℝ}
    (hμ : CriticalLawWellDefined g) (C : ℝ) :
    let μ := criticalLaw g
    let B (v : BoxE S) := C * (1 + ‖v‖)
    let d (φ : Field) := ‖spinVec S (langevinDrift (criticalMass g) g φ)‖
    MemLp (B ∘ spinVec S) 2 μ ∧ MemLp (fun φ => B (spinVec S φ) * d φ) 2 μ ∧ MemLp d 2 μ := by
  let μ := criticalLaw g
  let : IsProbabilityMeasure μ := hμ.isProbabilityMeasure_criticalLaw
  have h : IsFreeState g (criticalMass g) μ := hμ.isFreeState (criticalMass g)
  have hs (x : Site) : MemLp (fun φ => φ x) 4 μ := by
    simpa only [pow_one] using spin_power_four h x 1
  have hd (x : Site) : MemLp (fun φ => langevinDrift (criticalMass g) g φ x) 4 μ := by
    unfold langevinDrift latticeLaplacian
    have H : MemLp (fun φ => ∑ i : Fin 4,
        (φ (x + unitVec i) + φ (x - unitVec i) - 2 * φ x)) 4 μ :=
      memLp_finsetSum _ fun i _ => ((hs _).add (hs _)).sub ((hs x).const_mul 2)
    exact (H.sub ((hs x).const_mul (criticalMass g))).sub ((spin_power_four h x 3).const_mul g)
  have hx : MemLp (fun φ => ‖spinVec S φ‖) 4 μ :=
    euclidean_readout_four S (b := id) fun i => hs i
  have hD := euclidean_readout_four S (b := langevinDrift (criticalMass g) g) fun i => hd i
  have hB := ((memLp_const (1 : ℝ)).add hx).const_mul C
  have h24 : (2 : ℝ≥0∞) ≤ 4 := by norm_num
  let : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← ENNReal.coe_ofNat 4, ← ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0), ← ENNReal.coe_add, ← ENNReal.coe_inv_two]
    norm_num⟩
  exact ⟨hB.mono_exponent h24, hB.mul hD, hD.mono_exponent h24⟩

end Phi44.Proofs.Generator
