module

public import YMFlow.Paper.Defs.AppBGraph
public import YMFlow.Lib.SUChart.SUChart07

/-!
# l.fieldenergy, stage A3: the support of the kernel of `𝒟_U(A)`

`gaugeDKer U A i φ` (AppBGraph) vanishes unless the point of the gauge label `φ` is an end of the link of `i`: the
gauge transformation `exp(-sφ)` acts on the link `e` only through its values at the two ends of `e`. So the sums over
the gauge labels in `gaugeProjZ` (clause 8 of `F2AbsConvS`) and in `logDetFactor` (clause 9) have finitely many
nonzero terms.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {R : Type} [CommRing R]

/-- **Support of `𝒟_U(A)`**: the kernel vanishes at gauge labels away from the ends of the link. -/
theorem gaugeDKer_eq_zero (U : Field R (SU N)) (A : Field R (Lie N)) (i : Link R × LieIdx N) (φ : Pt R × LieIdx N)
    (h1 : φ.1 ≠ i.1.1) (h2 : φ.1 ≠ i.1.tgt) : gaugeDKer U A i φ = 0 := by
  classical
  have hconst : (fun s : ℝ => logSU (gaugeAct (fun x => expSU ((-s) • (Pi.single φ.1 (lieBasis N φ.2) : Pt R → Lie N) x))
      (expMul A U) i.1 * (U i.1)⁻¹)) = fun _ => logSU (expMul A U i.1 * (U i.1)⁻¹) := by
    funext s
    simp only [gaugeAct, Pi.single_eq_of_ne (Ne.symm h1), Pi.single_eq_of_ne (Ne.symm h2), smul_zero,
      YMFlow.Lib.SUChart.expSU_zero', one_mul, inv_one, mul_one]
  unfold gaugeDKer gaugeDerivD
  rw [hconst, deriv_const, inner_zero_right]

end YMFlow.M3.Proofs.FieldEnergyS
