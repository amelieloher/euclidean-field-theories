module

public import SigmaModel.Proofs.Spin.Divergence.OutputData
public import SigmaModel.Proofs.Spin.Divergence.FarHessian
public import SigmaModel.Proofs.Spin.Divergence.InverseBudget
public import SigmaModel.Proofs.Spin.Divergence.FieldBound

/-!
# Fixed-output weighted inverse data

L3322–L3328 and L3349–L3356. The global small jet and the far quadratic
estimate supply the coordinate score and weighted Hessian envelopes.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace SigmaModel.SpinDivergence

open Bg LiftFlatScore SpinOutput

noncomputable section

variable {L r n : ℕ} [NeZero L] {G : Type}

/-- The regularity and weighted matrix bounds needed for all source tests
at one fixed output. -/
structure WeightedAuxiliary (D : SpinAuxiliary L r n) (g : StepGrid)
    (V : Config ((spinAux L r).Grp 1) n) (α A₀ T₀ K₀ : ℝ)
    extends AuxiliaryTransfer (G := G) D g V where
  weight_cov : ∀ i, ∑ j, spinInverseWeight α D.σ (((spinAux L r).per 0).dist i.1 j.1) *
    |spinCovCoords n D.ops.cov i j| ≤ A₀
  weight_inverse : ∀ i, ∑ j, spinInverseWeight α D.σ (((spinAux L r).per 0).dist i.1 j.1) *
    |spinInverseEnvelope (spinCovCoords n D.ops.cov) s H i j| ≤ T₀
  neumann_factor : ∑ i, s i * (Real.pi/2)*Real.sqrt (spinCovCoords n D.ops.cov i i) ≤ K₀

@[expose] def fixed_weighted_auxiliary (D : SpinAuxiliary L r n) (g : StepGrid)
    (V : Config ((spinAux L r).Grp 1) n)
    (chart : ChartTransfer ((spinAux L r).Grp 0) G n)
    (hpole : chart.pole = SpinAuxiliary.pole V) (hnoise : chart.noise = spinNoise D.b)
    (hσeq : chart.σ = D.σ)
    (hD : D.ops.IsExact ((spinAux L r).per 0).step ((spinAux L r).per 1).step D.c₀)
    (hW : ContDiff ℝ 2 (D.potential g V))
    (α A₀ T₀ K₀ E F D₁ : ℝ) (k : ℕ)
    (K : (spinAux L r).Grp 0 → (spinAux L r).Grp 0 → ℝ)
    (hjet : ∀ z, |D.potential g V z - D.potential g V 0| ≤ E*spinNoise D.b^2*D.σ^k ∧
      (∀ i, |coordDeriv i (D.potential g V) z| ≤ E*spinNoise D.b^2*D.σ^k) ∧
      ∀ i j, |coordDeriv j (coordDeriv i (D.potential g V)) z| ≤ E*spinNoise D.b^2*D.σ^k)
    (hfar : ∀ z i j, D₁*D.σ^6 < ((spinAux L r).per 0).dist j.1 i.1 →
      |coordDeriv j (coordDeriv i (D.potential g V)) z| ≤
        F*D.σ^40*(|K i.1 j.1|+|K j.1 i.1|))
    (hrow : ∀ i, ∑ j, spinInverseWeight α D.σ (((spinAux L r).per 0).dist i.1 j.1) *
      |spinCovCoords n D.ops.cov i j| ≤ A₀)
    (hinv : let s := fun _ : (spinAux L r).Grp 0 × Fin n => E*spinNoise D.b^2*D.σ^k
      let H : Matrix ((spinAux L r).Grp 0 × Fin n) ((spinAux L r).Grp 0 × Fin n) ℝ :=
        fun i j => if ((spinAux L r).per 0).dist j.1 i.1 ≤ D₁*D.σ^6 then s i
          else F*D.σ^40*(|K i.1 j.1|+|K j.1 i.1|)
      (∀ i, ∑ j, spinInverseWeight α D.σ (((spinAux L r).per 0).dist i.1 j.1) *
        |spinInverseEnvelope (spinCovCoords n D.ops.cov) s H i j| ≤ T₀) ∧
      (∑ i, s i*(Real.pi/2)*Real.sqrt (spinCovCoords n D.ops.cov i i)) ≤ K₀) :
    WeightedAuxiliary (G := G) D g V α A₀ T₀ K₀ := by
  let s := fun _ : (spinAux L r).Grp 0 × Fin n => E*spinNoise D.b^2*D.σ^k
  let H : Matrix ((spinAux L r).Grp 0 × Fin n) ((spinAux L r).Grp 0 × Fin n) ℝ :=
    fun i j => if ((spinAux L r).per 0).dist j.1 i.1 ≤ D₁*D.σ^6 then s i
      else F*D.σ^40*(|K i.1 j.1|+|K j.1 i.1|)
  refine ⟨⟨chart,hpole,hnoise,hσeq,hD,hW,
    |D.potential g V 0|+E*spinNoise D.b^2*D.σ^k,?_,s,H,fun z i => (hjet z).2.1 i,?_⟩,
    hrow,hinv.1,hinv.2⟩
  · intro z
    have h := (abs_add_le (D.potential g V z-D.potential g V 0) (D.potential g V 0)).trans
      (add_le_add_left (hjet z).1 _)
    rw [sub_add_cancel,add_comm] at h
    exact h
  · intro z i j
    change _ ≤ if _ then _ else _
    split
    · exact (hjet z).2.2 i j
    · rename_i h
      exact hfar z i j (lt_of_not_ge h)

end

end SigmaModel.SpinDivergence
