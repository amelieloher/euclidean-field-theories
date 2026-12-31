module

public import SigmaModel.Proofs.Step.WindowRetained.WickPairMarginal
public import SigmaModel.Proofs.Step.WindowRetained.CompleteWindow

/-! Individual ordered pairs in the padded Gaussian region,
LowWindowRetainedBound, L2040–L2055. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset MeasureTheory

variable {n : ℕ} (X₀ : StepData)

local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "I" => X₀.shortIn n

/-- The marginal of the prescribed window yields each ordered Wick covariance. -/
theorem gaussian_window_pair (hP : FormalWindowPolynomial.Stmt)
    (B C : Finset Lattice) (Y : Lattice) (V : Config Lattice n)
    (hsub : (X).free B ∅ ⊆ (X).free C ∅)
    (hcomplete : ∀ x ∈ (X).free B ∅, planeBall x (3 * (X).range + 3) ⊆ (X).free C ∅)
    (hPSD : ((X).matC C ∅).PosSemidef)
    (hCov : ∀ x y : Lattice, planeBall x (3 * (X).range + 3) ⊆ (X).free C ∅ →
      y ∈ (X).free C ∅ → (X).covK C ∅ x y = (I).ops.cov x y)
    (hMarg : ∀ A : Finset ((X).free C ∅),
      (∀ x ∈ A, planeBall x.1 (3 * (X).range + 3) ⊆ (X).free C ∅) →
      Measure.map
        (fun Z : (X).free C ∅ × Fin n → ℝ => fun p : A × Fin n => Z (p.1.1,p.2))
        ((X).noise n C ∅) = Bg.gaussianCoords 0 (Matrix.kronecker
          (Matrix.of fun x y : A => (I).ops.cov x.1.1 y.1.1)
          (1 : Matrix (Fin n) (Fin n) ℝ))) :
    ∀ o j k, j ≤ 5 → k ≤ 5 →
      let F := ((I).term j Y).inWindow ((X).windowLegs B)
      let H := ((I).term k o).inWindow ((X).windowLegs B)
      integralCovariance ((X).noise n C ∅)
        (fun z => F.eval (X₀.legs Y V ((X).noiseField C z)))
        (fun z => H.eval (X₀.legs Y V ((X).noiseField C z))) =
        (gramCov n (I).ops.cov F H).eval (X₀.legs Y V 0) := by
  classical
  let A : Finset ((X).free C ∅) := univ.filter fun x => x.val ∈ (X).free B ∅
  let f (a : A) : Lattice := a.1.1
  have hf : Function.Injective f := fun a b h => Subtype.ext (Subtype.ext h)
  have hA (a : (X).free C ∅) (ha : a ∈ A) :
      planeBall a.1 (3 * (X).range + 3) ⊆ (X).free C ∅ :=
    hcomplete _ (mem_filter.mp ha).2
  have hJ (x : Lattice) (hx : Leg.noise x ∈ (X).windowLegs B) : x ∈ Set.range f := by
    have hx' : x ∈ (X).free B ∅ := by
      simpa [StepOn.windowLegs] using hx
    let a : (X).free C ∅ := ⟨x,hsub hx'⟩
    exact ⟨⟨a,mem_filter.mpr ⟨mem_univ _,hx'⟩⟩,rfl⟩
  have hC : (Matrix.of fun a b : A => (I).ops.cov (f a) (f b)).PosSemidef := by
    have he : (Matrix.of fun a b : A => (I).ops.cov (f a) (f b)) =
        ((X).matC C ∅).submatrix Subtype.val Subtype.val := by
      ext a b
      exact (hCov _ _ (hA a.1 a.2) b.1.2).symm
    rw [he]
    exact hPSD.submatrix _
  let L (Z : (X).free C ∅ × Fin n → ℝ) (p : A × Fin n) : ℝ := Z (p.1.1,p.2)
  have hL : Measurable L := Measurable.of_eval fun p => measurable_pi_apply (p.1.1,p.2)
  let v (z : Lattice) : Amb n := if z ∈ Periods.plane.ball X₀.M' Y then
    X₀.eps⁻¹ • tang (V Y : Amb n) (V z) else 0
  have hv (z : Lattice) : inner ℝ (V Y : Amb n) (v z) = 0 := by
    unfold v
    split
    · simp [tang, inner_sub_right, inner_smul_right]
    · simp
  have hW (z : (X).free C ∅ × Fin n → ℝ) (a : A) :
      (X).noiseField C z (f a) = WithLp.toLp 2 (fun i => L z (a,i)) := by
    simp [StepOn.noiseField, f, L, a.1.2]
  have he : ‖(V Y : Amb n)‖ = 1 := norm_eq_of_mem_sphere (V Y)
  intro o j k hj hk
  exact retained_pair_marginal hP I ((X).windowLegs B) f hf hJ hC
    (V Y : Amb n) v he hv ((X).noise n C ∅) L hL (hMarg A hA) ((X).noiseField C) hW
    Y o j k hj hk

end SigmaModel.WindowRetained


