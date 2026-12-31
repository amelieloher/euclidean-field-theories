module

public import SigmaModel.Proofs.Point.FreeHeat.GraphLift
public import SigmaModel.Proofs.Point.WaveMoved.Cylinder
public import SigmaModel.Proofs.Point.WaveLayer.SourceDense
public import SigmaModel.Proofs.Bg.Laws.Poly.PolyDense
public import SigmaModel.Proofs.Bg.Forms.FibreFields.Core

/-!
# Exterior coefficients for PartialFibre (L7407–L7412)

Multiplying a smooth interior test by a polynomial in exterior spins
leaves the partial derivative on the interior test.
-/

public section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace SigmaModel.FormCalc.PartialFibre

open Bg FormCalc

noncomputable section

variable {n t w : ℕ} (Q : Finset (Site t w))

local notation "Ω" => Config (Site t w) n
local notation "X" => Config {x : Site t w // x ∉ Q} n

/-- A polynomial on exterior spins, viewed as a cylinder on all spins. -/
def exteriorPolynomial (S : Finset {x : Site t w // x ∉ Q})
    (p : MvPolynomial (S × Fin n) ℂ) : LocalFun (Site t w) n where
  sites := S.image Subtype.val
  toFun u := p.eval fun j =>
    ((u ⟨j.1.val.val, Finset.mem_image_of_mem Subtype.val j.1.property⟩) j.2 : ℂ)
  smooth := by
    induction p using MvPolynomial.induction_on with
    | C a => simpa only [MvPolynomial.eval_C] using contDiff_const
    | add p r hp hr => simpa only [map_add] using hp.add hr
    | mul_X p j hp =>
      simp only [map_mul, MvPolynomial.eval_X]
      exact hp.mul (Complex.ofRealCLM.contDiff.comp
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j.2).contDiff.comp
          (show (S.image Subtype.val → Amb n) →L[ℝ] Amb n from
            ContinuousLinearMap.proj
              ⟨j.1.val.val, Finset.mem_image_of_mem Subtype.val j.1.property⟩).contDiff))

theorem exteriorPolynomial_val (S : Finset {x : Site t w // x ∉ Q})
    (p : MvPolynomial (S × Fin n) ℂ) (q : Ω) :
    (exteriorPolynomial Q S p).val q = spinPolynomial S p (exterior Q q) := by
  unfold exteriorPolynomial LocalFun.val spinPolynomial exterior
  rfl

theorem exteriorPolynomial_grad (S : Finset {x : Site t w // x ∉ Q})
    (p : MvPolynomial (S × Fin n) ℂ) (q : Ω) (x : Q) :
    (exteriorPolynomial Q S p).grad q x = 0 := by
  classical
  have hx : (x : Site t w) ∉ (exteriorPolynomial Q S p).sites := by
    intro h
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h
    exact y.property (hy ▸ x.property)
  ext i
  simp [LocalFun.grad, LocalFun.ambGrad, hx]

/-- The global smooth test with an exterior polynomial coefficient. -/
def productTest (a : LocalFun Q n) (S : Finset {x : Site t w // x ∉ Q})
    (p : MvPolynomial (S × Fin n) ℂ) : LocalFun (Site t w) n :=
  WaveMoved.mulTest (exteriorPolynomial Q S p) (FreeHeat.liftTest Q a)

theorem productTest_val (a : LocalFun Q n) (S : Finset {x : Site t w // x ∉ Q})
    (p : MvPolynomial (S × Fin n) ℂ) (q : Ω) :
    (productTest Q a S p).val q =
      spinPolynomial S p (exterior Q q) * a.val (Q.restrict q) := by
  rw [productTest, WaveMoved.mulTest_val, exteriorPolynomial_val, FreeHeat.liftTest_val]

theorem productTest_grad (a : LocalFun Q n) (S : Finset {x : Site t w // x ∉ Q})
    (p : MvPolynomial (S × Fin n) ℂ) (q : Ω) (x : Q) :
    (productTest Q a S p).grad q x =
      spinPolynomial S p (exterior Q q) • a.grad (Q.restrict q) x := by
  rw [productTest, WaveMoved.mulTest_grad, exteriorPolynomial_grad, smul_zero, add_zero,
    exteriorPolynomial_val, FreeHeat.liftTest_grad]
  simp [FreeHeat.extendForm, ConditionalWave.extendField, x.property]

end

end SigmaModel.FormCalc.PartialFibre
