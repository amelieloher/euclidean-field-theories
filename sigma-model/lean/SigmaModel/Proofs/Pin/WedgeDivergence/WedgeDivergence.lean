module

public import SigmaModel.Proofs.Pin.WedgeDivergence.Pairing
public import SigmaModel.Proofs.Lift.OffsetNear.WeightedAdjoint
public import SigmaModel.Proofs.Bg.Forms.Codifferential.Rotation

/-! PinWedgeDivergence (L4334–L4344). Weighted adjunction in the rotation frame. -/

public section

open MeasureTheory Finset
open scoped Matrix ENNReal

namespace SigmaModel.PinWedge

open Bg FormCalc
noncomputable section
variable {X : Type*} [Fintype X] {n : ℕ}

open Classical in
private def deriv (a : LiftLabel X n) (f : (X → Amb n) → ℝ) (u : X → Amb n) : ℝ :=
  rotDeriv a.1 (planeGenerator a.2) f u

private theorem deriv_smooth (a : LiftLabel X n) {f : (X → Amb n) → ℝ}
    (hf : ContDiff ℝ (⊤ : ENat) f) : ContDiff ℝ (⊤ : ENat) (deriv a f) := by
  classical
  exact LiftOffsetNear.rotation_smooth _ _ hf

private theorem deriv_trace (a : LiftLabel X n) {f : (X → Amb n) → ℝ}
    (hf : ContDiff ℝ (⊤ : ENat) f) (q : Config X n) :
    liftBasisDeriv a (fun r => f (ambientConfig r)) q = deriv a f (ambientConfig q) := by
  classical
  exact Tools.liftBasisDeriv_eq_rotDeriv a (hf.differentiable (by simp)) q

private theorem wedge_sum {ι : Type*} [Fintype ι] (C F B : ι → ι → ℝ)
    (hC : ∀ a b, C a b = - C b a) :
    (∑ a, ∑ b, C a b * (F a b - F b a + B a b)) / 2 =
      (∑ a, ∑ b, C a b * F a b) + (∑ a, ∑ b, C a b * B a b) / 2 := by
  have hs : (∑ a, ∑ b, C a b * F b a) = -(∑ a, ∑ b, C a b * F a b) := by
    rw [sum_comm, ← sum_neg_distrib]
    apply sum_congr rfl
    intro a _
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro b _
    rw [hC b a]
    ring
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, hs]
  ring

private def bracketTest (ψ : Smooth ℝ X n 1) (a b : LiftLabel X n) (u : X → Amb n) : ℝ :=
  ∑ d, pinComm (pinBasis a) (pinBasis b) d * testOne ψ d u

private theorem bracketTest_smooth (ψ : Smooth ℝ X n 1) (a b : LiftLabel X n) :
    ContDiff ℝ (⊤ : ENat) (bracketTest ψ a b) :=
  ContDiff.sum fun d _ => contDiff_const.mul (testOne_smooth ψ d)

private def leftTerm (ψ : Smooth ℝ X n 1)
    (T : LiftLabel X n → LiftLabel X n → (X → Amb n) → ℝ)
    (a b : LiftLabel X n) (u : X → Amb n) : ℝ :=
  T a b u * deriv a (testOne ψ b) u + T a b u * bracketTest ψ a b u / 2

private def rightTerm (ψ : Smooth ℝ X n 1)
    (U : (X → Amb n) → ℝ)
    (T : LiftLabel X n → LiftLabel X n → (X → Amb n) → ℝ)
    (a b : LiftLabel X n) (u : X → Amb n) : ℝ :=
  (T a b u * deriv a U u - deriv a (T a b) u) * testOne ψ b u +
    T a b u * bracketTest ψ a b u / 2

private theorem leftTerm_smooth (ψ : Smooth ℝ X n 1)
    (T : LiftLabel X n → LiftLabel X n → (X → Amb n) → ℝ)
    (hT : ∀ a b, ContDiff ℝ (⊤ : ENat) (T a b)) (a b : LiftLabel X n) :
    ContDiff ℝ (⊤ : ENat) (leftTerm ψ T a b) :=
  ((hT a b).mul (deriv_smooth a (testOne_smooth ψ b))).add
    (((hT a b).mul (bracketTest_smooth ψ a b)).div_const 2)

private theorem rightTerm_smooth (ψ : Smooth ℝ X n 1)
    (U : (X → Amb n) → ℝ) (hU : ContDiff ℝ (⊤ : ENat) U)
    (T : LiftLabel X n → LiftLabel X n → (X → Amb n) → ℝ)
    (hT : ∀ a b, ContDiff ℝ (⊤ : ENat) (T a b)) (a b : LiftLabel X n) :
    ContDiff ℝ (⊤ : ENat) (rightTerm ψ U T a b) :=
  ((((hT a b).mul (deriv_smooth a hU)).sub (deriv_smooth a (hT a b))).mul
    (testOne_smooth ψ b)).add (((hT a b).mul (bracketTest_smooth ψ a b)).div_const 2)

private theorem integrable_trace (U : (X → Amb n) → ℝ) (hU : Continuous U)
    {f : (X → Amb n) → ℝ} (hf : Continuous f) :
    Integrable (fun q : Config X n => f (ambientConfig q)) (expLaw U) := by
  let := Bg.Codifferential.finite_expLaw hU
  exact (hf.comp LocFreeMoment.continuous_ambientConfig).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem term_adjoint (ψ : Smooth ℝ X n 1)
    (U : (X → Amb n) → ℝ) (hU : ContDiff ℝ (⊤ : ENat) U)
    (T : LiftLabel X n → LiftLabel X n → (X → Amb n) → ℝ)
    (hT : ∀ a b, ContDiff ℝ (⊤ : ENat) (T a b)) (a b : LiftLabel X n) :
    (∫ q, leftTerm ψ T a b (ambientConfig q) ∂expLaw U) =
      ∫ q, rightTerm ψ U T a b (ambientConfig q) ∂expLaw U := by
  classical
  let f (u : X → Amb n) := T a b u * deriv a (testOne ψ b) u
  let g (u : X → Amb n) := (T a b u * deriv a U u - deriv a (T a b) u) * testOne ψ b u
  let k (u : X → Amb n) := T a b u * bracketTest ψ a b u / 2
  have hf : ContDiff ℝ (⊤ : ENat) f := (hT a b).mul (deriv_smooth a (testOne_smooth ψ b))
  have hg : ContDiff ℝ (⊤ : ENat) g :=
    (((hT a b).mul (deriv_smooth a hU)).sub (deriv_smooth a (hT a b))).mul (testOne_smooth ψ b)
  have hk : ContDiff ℝ (⊤ : ENat) k :=
    ((hT a b).mul (bracketTest_smooth ψ a b)).div_const 2
  have hi : (∫ q, f (ambientConfig q) ∂expLaw U) =
      ∫ q, g (ambientConfig q) ∂expLaw U :=
    LiftOffsetNear.rotation_adjoint a.1 (planeGenerator a.2)
      (Harmonics.plane_skew a.2) U (T a b) (testOne ψ b) hU (hT a b) (testOne_smooth ψ b)
  change (∫ q, f (ambientConfig q) + k (ambientConfig q) ∂expLaw U) =
    ∫ q, g (ambientConfig q) + k (ambientConfig q) ∂expLaw U
  have hfi := integrable_trace U hU.continuous (f := f) hf.continuous
  have hgi := integrable_trace U hU.continuous (f := g) hg.continuous
  have hki := integrable_trace U hU.continuous (f := k) hk.continuous
  rw [integral_add hfi hki, integral_add hgi hki, hi]

private theorem left_eq (ψ : Smooth ℝ X n 1)
    (C : Config X n → Matrix (LiftLabel X n) (LiftLabel X n) ℝ)
    (T : LiftLabel X n → LiftLabel X n → (X → Amb n) → ℝ)
    (hT : ∀ a b q, T a b (ambientConfig q) = C q a b)
    (hC : ∀ q, PinAlternating (C q)) (q : Config X n) :
    (∑ I, pinTwo (C q) q I * ψ.ext (fun _ => 1) q I) / 2 =
      ∑ a, ∑ b, leftTerm ψ T a b (ambientConfig q) := by
  classical
  rw [two_pair ψ (C q) (hC q)]
  simp_rw [extOne_rotation]
  change (∑ a, ∑ b, C q a b * (deriv a (testOne ψ b) (ambientConfig q) -
    deriv b (testOne ψ a) (ambientConfig q) + bracketTest ψ a b (ambientConfig q))) / 2 = _
  rw [wedge_sum _ _ _ (hC q)]
  simp only [leftTerm, hT, sum_add_distrib]
  congr 1
  simp_rw [sum_div]

private theorem right_eq (ψ : Smooth ℝ X n 1)
    (D : Config X n → ℝ) (U : (X → Amb n) → ℝ) (hU : ContDiff ℝ (⊤ : ENat) U)
    (eU : ∀ q, U (ambientConfig q) = D q)
    (C : Config X n → Matrix (LiftLabel X n) (LiftLabel X n) ℝ)
    (T : LiftLabel X n → LiftLabel X n → (X → Amb n) → ℝ)
    (hT : ∀ a b, ContDiff ℝ (⊤ : ENat) (T a b))
    (eT : ∀ a b q, T a b (ambientConfig q) = C q a b)
    (q : Config X n) :
    ∑ I, pinOne (pinDiv D C q) q I * ψ.val q I =
      ∑ a, ∑ b, rightTerm ψ U T a b (ambientConfig q) := by
  classical
  rw [one_pair]
  change (∑ d, pinDiv D C q d * testOne ψ d (ambientConfig q)) = _
  have hd (a : LiftLabel X n) : liftBasisDeriv a D q = deriv a U (ambientConfig q) := by
    rw [← deriv_trace a hU]
    simp_rw [eU]
  have hc (a b : LiftLabel X n) :
      liftBasisDeriv a (fun r => C r a b) q = deriv a (T a b) (ambientConfig q) := by
    rw [← deriv_trace a (hT a b)]
    simp_rw [eT]
  simp only [pinDiv, liftDiv, hd, hc, rightTerm, eT, add_mul, sum_add_distrib, sum_mul,
    div_mul_eq_mul_div, ← sum_div]
  congr 1
  · exact sum_comm
  · simp only [bracketTest]
    let F (a b d : LiftLabel X n) :=
      C q a b * pinComm (pinBasis a) (pinBasis b) d * testOne ψ d (ambientConfig q)
    calc
      _ = (∑ d, ∑ a, ∑ b, F a b d) / 2 := rfl
      _ = (∑ a, ∑ d, ∑ b, F a b d) / 2 := by rw [sum_comm (f := fun d a => ∑ b, F a b d)]
      _ = (∑ a, ∑ b, ∑ d, F a b d) / 2 := by
        congr 1
        apply sum_congr rfl
        intro a _
        exact sum_comm
      _ = _ := by
        congr 1
        apply sum_congr rfl
        intro a _
        apply sum_congr rfl
        intro b _
        rw [mul_sum]
        apply sum_congr rfl
        intro d _
        dsimp [F]
        ring

private theorem sum_terms (ψ : Smooth ℝ X n 1)
    (U : (X → Amb n) → ℝ) (hU : ContDiff ℝ (⊤ : ENat) U)
    (T : LiftLabel X n → LiftLabel X n → (X → Amb n) → ℝ)
    (hT : ∀ a b, ContDiff ℝ (⊤ : ENat) (T a b)) :
    let L := fun q : Config X n => ∑ a, ∑ b, leftTerm ψ T a b (ambientConfig q)
    let R := fun q : Config X n => ∑ a, ∑ b, rightTerm ψ U T a b (ambientConfig q)
    Integrable L (expLaw U) ∧ Integrable R (expLaw U) ∧
      (∫ q, L q ∂expLaw U) = ∫ q, R q ∂expLaw U := by
  intro L R
  have hl (a b : LiftLabel X n) := integrable_trace U hU.continuous
    (f := leftTerm ψ T a b) (leftTerm_smooth ψ T hT a b).continuous
  have hr (a b : LiftLabel X n) := integrable_trace U hU.continuous
    (f := rightTerm ψ U T a b) (rightTerm_smooth ψ U hU T hT a b).continuous
  have hl' (a : LiftLabel X n) : Integrable (fun q : Config X n =>
      ∑ b, leftTerm ψ T a b (ambientConfig q)) (expLaw U) :=
    integrable_finsetSum _ fun b _ => hl a b
  have hr' (a : LiftLabel X n) : Integrable (fun q : Config X n =>
      ∑ b, rightTerm ψ U T a b (ambientConfig q)) (expLaw U) :=
    integrable_finsetSum _ fun b _ => hr a b
  refine ⟨integrable_finsetSum _ fun a _ => hl' a,
    integrable_finsetSum _ fun a _ => hr' a, ?_⟩
  dsimp only [L, R]
  rw [integral_finsetSum _ (fun a _ => hl' a), integral_finsetSum _ (fun a _ => hr' a)]
  apply sum_congr rfl
  intro a _
  rw [integral_finsetSum _ (fun b _ => hl a b), integral_finsetSum _ (fun b _ => hr a b)]
  apply sum_congr rfl
  intro b _
  exact term_adjoint ψ U hU T hT a b

end
end SigmaModel.PinWedge

namespace SigmaModel

open Bg FormCalc PinWedge

theorem PinWedgeDivergence.proof : PinWedgeDivergence.Stmt := by
  intro n X _ D hD C hC hAlt ψ
  obtain ⟨U, hU, eU⟩ := hD
  choose T hT eT using hC
  intro μ left right
  have hμ : μ = expLaw U := by
    unfold μ expLaw
    congr 1
    funext q
    rw [← eU]
    rfl
  have hl : left = fun q => ∑ a, ∑ b, leftTerm ψ T a b (ambientConfig q) :=
    funext fun q => left_eq ψ C T eT hAlt q
  have hr : right = fun q => ∑ a, ∑ b, rightTerm ψ U T a b (ambientConfig q) :=
    funext fun q => right_eq ψ D U hU eU C T hT eT q
  rw [hμ, hl, hr]
  exact sum_terms ψ U hU T hT

end SigmaModel
