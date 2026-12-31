module

public import Phi44.Defs.S8b.Waves
public import Phi44.Defs.S12.Tuned
public import Phi44.Defs.S12.Setup

/-!
# The recursive prediction along the observation chain

The wave prediction is the backward conditional expectation,
as in Proposition 8.22, paper line 2666.
-/

open MeasureTheory

namespace Phi44.Proofs

private theorem exports_integral_map_castField {N N' : ℕ} (h : N = N')
    (μ : Measure (TorusField N)) (f : TorusField N' → ℂ) :
    (∫ x, f x ∂μ.map (castField h)) = ∫ x, f (castField h x) ∂μ := by
  subst N'
  exact MeasurableEmbedding.id.integral_map _

private theorem exports_transportFun_apply_cast {N N' : ℕ} (h : N = N')
    (f : TorusField N → ℂ) (x : TorusField N') :
    transportFun h f x = f (castField h.symm x) := by
  subst N'
  rfl

private theorem exports_transportEnergy_eq_castField {N N' : ℕ} (h : N = N')
    (H : TorusField N → ℝ) :
    transportEnergy h H = fun x => H (castField h.symm x) := by
  subst N'
  rfl

private theorem exports_condExpUp_spins_succ (C : ObservationChain)
    (j e : ℕ) (he : 0 + (j + 1) = e) (h : e ≤ C.M)
    (F : TorusField (C.side 0) → ℂ) (x : TorusField (C.extSide (e + 1))) :
    C.condExpUp 0 (j + 2) (by omega) F
        (castField (congrArg (fun k => C.extSide (k + 1)) he.symm) x) =
      ∫ y, C.condExpUp 0 (j + 1) (by omega) F
        (castField (congrArg C.extSide he.symm) y) ∂C.stepLaw e h x := by
  subst e
  rfl

private theorem exports_spinsTo_succ (C : ObservationChain) (j : ℕ) (h : j + 1 ≤ C.M)
    (F : TorusField (C.side 0) → ℂ) (x : TorusField (C.side (j + 1))) :
    C.spinsTo (j + 1) h F x =
      ∫ y, C.spinsTo j (by omega) F y ∂C.stepLaw (j + 1) h x := by
  unfold ObservationChain.spinsTo
  exact exports_condExpUp_spins_succ C j (j + 1) (Nat.zero_add _) h F x

/-- The recursive prediction and the reverse-chain conditional expectation agree at each level. -/
public theorem exports_predict_eq_spinsTo (b Q M : ℕ) [NeZero b] [NeZero Q]
    (mass g : ℝ) (F : TorusField (levelSide Q b M 0) → ℂ)
    (j : ℕ) (hj : j ≤ M) :
    predict b Q M mass g F j = (depthChain b Q M mass g).spinsTo j hj F := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext x
    rw [predict, dite_eq_left hj]
    let C := depthChain b Q M mass g
    have hc : j + 1 ≤ C.M := hj
    refine Eq.trans ?_ (exports_spinsTo_succ C j hc F x).symm
    unfold condExpStep
    change _ = ∫ y, C.spinsTo j (by omega) F y ∂
      (conditionalLaw C.b (C.stepEnergy j (Nat.lt_of_succ_le hc)) x).map
        (castField (C.side_step j (Nat.lt_of_succ_le hc)).symm)
    rw [exports_integral_map_castField]
    have henergy : C.stepEnergy j (Nat.lt_of_succ_le hc) = stepEnergy b Q M mass g j := by
      rw [stepEnergy_eq b Q M mass g j hj]
      exact (exports_transportEnergy_eq_castField (levelSide_succ Q b M j hj)
        (flowEnergy b Q M mass g j)).symm
    rw [henergy]
    simp_rw [exports_transportFun_apply_cast, ih (by omega : j ≤ M)]
    rfl

end Phi44.Proofs
