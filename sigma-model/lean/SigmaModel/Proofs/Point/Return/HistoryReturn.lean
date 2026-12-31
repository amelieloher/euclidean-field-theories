module

public import SigmaModel.Proofs.Point.Return.Dual
public import SigmaModel.Proofs.Point.Return.Error
public import SigmaModel.Proofs.Point.Return.LiftData
public import SigmaModel.Proofs.Point.Telescope.Proof
public import SigmaModel.Proofs.Point.Weak.Weak
public import SigmaModel.Proofs.Cost.LabelTwo.Averages
public import SigmaModel.Proofs.Loc.Reflection.Density
public import SigmaModel.Proofs.Loc.History.Marginals

/-! # From the lifted weak identity to the return norm (L7559–L7594). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.PointReturn

open FormCalc

variable {n L J i : ℕ} [NeZero L] {t : ℕ → ℕ} [∀ k, NeZero (t k)]
local notation "X" => rectChain t t
local notation "Ω" => Config (Site (t 0) (t 0)) n
local notation "Ξ" => TorusChain.LocHistory (rectChain t t) J n

/-- Use the same literal forward average for both the input divergence and the lift error. -/
theorem historyReturn (hn : 3 ≤ n) (ht : 3 ≤ t 0) {β p : ℝ}
    (hβ : 0 < β) (hp : 2 < p) (g : ℕ → StepGrid) (Agrid : ℕ → ℝ) (b : ℕ → ℝ)
    (hi : i ≤ J) (hc : (X).IsCompatible g J) (hr : ∀ k < J, (g k).IsRegular Agrid ∧ 0 < b k)
    (D : ℕ → LiftStepData n L) (hs : ∀ k < i, LiftSmoothKernel ((D k).kernel X k))
    (A : Ξ → LiftLabel ((X).Grp i) n → ℝ) (f : Ξ → ℝ)
    (hA : (X).IsLocFuture i A) (hf : (X).IsLocFuture i f)
    (hAL : MemLp A 2 ((X).locHistoryLaw g b β J))
    (hfL : MemLp f 2 ((X).locHistoryLaw g b β J))
    (hw : ∀ᵐ h ∂(X).locHistoryLaw g b β J, SpinWeakDivergence (pointInputLaw X g b β i h)
        (fun q x => liftGenerator (A (Function.update h ⟨i, by omega⟩ q)) x (q x))
        (fun q => f (Function.update h ⟨i, by omega⟩ q)))
    (Q : Finset (Site (t 0) (t 0))) (Kerr Kproj : ℝ)
    (hKerr : 0 ≤ Kerr) (hKproj : 0 ≤ Kproj)
    (hE : let E := (X).pointLiftErrors g b β D i hi A
      Measurable E ∧ MemLp E (ENNReal.ofReal p) ((X).locHistoryLaw g b β J) ∧
        eLpNorm E (ENNReal.ofReal p) ((X).locHistoryLaw g b β J) ≤ ENNReal.ofReal Kerr)
    (hV : let V := (X).pointLifted g b (fun h => (X).pointLiftedArray D h 0 i (Nat.zero_le _)) A
      Measurable V ∧ MemLp V 2 (torusLaw β (t 0) (t 0) n) ∧
        (∀ q x, x ∉ Q → V q x = 0) ∧
        eLpNorm (pointProjectionNorm β Q (fun q => oneArr fun x k => V q x k))
          (ENNReal.ofReal p) (torusLaw β (t 0) (t 0) n) ≤ ENNReal.ofReal Kproj) :
    ∀ s > 0,
      eLpNorm (pointDual β s Q (fun q => (WithLp.toLp 2 fun _ : Unit =>
        ((X).liftHat g b f q : ℂ) : EuclideanSpace ℂ Unit))) (ENNReal.ofReal p)
        (torusLaw β (t 0) (t 0) n) ≤ ENNReal.ofReal (β.sqrt / s * Kproj + Kerr) := by
  let μ := torusLaw β (t 0) (t 0) n
  let ν := (X).locHistoryLaw (n := n) g b β J
  let E := (X).pointLiftErrors g b β D i hi A
  let V := (X).pointLifted g b (fun h => (X).pointLiftedArray D h 0 i (Nat.zero_le _)) A
  have : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β _ _
  have hν₀ := LocReflectionProof.rectangular_marginal_zero (n := n) t t g b β (by omega)
  have : IsProbabilityMeasure ((X).locHistoryLaw (n := n) g b β J) :=
    (LocHistoryMarginals.proof n hn g Agrid b β J X hc hr).1
  have hEmem : MemLp E 2 ν := hE.2.1.mono_exponent
    (by exact_mod_cast ENNReal.ofReal_le_ofReal hp.le)
  have hEf := Tools.liftHat_memLp X g b Agrid (by omega) β hr p (by linarith) E hE.2.1
  have hff := Tools.liftHat_memLp X g b Agrid (by omega) β hr 2 (by norm_num) f (by simpa using hfL)
  rw [hν₀] at hEf hff
  have he₂ := hEf.1.mono_exponent (by exact_mod_cast ENNReal.ofReal_le_ofReal hp.le)
  have hmE := CostLabelTwo.liftHat_measurable Agrid (by omega) β hr hE.1
  have hmf := CostLabelTwo.liftHat_measurable Agrid (by omega) β hr hf.1
  have hglobal := PointAdjointTelescope.proof n L hn t ht g Agrid b β hβ J i hi hc hr
    D A f (fun k hk => kernel_cOne (hs k hk)) hA hf hAL hfL hEmem hw
  have hweak := PointWeak.proof n (t 0) hn ht β hβ Q
    ((X).liftHat g b f) ((X).liftHat g b E) V hmf hmE hV.1
    (by simpa using hff.1) he₂ hV.2.1 hV.2.2.1 hglobal
  have herr := (PointReturnError.proof n (t 0) hn ht β p hβ hp.le Q
    ((X).liftHat g b E) hmE hEf.1).trans (hEf.2.trans hE.2.2)
  intro s hs'
  refine (PointReturnDual.proof n (t 0) hn ht β p s hβ hp hs' Q
    ((X).liftHat g b f) ((X).liftHat g b E) V hmf hmE hV.1
    (by simpa using hff.1) he₂ hV.2.1 hweak).trans ?_
  rw [ENNReal.ofReal_add (by positivity) hKerr, ENNReal.ofReal_mul (by positivity : 0 ≤ β.sqrt/s)]
  exact add_le_add (mul_le_mul_right hV.2.2.2 _) herr

end SigmaModel.PointReturn
