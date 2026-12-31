module

public import Phi44.Proofs.S12.Average.RowPropagation
public import Phi44.Statements.S12.ChainRule
import Phi44.Proofs.S12.Average.ChainRows
import Phi44.Proofs.S1314.TwoGrad.Tower

/-!
# The gradient rows of the iterated spin posterior

The row evolution is identified with the chain rule in
Step 3 (paper line 4252).
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.Average

/-- The observable at the extended levels, starting from the spins. -/
@[expose] public noncomputable def predictedRow (Ch : ObservationChain)
    (F : TorusField (Ch.extSide 0) → ℂ) :
    ∀ e ≤ Ch.M + 1, TorusField (Ch.extSide e) → ℂ
  | 0, _ => F
  | n + 1, h => Ch.spinsTo n (by omega) F

/-- The next prediction is the one-step posterior of the current
prediction. -/
public theorem predictedRow_succ (Ch : ObservationChain) (F : TorusField (Ch.extSide 0) → ℂ)
    (e : ℕ) (he : e ≤ Ch.M) :
    predictedRow Ch F (e + 1) (by omega) =
      Ch.condExpUp e 1 (by omega) (predictedRow Ch F e (by omega)) := by
  cases e with
  | zero => rfl
  | succ n => exact TwoGrad.spinsTo_split Ch n 0 (by omega) F

/-- The row of the first derivative, propagated from the spin Hessian. -/
@[expose] public noncomputable def predictedGradient (Ch : ObservationChain)
    (T : ∀ e, rowSpace Ch e →+ rowSpace Ch (e + 1)) (U : rowSpace Ch 0)
    (e : ℕ) : rowSpace Ch e :=
  propagate (fun n => rowSpace Ch n) T 0 e (Nat.zero_le e) U

public theorem predictedGradient_zero (Ch : ObservationChain)
    (T : ∀ e, rowSpace Ch e →+ rowSpace Ch (e + 1)) (U : rowSpace Ch 0) :
    predictedGradient Ch T U 0 = U := by
  have hh : propagate (fun n => rowSpace Ch n) T 0 0 le_rfl = AddMonoidHom.id _ :=
    Nat.leRecOn_self _
  rw [predictedGradient, hh]
  rfl

/-- The propagated gradients satisfy the same one-step recursion as the
predictions. -/
public theorem predictedGradient_succ (Ch : ObservationChain)
    (T : ∀ e, rowSpace Ch e →+ rowSpace Ch (e + 1)) (U : rowSpace Ch 0) (e : ℕ) :
    predictedGradient Ch T U (e + 1) = T e (predictedGradient Ch T U e) := by
  have hh : propagate (fun n => rowSpace Ch n) T 0 (e + 1) (Nat.zero_le _) =
      (T e).comp (propagate (fun n => rowSpace Ch n) T 0 e (Nat.zero_le _)) := Nat.leRecOn_succ _ _
  rw [predictedGradient, hh]
  rfl

private theorem gradient_cast (Ch : ObservationChain) {e n : ℕ} (h : e = n)
    (G : rowSpace Ch e) (U : rowSpace Ch n)
    (hG : ∀ s y, G.1 s y = U.1 (castField (congrArg Ch.extSide h) s)
      (castSite (congrArg Ch.extSide h) y)) :
    ∀ s y, G.1 (castField (congrArg Ch.extSide h.symm) s)
      (castSite (congrArg Ch.extSide h.symm) y) = U.1 s y := by
  subst n
  exact hG

/-- Specializing the chain rule to a propagated row identifies that row
with the weak gradient and with every classical partial of the prediction. -/
public theorem predictedGradient_identification (hRule : ConditionalChainRule.Stmt) :
    TunedSetup.Eventually fun D => ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M →
      let Ch := depthChain D.b D.Q M (T.lam M) g
      ∀ J : Ch.LinkFamily, Ch.IsLinkFamily J →
      ∀ (P : ∀ e, rowSpace Ch e →+ rowSpace Ch (e + 1)),
      (∀ e (he : e ≤ M) F s y, (P e F).1 s y =
        Ch.linkStepExt J e he (fun z (_ : Unit) u => F.1 z u) s () y) →
      ∀ (F : TorusField (Ch.extSide 0) → ℂ) (U : rowSpace Ch 0), IsWeakGrad (Ch.extLaw 0) F U.1 →
      ∀ n (hn : n ≤ M),
      let f := predictedRow Ch F (n + 1) (Nat.succ_le_succ (show n ≤ Ch.M from hn))
      let G := predictedGradient Ch P U (n + 1)
      IsWeakGrad (Ch.extLaw (n + 1)) f G.1 ∧ ∀ s y, partialAt f y s = G.1 s y := by
  refine hRule.mono ?_
  intro κ h
  filter_upwards [h] with b h
  intro hb ho
  filter_upwards [h hb ho] with θ h
  intro Q hQ hr
  filter_upwards [h Q hQ hr] with C h
  filter_upwards [h] with K h
  filter_upwards [h] with g h
  intro T M hM Ch J hJ P hP F U hF n hn f G
  have hA := h T M hM J hJ 0 n (by omega) F U.1 hF
  have hChain := conditioned_row_gradient Ch J n hn () (fun z (_ : Unit) => F z)
    (fun z (_ : Unit) u => U.1 z u) (by change 0 + (n + 1) ≤ M + 1; omega) hA.2.1 hA.2.2
  have hEq (s : TorusField (Ch.side n)) (y : TorusSite (Ch.side n)) :
      Ch.linkUp J 0 (n + 1) (by change 0 + (n + 1) ≤ M + 1; omega) (fun z (_ : Unit) u => U.1 z u)
        (castField (Ch.extSide_spins n).symm s) () (castSite (Ch.extSide_spins n).symm y) = G.1 s y := by
    let h := Nat.zero_add (n + 1)
    have h' (s : TorusField (Ch.extSide (0 + (n + 1)))) (y : TorusSite (Ch.extSide (0 + (n + 1)))) :
        (predictedGradient Ch P U (0 + (n + 1))).1 s y =
          G.1 (castField (congrArg Ch.extSide h) s) (castSite (congrArg Ch.extSide h) y) := by
      have hh {a b : ℕ} (h : a = b) (s : TorusField (Ch.extSide a)) (y : TorusSite (Ch.extSide a)) :
          (predictedGradient Ch P U a).1 s y =
            (predictedGradient Ch P U b).1 (castField (congrArg Ch.extSide h) s)
              (castSite (congrArg Ch.extSide h) y) := by subst b; rfl
      exact hh h s y
    exact (row_propagate_eq Ch J P hP 0 (n + 1) (by change 0 + (n + 1) ≤ M + 1; omega) U _ _).symm.trans
      (gradient_cast Ch h _ G h' s y)
  constructor
  · have hh := hChain.1
    simp_rw [hEq] at hh
    exact hh
  · intro s y
    exact (hChain.2 s y).trans (hEq s y)

end Phi44.Proofs.Average
