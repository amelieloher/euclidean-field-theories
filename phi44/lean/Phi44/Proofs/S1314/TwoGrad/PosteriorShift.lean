module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S1314.TwoGrad.BackwardNorm
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional
import Phi44.Proofs.S1314.TwoGrad.ShiftLaws

/-!
# Translating the iterated posterior

Translations of the block centers lift to the spin torus along
the chain. This permits applying Lemma 14.3(i) to the event and
the weight at a single chosen block center in Step 2.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.TwoGrad

private abbrev shift {L : ℕ} (a : TorusSite L) (φ : TorusField L) : TorusField L :=
  fun x => φ (x + a)

private theorem measurable_shift {L : ℕ} (a : TorusSite L) : Measurable (shift a) := by
  fun_prop

private theorem cast_shift {L L' : ℕ} (h : L = L') (a : TorusSite L) (φ : TorusField L) :
    castField h (shift a φ) = shift (castSite h a) (castField h φ) := by
  subst L'
  rfl

private theorem castSite_embed {L L' N : ℕ} (h : L = L') (s : ℕ) (a : TorusSite N) :
    castSite h (levelEmbed (N := L) s a) = levelEmbed (N := L') s a := by
  subst L'
  rfl

private theorem scaleSite_embed {L N : ℕ} [NeZero L] (b s : ℕ) (a : TorusSite N) :
    scaleSite b (levelEmbed (N := L) s a) = levelEmbed (N := b * L) (b * s) a := by
  funext i
  simp only [scaleSite, levelEmbed, ZMod.val_natCast]
  rw [Nat.mul_comm (_ % L), ← Nat.mul_mod_mul_left, ZMod.natCast_mod, Nat.mul_assoc]

/-- At each step the posterior commutes with the lifted translation. -/
public theorem backward_stepLaw_shift (C : ObservationChain)
    (hH : ∀ j ≤ C.M, IsLatticeSymmetric (C.H j))
    (e : ℕ) (he : e ≤ C.M) (a : TorusSite (C.extSide (e + 1))) :
    let a' : TorusSite (C.extSide e) :=
      match e, he, a with
      | 0, _, a => a
      | n + 1, h, a => castSite (C.side_step n (by omega)).symm (scaleSite C.b a)
    ∀ φ, (C.stepLaw e he φ).map (fun ψ x => ψ (x + a')) =
      C.stepLaw e he (fun ψ => φ (ψ + a)) := by
  cases e with
  | zero =>
    exact spinConditionalLaw_map_shift C.mass C.g a
  | succ n =>
    intro a' φ
    change TorusSite (C.side (n + 1)) at a
    change TorusField (C.side (n + 1)) at φ
    let eq := C.side_step n (by omega)
    have hS : IsLatticeSymmetric (C.stepEnergy n (by omega)) := by
      have hh {P Q : ℕ} (h : P = Q) {V : TorusField P → ℝ} (hV : IsLatticeSymmetric V) :
          IsLatticeSymmetric (fun φ => V (castField h.symm φ)) := by subst Q; exact hV
      exact hh eq (hH n (by omega))
    have hL := conditionalLaw_map_shift (C.stepEnergy n (by omega)) hS a φ
    have hm : Measurable (castField eq.symm) := by
      have h {P Q : ℕ} (h : P = Q) : Measurable (castField h : TorusField P → TorusField Q) := by
        subst Q
        exact measurable_id
      exact h _
    let a'' : TorusSite (C.side n) := castSite eq.symm (scaleSite C.b a)
    change ((conditionalLaw C.b (C.stepEnergy n (by omega)) φ).map (castField eq.symm)).map (shift a'') =
      (conditionalLaw C.b (C.stepEnergy n (by omega)) (shift a φ)).map (castField eq.symm)
    rw [← hL, Measure.map_map (measurable_shift a'') hm,
      Measure.map_map hm (measurable_shift (scaleSite C.b a))]
    congr 1
    exact funext fun ψ => (cast_shift eq.symm (scaleSite C.b a) ψ).symm

private theorem bind_map_of_commute {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (K : X → Measure Y) (F : X → X) (G : Y → Y)
    (hK : Measurable K) (hF : Measurable F) (hG : Measurable G)
    (he : ∀ x, (K x).map G = K (F x)) :
    (μ.bind K).map G = (μ.map F).bind K := by
  ext s hs
  rw [Measure.map_apply hG hs, Measure.bind_apply (hG hs) hK.aemeasurable,
    Measure.bind_apply hs hK.aemeasurable]
  have hR : (∫⁻ x, K x s ∂μ.map F) = ∫⁻ x, K (F x) s ∂μ :=
    lintegral_map (show Measurable (fun x => K x s) from (Measure.measurable_coe hs).comp hK) hF
  rw [hR]
  refine lintegral_congr fun x => ?_
  rw [← Measure.map_apply hG hs, he]

/-- A chain of compatible translations commutes with the
composed backward law. -/
public theorem backwardLaw_shift (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (he : e + d ≤ M + 1) :
    let C := depthChain b Q M mass g
    ∀ (a : ∀ n, TorusSite (C.extSide n)),
      (∀ n (_hn : e ≤ n) (hn' : n < e + d) (φ : TorusField (C.extSide (n + 1))),
        (C.stepLaw n (by change n ≤ M; omega) φ).map (fun ψ x => ψ (x + a n)) =
          C.stepLaw n (by change n ≤ M; omega) (fun ψ => φ (ψ + a (n + 1)))) →
      ∀ φ, (C.stepLawUp e d he φ).map (fun ψ x => ψ (x + a e)) =
        C.stepLawUp e d he (fun ψ => φ (ψ + a (e + d))) := by
  intro C a ha
  induction d with
  | zero =>
    intro φ
    change (Measure.dirac φ).map (shift (a e)) = Measure.dirac (shift (a e) φ)
    exact Measure.map_dirac' (measurable_shift (a e)) _
  | succ d ih =>
    intro φ
    have hd : e + d ≤ M := by omega
    let hprev : e + d ≤ C.M + 1 := by change e + d ≤ M + 1; omega
    obtain ⟨hm, _, _⟩ := backwardLaw_marginal hD hCons b Q M mass g hg e d hprev
    have hi (y : TorusField (C.extSide (e + d))) :
        (C.stepLawUp e d hprev y).map (shift (a e)) = C.stepLawUp e d hprev (shift (a (e + d)) y) :=
      ih (by omega) (fun n hn hn' y => ha n hn (by omega) y) y
    change ((C.stepLaw (e + d) hd φ).bind (C.stepLawUp e d hprev)).map (shift (a e)) =
      (C.stepLaw (e + d) hd (shift (a (e + d + 1)) φ)).bind (C.stepLawUp e d hprev)
    rw [bind_map_of_commute _ _ _ _ hm (measurable_shift _) (measurable_shift _) hi, ha (e + d) (by omega) (by omega)]

/-- The posterior of the spins given a translated coarse field is
the translate by the embedded coarse site of the original
posterior. -/
public theorem spinsLawGiven_shift (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (j : ℕ) (hj : j ≤ M) :
    let C := depthChain b Q M mass g
    (∀ n ≤ M, IsLatticeSymmetric (C.H n)) →
    ∀ (a : TorusSite (C.side j)) (φ : TorusField (C.side j)),
      (C.spinsLawGiven j hj φ).map (fun ψ x => ψ (x + levelEmbed (b ^ j) a)) =
        C.spinsLawGiven j hj (fun y => φ (y + a)) := by
  intro C hH a φ
  let a' (n : ℕ) : TorusSite (C.extSide n) := levelEmbed (b ^ (j - (n - 1))) a
  have ha (n : ℕ) (_hn : 0 ≤ n) (hn' : n < 0 + (j + 1))
      (ψ : TorusField (C.extSide (n + 1))) :
      (C.stepLaw n (by change n ≤ M; omega) ψ).map (shift (a' n)) =
        C.stepLaw n (by change n ≤ M; omega) (shift (a' (n + 1)) ψ) := by
    have hb := backward_stepLaw_shift C hH n (by change n ≤ M; omega) (a' (n + 1)) ψ
    cases n with
    | zero => exact hb
    | succ n =>
      let eq : C.side n = b * C.side (n + 1) := C.side_step n (by change n < M; omega)
      have he : a' (n + 1) = castSite eq.symm (scaleSite b (a' (n + 2))) := by
        change levelEmbed (N := C.side n) (b ^ (j - n)) a =
          castSite eq.symm (scaleSite b (levelEmbed (N := C.side (n + 1)) (b ^ (j - (n + 1))) a))
        rw [scaleSite_embed, castSite_embed]
        have hi : j - n = j - (n + 1) + 1 := by omega
        rw [hi, pow_succ, Nat.mul_comm b]
      rw [he]
      exact hb
  have he : a' (0 + (j + 1)) = castSite (C.extSide_spins j).symm a := by
    have h (n : ℕ) [NeZero n] (a : TorusSite n) : levelEmbed (N := n) 1 a = a := by
      funext i
      simp [levelEmbed]
    have hel : b ^ (j - ((0 + (j + 1)) - 1)) = 1 := by
      rw [show j - ((0 + (j + 1)) - 1) = 0 by omega, pow_zero]
    change levelEmbed (b ^ (j - ((0 + (j + 1)) - 1))) a = _
    rw [hel, ← castSite_embed, h]
  have h := backwardLaw_shift hD hCons b Q M mass g hg 0 (j + 1) (by omega)
    a' ha (castField (C.extSide_spins j).symm φ)
  change (C.stepLawUp 0 (j + 1) _ _).map (shift (levelEmbed (b ^ j) a)) =
    C.stepLawUp 0 (j + 1) _ (castField (C.extSide_spins j).symm (shift a φ))
  rw [cast_shift, ← he]
  exact h

end Phi44.Proofs.TwoGrad
