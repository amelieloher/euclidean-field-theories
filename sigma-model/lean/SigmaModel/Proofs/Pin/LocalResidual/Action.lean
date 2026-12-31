module

public import SigmaModel.Proofs.Pin.LocalResidual.Algebra
public import SigmaModel.Proofs.Lift.Growth.Action
public import SigmaModel.Proofs.Lift.ErrorApprox.Smooth

/-! The conditional action score and its polynomial bound from L4553 and L4563. -/

public section

open scoped Matrix Topology
namespace SigmaModel.PinLocalResidual

open Bg LiftGrowth

theorem conditional_basis_eq {n : ℕ} (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (β : ℝ) (i : ℕ) (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (a : LiftLabel (X.Grp i) n) :
    liftBasisDeriv a (X.pinConditionalAction g b β i V) q =
      liftBasisDeriv a (fun r => X.liftReverseAction g b β i r V) q := by
  apply LiftGluingTools.basisDeriv_congr a a q q _ _ (X.locAction g b β (i+1) V)
  exact Filter.Eventually.of_forall fun t => by
    unfold TorusChain.pinConditionalAction TorusChain.liftReverseAction
    ring

theorem conditional_div_eq {n : ℕ} (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (β : ℝ) (i : ℕ) (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (C : Config (X.Grp i) n → Matrix (LiftLabel (X.Grp i) n) (LiftLabel (X.Grp i) n) ℝ) :
    pinDiv (X.pinConditionalAction g b β i V) C q =
      pinDiv (fun r => X.liftReverseAction g b β i r V) C q := by
  funext a
  simp only [pinDiv, liftDiv, conditional_basis_eq]

theorem conditional_action_bounds (n : ℕ) (hn : 3 ≤ n) (A : ℕ → ℝ) (Q : ℝ) (hQ : 1 ≤ Q) :
    ∃ K : ℝ, ∃ E : ℕ, 0 < K ∧ ∀ (X : TorusChain) (g : ℕ → StepGrid)
      (b : ℕ → ℝ) (β : ℝ) (J : ℕ), X.IsCompatible g J → b 0 = β →
      (∀ i ≤ J, 1 ≤ b i) → (∀ i < J, (g i).IsRegular A ∧ b i ≤ Q*b (i+1)) →
      ∀ i < J, b (i+1) ≤ 2*b i →
        PinSmooth (fun q : Config (X.Grp i ⊕ X.Grp (i+1)) n =>
          X.liftReverseAction g b β i (q ∘ Sum.inl) (q ∘ Sum.inr)) ∧
        ∀ (a : LiftLabel (X.Grp i) n) q V,
          |liftBasisDeriv a (X.pinConditionalAction g b β i V) q| ≤ K*b i^E := by
  classical
  obtain ⟨Ca,hCa,ha⟩ := LocActionDerivative.proof n hn A Q hQ 1 (by decide)
  obtain ⟨E,Cb,hCb,hb⟩ := LocBlockDerivative.proof n hn A 1 (by decide)
  let K := 2*Ca+Cb
  let R := max E 1
  refine ⟨3*K,R,by positivity,?_⟩
  intro X g b β J hcompat hbzero hb1 hsteps i hi hratio
  have hbpos : 0 < b i := zero_lt_one.trans_le (hb1 i hi.le)
  have hK : 0 ≤ K := by positivity
  have hM : 0 ≤ K*b i^R := by positivity
  obtain ⟨F,hF,htrace,hword⟩ := reverseAction_extension hn X g b β A i 1
    (fun k hk => ⟨(hsteps k (hk.trans_lt hi)).1,
      zero_lt_one.trans_le (hb1 k (hk.trans hi.le))⟩) (hcompat i hi) hM
    (fun j hj w hw hw' hunit q => by
      have hlen : w.length = 1 := by omega
      have hj' : j ≤ J := by rcases hj with rfl | rfl <;> omega
      have hh := (ha g X b β J hcompat hbzero hb1 hsteps j hj' w hlen hunit).2 q |>.2
      rw [pow_one] at hh
      refine hh.trans ?_
      have hbj : b j ≤ 2*b i := by
        rcases hj with rfl | rfl
        · linarith
        · exact hratio
      have hpow : b i ≤ b i^R := by
        simpa only [pow_one] using pow_le_pow_right₀ (hb1 i hi.le) (le_max_right E 1)
      calc
        _ ≤ Ca*(2*b i) := mul_le_mul_of_nonneg_left hbj hCa.le
        _ ≤ K*b i^R := by
          dsimp [K]
          nlinarith [mul_le_mul_of_nonneg_left hpow hCa.le,
            show 0 ≤ Cb*b i^R by positivity])
    (fun w hw hw' hunit q => by
      have hlen : w.length = 1 := by omega
      refine (hb (g i) (b i) (hsteps i hi).1 (hb1 i hi.le) w hlen hunit q).trans ?_
      exact mul_le_mul (by dsimp [K]; linarith)
        (pow_le_pow_right₀ (hb1 i hi.le) (le_max_left E 1)) (by positivity) (by positivity))
  refine ⟨⟨F,hF,htrace⟩,fun a q V => ?_⟩
  rw [conditional_basis_eq, basisDeriv_left_joint]
  let w : LocWord (X.Grp i ⊕ X.Grp (i+1)) n := [(Sum.inl a.1,planeGenerator a.2)]
  have hunit : w.IsUnit := by simpa [w,LocWord.IsUnit] using plane_unit a.2
  change |locWordDeriv w _ (Sum.elim q V)| ≤ _
  have he : (fun r : Config (X.Grp i ⊕ X.Grp (i+1)) n =>
      X.liftReverseAction g b β i (r ∘ Sum.inl) (r ∘ Sum.inr)) =
      fun r => F (ambientConfig r) := funext fun r => (htrace r).symm
  rw [he, word_trace w hunit _ hF]
  exact (hword w (by simp [w]) (by simp [w]) hunit _).trans_eq (by ring)

end SigmaModel.PinLocalResidual
