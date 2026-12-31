module

public import SigmaModel.Proofs.Del.DiskChange.Bias
import SigmaModel.Proofs.Compact.Quartic.Quadratic

/-!
# Assembly of p.del.disk
The compact energies of a valid chain are regular with constants of the rules alone.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open MeasureTheory
open scoped ENNReal ContDiff

namespace SigmaModel.DelDiskChange

theorem zero_regular {R n : ℕ} [NeZero R] (τ : ℝ) :
    IsRegularEnergy τ 1 1 (fun _ : Config (Site R R) n => (0:ℝ)) := by
  have h0 : normalizedExtension (fun _ : Config (Site R R) n => (0:ℝ)) = 0 := by
    funext v; unfold normalizedExtension; split <;> rfl
  have hj : ∀ (q : Config (Site R R) n) {m : ℕ} (I : Fin m → Site R R) (v : Fin m → Amb n),
      jet (fun _ : Config (Site R R) n => (0:ℝ)) q I v = 0 := by
    intro q m I v
    unfold jet
    rw [h0,show (0 : (Site R R → Amb n) → ℝ) = fun _ => 0 from rfl,iteratedFDeriv_fun_zero]
    rfl
  refine ⟨?_,fun _ _ _ => rfl,?_,?_⟩
  · rw [h0]; exact contDiffOn_const
  · intro q _ m _ _ I v _
    rw [hj,abs_zero]; positivity
  · intro q _ q' _ m _ _ I v _ j s _
    rw [hj,hj,sub_zero,abs_zero]; positivity

theorem step_regular_energy (n : ℕ) {B csp M₄ M' : ℝ} (hB : 0 < B) (hcsp : 0 < csp)
    (hM : 0 < M₄) (hM' : 0 < M') :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ (R : ℕ) [NeZero R] (τ c b p : ℝ) (M : ℕ → ℝ)
      (U : Config (Site R R) n → ℝ) (K : Matrix (Site R R) (Site R R) ℝ), M 4 = M₄ →
      Pred.StepRegular τ csp b M M' p U K → IsQuadratic c B csp K →
      IsRegularEnergy τ C a U := by
  obtain ⟨B₁,a₁,hB₁,ha₁,hreg⟩ := CompactQuartic.remainder_regular n one_pos one_pos hB hcsp
  refine ⟨M₄+M'+B₁,min csp a₁,by positivity,lt_min hcsp ha₁,?_⟩
  intro R _ τ c b p M U K hM4 hU hK
  obtain ⟨u1,u2,-,u3⟩ := hU
  have h0 := hreg R τ _ K (zero_regular (R := R) (n := n) τ) hK.2.2.2
  have hz : normalizedExtension (fun _ : Config (Site R R) n => (0:ℝ)) = 0 := by
    funext v; unfold normalizedExtension; split <;> rfl
  have hj : ∀ q ∈ chart τ, ∀ {m : ℕ} (I : Fin m → Site R R) (v : Fin m → Amb n),
      jet U q I v = jet (remainder K U) q I v -
        jet (remainder K (fun _ : Config (Site R R) n => (0:ℝ))) q I v := by
    intro q hq m I v
    have e1 := CompactQuartic.remainder_jet_sub (zero_regular (R := R) (n := n) τ) K hq I v
    have e2 : jet (fun _ : Config (Site R R) n => (0:ℝ)) q I v = 0 := by
      unfold jet
      rw [hz,show (0 : (Site R R → Amb n) → ℝ) = fun _ => 0 from rfl,iteratedFDeriv_fun_zero]
      rfl
    have e3 : jet (remainder K U) q I v = jet U q I v - jet (spinQuadratic K) q I v := by
      unfold jet
      rw [CompactQuartic.remainder_extension, iteratedFDeriv_sub_apply
        ((CompactQuartic.smooth_at_config u1 hq).of_le (by simp))
        ((CompactQuartic.smooth_at_config (CompactQuartic.quadratic_smooth K) hq).of_le
          (by simp))]
      rfl
    rw [e1,e2,e3]; ring
  have hexp : ∀ x : ℕ, Real.exp (-csp*x) ≤ Real.exp (-min csp a₁*x) ∧
      Real.exp (-a₁*x) ≤ Real.exp (-min csp a₁*x) := by
    intro x
    have hx : (0:ℝ) ≤ x := Nat.cast_nonneg x
    constructor <;> refine Real.exp_le_exp.2 ?_
    · nlinarith [min_le_left csp a₁]
    · nlinarith [min_le_right csp a₁]
  refine ⟨u1,u2,?_,?_⟩
  · intro q hq m hm hm4 I v hv
    rw [hj q hq]
    have h1 := (u3 m hm (by omega) I v hv q hq).1
    rw [max_eq_left hm4,hM4] at h1
    have h2 := h0.2.2.1 q hq m hm hm4 I v hv
    obtain ⟨e1,e2⟩ := hexp (diameter I)
    have h3 := abs_sub (jet (remainder K U) q I v)
      (jet (remainder K (fun _ : Config (Site R R) n => (0:ℝ))) q I v)
    have h4 := Real.exp_pos (-min csp a₁*(diameter I : ℕ))
    nlinarith [mul_le_mul_of_nonneg_left e1 hM.le,mul_le_mul_of_nonneg_left e2 hB₁.le,
      mul_pos hM' h4]
  · intro q hq q' hq' m hm hm3 I v hv j s hs
    rw [hj q hq,hj q' hq']
    have h1 := (u3 m hm (by omega) I v hv q hq).2 q' hq' j s hs
    rw [ite_eq_left (by omega : m < 8)] at h1
    have h2 := h0.2.2.2 q hq q' hq' m hm hm3 I v hv j s hs
    obtain ⟨e1,e2⟩ := hexp s
    have h3 := abs_sub (jet (remainder K U) q I v-jet (remainder K U) q' I v)
      (jet (remainder K (fun _ : Config (Site R R) n => (0:ℝ))) q I v-
        jet (remainder K (fun _ : Config (Site R R) n => (0:ℝ))) q' I v)
    have h4 := Real.exp_pos (-min csp a₁*(s:ℕ))
    rw [show ∀ a b c d : ℝ, a-b-(c-d) = a-c-(b-d) by intros; ring]
    nlinarith [mul_le_mul_of_nonneg_left e1 hM'.le,mul_le_mul_of_nonneg_left e2 hB₁.le,
      mul_pos hM h4]

variable {L : ℕ}

/-- The energies of all nonterminal levels, uniformly in the thermodynamic parameters. -/
theorem chain_regular (r : Rules 3 L) (hr : r.Valid) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ (H β : ℝ) (R : ℕ) (hs : (r.schedule H β R).Valid)
      (D : Chain (r.schedule H β R) hs), r.ChainValid D → ∀ l : Fin (r.schedule H β R).J,
      letI := (r.schedule H β R).levelNeZero hs false l.castSucc
      IsRegularEnergy r.t.τ C a ((D.laws false).U l.castSucc) := by
  have hr' := hr
  obtain ⟨-,-,-,-,-,-,-,hcsp,-,-,-,-,-,hM,hM',-,-,-,-,-,-,hB,-⟩ := hr'
  obtain ⟨C,a,hC,ha,h⟩ := step_regular_energy 3 (B := r.B) (csp := r.csp) (M₄ := r.M 4)
    (M' := r.M') hB hcsp (hM 4) hM'
  refine ⟨C,a,hC,ha,fun H β R hs D hD l => ?_⟩
  let _ := (r.schedule H β R).levelNeZero hs false l.castSucc
  exact h _ _ r.c (D.b l.val) r.power r.M _ _ rfl ((hD.2.1 l.castSucc).1 false).1
    (hD.2.2.1 false l).2.1

end SigmaModel.DelDiskChange
