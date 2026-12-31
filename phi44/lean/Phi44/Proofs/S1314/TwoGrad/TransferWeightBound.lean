module

public import Phi44.Statements.S12.TransferOfGradients
public import Phi44.Statements.S12.ChainRule
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Weighted gradients of the intermediate conditional mean

At the intermediate level in line 5264, (e.chain) identifies
the derivative with the vector in the weighted (T2) estimate.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.TwoGrad

private theorem levelEmbed_one {L : ℕ} [NeZero L] (x : TorusSite L) :
    levelEmbed (N := L) 1 x = x := by
  funext j
  simp [levelEmbed]

private theorem grad_cast_level (C : ObservationChain) {e e' : ℕ} (h : e = e')
    (F : TorusField (C.extSide e) → ℂ) (φ : TorusField (C.extSide e')) (x : TorusSite (C.extSide e')) :
    classicalGrad (fun ψ => F (castField (congrArg C.extSide h.symm) ψ)) φ x =
      classicalGrad F (castField (congrArg C.extSide h.symm) φ) (castSite (congrArg C.extSide h.symm) x) := by
  subst e'
  rfl

private theorem extEll_zero_plus (C : ObservationChain) (i : ℕ) :
    C.extEll (0 + (i + 1)) = (C.b : ℝ)^i := by rw [Nat.zero_add]; rfl

/-- Apply weighted (T2) to the spin gradient and transport it
to the native field type at level (i). The weight may vary on
the longer length used in the rare-event estimate. -/
public theorem weighted_spin_grad (hT : TransferOfGradients.Stmt) (hChain : ConditionalChainRule.Stmt) :
    TunedSetup.Eventually fun D => ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M →
      let Ch := depthChain D.b D.Q M (T.lam M) g
      ∀ J : Ch.LinkFamily, Ch.IsLinkFamily J →
      ∀ (i : ℕ) (hi : i ≤ M) (w : TorusSite (D.side M) → ℝ),
        (∀ x, 0 < w x) →
        (∀ x y, |Real.log (w x) - Real.log (w y)| ≤ c * torusDist x y / D.ell i) →
        ∀ (F : TorusField (D.side M) → ℂ) (GF : TorusField (D.side M) → TorusSite (D.side M) → ℂ),
          IsWeakGrad (T.gibbs M) F GF →
        ∀ φ : TorusField (D.levSide M i),
          (∑ x, ‖(w (levelEmbed (D.b ^ i) x) : ℂ) * classicalGrad (Ch.spinsTo i hi F) φ x‖ₑ ^ 2) ≤
            ENNReal.ofReal (C * D.ell i ^ 2) *
              Ch.condSqUp 0 (i + 1) (by change 0 + (i + 1) ≤ M + 1; omega)
                (fun ψ => ∑ x, ‖(w x : ℂ) * GF ψ x‖ₑ ^ 2) (castField (Ch.extSide_spins i).symm φ) := by
  refine MobilityAux.tunedEventually_mono ?_ (MobilityAux.tunedEventually_and hT hChain)
  intro D hData
  obtain ⟨⟨c,hc,C,hC,hT⟩,hChain⟩ := hData
  refine ⟨c,hc,C,hC,?_⟩
  filter_upwards [hT,hChain] with g hTg hCg
  intro T M hM Ch J hJ i hi w hw hwlog F GF hGF φ
  let hi' : 0 + (i + 1) ≤ M + 1 := by omega
  have hwlog' (_ : Unit) (x y : TorusSite (D.side M)) :
      |Real.log (w x) - Real.log (w y)| ≤ c * torusDist x y / Ch.extEll (0 + (i + 1)) := by
    rw [extEll_zero_plus]
    exact hwlog x y
  let w' (_ : Unit) := w
  let A (ψ : TorusField (D.side M)) (_ : Unit) (x : TorusSite (D.side M)) := GF ψ x
  have ht := (hTg T M hM J hJ 0 i hi').2.1 Unit w' (fun _ x => hw x) hwlog' A
    (fun _ x => hGF.2.1 x)
  obtain ⟨_, _, he⟩ := hCg T M hM J hJ 0 i hi' F GF hGF
  have hscale : (Ch.extEll 0 / Ch.extEll (0 + (i + 1)))⁻¹ = D.ell i := by
    rw [extEll_zero_plus, ObservationChain.extEll, one_div, inv_inv]
    rfl
  have ht' := ht (castField (Ch.extSide_spins i).symm φ)
  rw [hscale] at ht'
  have he' (x : TorusSite (D.levSide M i)) :
      classicalGrad (Ch.spinsTo i hi F) φ x =
        classicalGrad (Ch.condExpUp 0 (i + 1) hi' F) (castField (Ch.extSide_spins i).symm φ)
          (castSite (Ch.extSide_spins i).symm x) :=
    grad_cast_level Ch (Nat.zero_add (i+1)) _ φ x
  have hcastW {n n' : ℕ} (h : n = n') (x : TorusSite n') :
      levelEmbed (N := D.side M) (D.b ^ i) (castSite h.symm x) =
        levelEmbed (N := D.side M) (D.b ^ i) x := by subst n'; rfl
  let ψ := castField (Ch.extSide_spins i).symm φ
  let V (x : TorusSite (Ch.extSide (0 + (i + 1)))) :=
    ‖(w (levelEmbed (D.b ^ i) x) : ℂ) * classicalGrad (Ch.condExpUp 0 (i + 1) hi' F) ψ x‖ₑ ^ 2
  have hsum :
      (∑ x : TorusSite (D.levSide M i),
        ‖(w (levelEmbed (D.b ^ i) x) : ℂ) * classicalGrad (Ch.spinsTo i hi F) φ x‖ₑ ^ 2) =
      ∑ x : TorusSite (Ch.extSide (0 + (i + 1))), V x := by
    have H {n n' : ℕ} [NeZero n] [NeZero n'] (h : n = n') (W : TorusSite n → ℝ≥0∞) :
        (∑ x : TorusSite n', W (castSite h.symm x)) = ∑ x, W x := by subst n'; rfl
    refine (Finset.sum_congr rfl fun x _ => ?_).trans (H (Ch.extSide_spins i) V)
    exact congrArg₂ (fun W G : ℂ => ‖W * G‖ₑ ^ 2)
      (congrArg (fun y => (w y : ℂ)) (hcastW (Ch.extSide_spins i) x).symm) (he' x)
  refine hsum.le.trans ?_
  let R (x : TorusSite (Ch.extSide (0 + (i + 1)))) :=
    ‖(w (levelEmbed (D.b ^ i) x) : ℂ) * Ch.linkUp J 0 (i + 1) hi' A ψ () x‖ₑ ^ 2
  have hLevel :
      ∑ x, R x ≤ ENNReal.ofReal (C * D.ell i ^ 2) *
        Ch.condSqUp 0 (i + 1) hi' (fun ψ => ∑ x, ‖(w x : ℂ) * GF ψ x‖ₑ ^ 2) ψ := by
    change (∑ _ : Unit, ∑ x, ‖(Ch.weightAt w' (0 + (i + 1)) () x : ℂ) *
        Ch.linkUp J 0 (i + 1) hi' A ψ () x‖ₑ ^ 2) ≤
        ENNReal.ofReal (C * D.ell i ^ 2) *
          Ch.condSqUp 0 (i + 1) hi' (fun ψ' => ∑ _ : Unit, ∑ x,
            ‖(Ch.weightAt w' 0 () x : ℂ) * GF ψ' x‖ₑ ^ 2) ψ at ht'
    have hW : Ch.weightAt w' (0 + (i + 1)) () = fun x => w (levelEmbed (D.b ^ i) x) := by
      have hh : Ch.extEllNat (0 + (i + 1)) = D.b ^ i := by rw [Nat.zero_add]; rfl
      funext x
      exact congrArg (fun s => w (levelEmbed s x)) hh
    have hW' : Ch.weightAt w' 0 () = w := by
      funext x
      exact congrArg w (levelEmbed_one x)
    simp only [Fintype.sum_unique, hW, hW'] at ht'
    exact ht'
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) hLevel
  exact congrArg (fun z : ℂ => ‖(w (levelEmbed (D.b ^ i) x) : ℂ) * z‖ₑ ^ 2) (he ψ x)

end Phi44.Proofs.TwoGrad
