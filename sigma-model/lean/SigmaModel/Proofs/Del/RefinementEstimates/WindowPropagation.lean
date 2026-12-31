module

public import SigmaModel.Proofs.Del.RefinementEstimates.WindowStep
import SigmaModel.Proofs.Del.RefinementEstimates.Parent
import SigmaModel.Proofs.Del.RefinementEstimates.Step
import SigmaModel.Proofs.Del.PairedReverse.Tools

/-!
# DelRefinementEstimates: estimates on nested windows
Propagation of the two bounds from P2:L4432–4439 on the actual sampled fields.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Compact Del
open scoped Matrix

namespace WindowStep

variable {g : Grid} {n : ℕ} (P : WindowStep g n)

private theorem near_of_ball {N : ℕ} [NeZero N] {o x y : Site N N} {r m : ℕ}
    (hx : x ∈ ball o r) (hy : siteDist x y ≤ m) : y ∈ ball o (r+m) := by
  apply DelPairedReverse.nbhd_ball subset_rfl
  simp only [neighbourhood, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨x, hx, (Bg.PathGeometry.dist_comm _ _).trans_le hy⟩

/-- A coarse chord and residual bound propagate through a reverse draw with a buffered window. -/
theorem propagate (hg : g.Legal) (o : g.Y) (V : Config g.Y n) (U : Config g.X n)
    (r R m : ℕ) (hsize : 4*r+1 ≤ g.coarse)
    (hroom : m ≤ r ∧ R+m+1 ≤ g.L*(r-m))
    {d M acc : ℝ} (hd : 0 ≤ d) (hdt : d < P.τ) (hacc : 0 ≤ acc)
    (hV : V ∈ chart P.τ)
    (hc : ∀ e : Bond g.coarse, e.1 ∈ ball o r → chord V e ≤ d)
    (hJ : ∀ x ∈ ball o r, ∀ j : Fin n, |(P.J *ᵥ fun y => (V y : Amb n) j) x| ≤ M)
    (htrack : ∀ x ∈ ball (refineCorner g o) (R+m+1), dist (U x) (P.S V x) ≤ acc) :
    let E := acc + P.correction/2*d^2 + P.correction*Real.exp (-P.rate*m)
    let T := P.row*CompactMargins.expMass (P.rate/2)
    (∀ e : Bond g.fine, e.1 ∈ ball (refineCorner g o) R →
      chord U e ≤ P.contraction*d+2*E) ∧
    (∀ x ∈ ball (refineCorner g o) R, ∀ j : Fin n,
      |(P.K *ᵥ fun y => (U y : Amb n) j) x| ≤
        P.weight*(M+P.defect+2*P.row*CompactMargins.expMass (P.rate/2)*Real.exp (-(P.rate/2)*m)) +
          T*(E+(1+P.predRow*CompactMargins.expMass P.predRate)*Real.exp (-(P.rate/2)*m))) ∧
    ∀ x ∈ ball (refineCorner g o) (R+m+1),
      ‖(U x : Amb n)-V (g.index x)‖ ≤
        E+P.predRow*(2/P.predRate)*CompactMargins.expMass (P.predRate/2)*d := by
  dsimp only
  have hparent (x : g.X) (hx : x ∈ ball (refineCorner g o) (R+m+1)) :
      g.index x ∈ ball o (r-m) :=
    parent_mem_ball hg o (r-m) (DelPairedReverse.ball_mono hroom.2 hx)
  obtain ⟨W, hW, hcd, hpred⟩ := P.predict_window hsize o V U
    (ball (refineCorner g o) (R+m+1) : Set g.X) hd hdt hV hc m htrack
    (fun x hx y hy => by
      rw [show r = r-m+m by omega]
      exact near_of_ball (hparent x hx) ((Bg.PathGeometry.dist_comm _ _).trans_le hy))
  have hE : 0 ≤ acc+P.correction/2*d^2+P.correction*Real.exp (-P.rate*m) :=
    by positivity [P.correction_nonneg]
  have hRmono : ball (refineCorner g o) R ⊆ ball (refineCorner g o) (R+m+1) :=
    DelPairedReverse.ball_mono (by omega)
  refine ⟨fun e he => ?_, fun x hx j => ?_, fun x hx => ?_⟩
  · have htip : e.tip ∈ ball (refineCorner g o) (R+m+1) :=
      DelPairedReverse.ball_mono (by omega)
        (near_of_ball he (Bg.PathGeometry.dist_step_le e))
    exact chord_of_prediction (U := U) e (P.pred_chord W d hd hcd e)
      (hpred e.1 (hRmono he)) (hpred e.tip htip)
  · have hp := hparent x (hRmono hx)
    apply P.residual_after_extension V W U x j m hE
    · intro y hy
      exact hW y (by rw [show r = r-m+m by omega]; exact near_of_ball hp hy)
    · exact hJ _ (DelPairedReverse.ball_mono (Nat.sub_le _ _) hp) j
    · intro y hy
      exact hpred y (DelPairedReverse.ball_mono (by omega) (near_of_ball hx hy))
  · rw [← hW _ (DelPairedReverse.ball_mono (Nat.sub_le _ _) (hparent x hx))]
    have hq := predict_sub_parent P.φ P.K W x P.predRate_pos P.predRow_nonneg hd
      P.prediction (P.prediction_mass x) hcd
    calc
      _ ≤ ‖(U x : Amb n)-g.predict P.φ P.K W x‖ +
          ‖g.predict P.φ P.K W x-(W (g.index x) : Amb n)‖ := by
        simpa only [dist_eq_norm] using
          dist_triangle (U x : Amb n) (g.predict P.φ P.K W x) (W (g.index x) : Amb n)
      _ ≤ _ := add_le_add (hpred x hx) hq

end WindowStep
end SigmaModel.DelRefinementEstimates
