module

public import SigmaModel.Proofs.Grad.QuarticJets.Blocks
public import SigmaModel.Proofs.Grad.QuarticJets.Incoming
public import SigmaModel.Proofs.Stiff.Taylor.Decomposition

/-!
# Square completion for GradQuarticJets, P2:L2529–2536

Adapted from `SigmaModel/Proofs/Stiff/Taylor/Decomposition.lean` in the
sigma-model repository. The square-completion
identity is used with the local frames of the supplied fine chart.
-/

@[expose] public section

namespace SigmaModel.GradQuarticJets

open SigmaModel.Compact SigmaModel.Stiff
open ConditionalTaylor (Consts decomposition_algebra)

namespace Pt

variable {K : Consts} {d : ℕ} (P : Pt K d)

/-- The precision matrix of the step. -/
noncomputable abbrev Am : Matrix P.g.X P.g.X ℝ := P.g.A P.D.φ P.D.incoming.K

/-- The function of the statement's jet. -/
noncomputable def Rfun (p : P.Par) : ℝ :=
  normalizedExtension (fun V' => conditionalRemainder P.D P.V P.E V' p.2) p.1

noncomputable def pairAA (x w : P.g.X) (p : P.Par) : ℝ :=
  (P.hh x p - ‖P.PV x p‖) * (P.hh w p - ‖P.PV w p‖) * inner ℝ (P.Th x p) (P.Th w p)

noncomputable def pairAE (x w : P.g.X) (p : P.Par) : ℝ :=
  (P.hh x p - ‖P.PV x p‖) * inner ℝ (P.Th x p - P.Th w p) (P.ex w p)

/-- The part depending on the coarse field only. -/
noncomputable def offset (p : P.Par) : ℝ :=
  ∑ _Y : P.g.Y, (1 / 2 : ℝ) - (∑ x, ∑ w, P.Am x w * inner ℝ (P.PV x p) (P.PV w p)) / 2

noncomputable def logTerm (x : P.g.X) (p : P.Par) : ℝ := Real.log (1 - ‖P.uu x p‖ ^ 2)

noncomputable def total (p : P.Par) : ℝ :=
  P.incomingTerm p + ∑ Y, P.blockTerm Y p + ∑ x, ∑ w, P.Am x w / 2 * P.pairAA x w p +
    ∑ x, ∑ w, P.Am x w * P.pairAE x w p + P.offset p +
    ∑ x, (2 * P.D.b)⁻¹ * P.logTerm x p

/-- The decomposition near the base point. -/
theorem Rfun_eq_total (hA : P.Am.transpose = P.Am)
    (hAP : P.Am * P.g.P P.D.φ P.D.incoming.K = (P.g.Q P.D.φ).transpose)
    {p : P.Par} (hp : p ∈ P.Q.U) : P.Rfun p = P.total p := by
  have hV : ∀ Y, p.1 Y ≠ 0 := P.V_ne hp
  let V' : Config P.g.Y (d+1) := fun Y => unitSpin (p.1 Y) (hV Y)
  have h1 : P.Rfun p = conditionalRemainder P.D P.V P.E V' p.2 := by
    unfold Rfun normalizedExtension
    rw [dite_eq_left hV]
  have hlf (x : P.g.X) (u : Amb d) : P.D.localFrame P.V P.E V' x u =
      transport (P.T0 x) (P.Th x p) (P.frameMap x u) := by
    rw [← P.E_eq]
    rfl
  have hq : P.D.q V' (P.D.localFrame P.V P.E V') p.2 = fun x => P.qx x p := by
    funext x
    unfold ConditionalData.q spinAt
    rw [hlf]
    rfl
  have hne (x : P.g.X) : P.qx x p ≠ 0 := norm_pos_iff.mp (by rw [P.norm_qx hp]; norm_num)
  let qn : Config P.g.X (d+1) := fun x =>
    ⟨P.qx x p, mem_sphere_zero_iff_norm.mpr (P.norm_qx hp x)⟩
  have hn : (fun x => unitSpin (P.qx x p) (hne x)) = qn := by
    funext x
    apply Subtype.ext
    change hat (P.qx x p) = P.qx x p
    rw [hat, P.norm_qx hp, inv_one, one_smul]
  have hinc : P.incomingTerm p =
      P.D.incoming.U qn - spinQuadratic P.D.incoming.K qn := by
    unfold incomingTerm normalizedExtension
    rw [dite_eq_left hne, hn]
    rfl
  have hW : normalizedExtension (fun q => P.D.incoming.U q + P.g.Wzero P.D.φ q V')
      (fun x => P.qx x p) = P.D.incoming.U qn + P.g.Wzero P.D.φ qn V' := by
    unfold normalizedExtension
    rw [dite_eq_left hne, hn]
  have hWz : P.g.Wzero P.D.φ qn V' =
      ∑ Y, ‖P.Vh Y p - hat (P.mY Y p)‖ ^ 2 / 2 := rfl
  have hquad : P.D.quad (P.D.localFrame P.V P.E V') (fun x => P.uu x p) =
      (∑ x, ∑ w, P.Am x w * inner ℝ (P.ex x p) (P.ex w p)) / 2 := by
    unfold ConditionalData.quad
    simp only [hlf]
    rfl
  have h2 : conditionalRemainder P.D P.V P.E V' p.2 =
      normalizedExtension (fun q => P.D.incoming.U q + P.g.Wzero P.D.φ q V')
        (P.D.q V' (P.D.localFrame P.V P.E V') p.2) -
      P.D.quad (P.D.localFrame P.V P.E V') (fun x => P.uu x p) +
      (∑ x, Real.log (1 - ‖P.uu x p‖ ^ 2)) / (2 * P.D.b) := by
    change (normalizedExtension (fun q => P.D.incoming.U q + P.g.Wzero P.D.φ q V')
        (P.D.q V' (P.D.localFrame P.V P.E V') p.2) +
        P.D.quad (P.D.localFrame P.V P.E V') (euclidSite p.2) -
        P.D.quad (P.D.localFrame P.V P.E V') (fun x => P.uu x p) +
        (∑ x, Real.log (1 - ‖P.uu x p‖ ^ 2)) / (2 * P.D.b)) -
        P.D.quad (P.D.localFrame P.V P.E V') (euclidSite p.2) = _
    ring
  have key := decomposition_algebra (n := d+1) P.Am P.D.incoming.K (P.g.Q P.D.φ)
    (P.g.P P.D.φ P.D.incoming.K)
    (fun x w => (congrFun (congrFun hA w) x))
    (fun x w => by
      change P.D.incoming.K x w = (P.D.incoming.K + (P.g.Q P.D.φ).transpose * P.g.Q P.D.φ) x w -
        ((P.g.Q P.D.φ).transpose * P.g.Q P.D.φ) x w
      rw [Matrix.add_apply, add_sub_cancel_right])
    hAP (fun x => P.qx x p) (fun x => P.Th x p) (fun x => P.ex x p) (fun x => P.PV x p)
    (fun Y => P.Vh Y p) (fun Y => P.mY Y p) (fun x => P.hh x p) (fun x => ‖P.PV x p‖)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun x => by
      change P.PV x p = ‖P.PV x p‖ • (‖P.PV x p‖⁻¹ • P.PV x p)
      rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr (P.PV_ne hp x))])
    (P.inner_Th_ex hp) (P.norm_Vh hp) (P.mY_ne hp)
  have hsq : spinQuadratic P.D.incoming.K qn =
      (∑ x, ∑ w, P.D.incoming.K x w * inner ℝ (P.qx x p) (P.qx w p)) / 2 := rfl
  have hL : ∑ x, (2 * P.D.b)⁻¹ * P.logTerm x p =
      (∑ x, Real.log (1 - ‖P.uu x p‖ ^ 2)) / (2 * P.D.b) := by
    rw [← Finset.mul_sum, div_eq_inv_mul]
    rfl
  rw [h1, h2, hq, hW, hWz, hquad]
  unfold total
  rw [hinc, hsq, hL]
  unfold blockTerm pairAA pairAE offset
  linear_combination key

end Pt

end SigmaModel.GradQuarticJets
