module

public import SigmaModel.Proofs.Stiff.Taylor.Blocks
public import SigmaModel.Proofs.Stiff.Taylor.Quartic

/-!
# The decomposition of the potential for ConditionalTaylor, P2:L2523–2536

Near the base point the remainder of the conditional potential is the sum of the quartic
remainder of the incoming energy, the block terms, two pair terms, a function of the coarse
field alone, and the logarithms of the coordinate cutoff.  The first order and the second
order contributions cancel by the precision identity `A P = Qᵀ`.
-/

@[expose] public section

namespace SigmaModel.ConditionalTaylor

open SigmaModel.Compact SigmaModel.Stiff Matrix
open scoped Matrix Topology

/-- The algebraic identity behind the decomposition. -/
theorem decomposition_algebra {X Y : Type*} [Fintype X] [Fintype Y] {n : ℕ}
    (A K : Matrix X X ℝ) (Q : Matrix Y X ℝ) (Pm : Matrix X Y ℝ)
    (hA : ∀ x w, A x w = A w x) (hK : ∀ x w, K x w = A x w - (Q.transpose * Q) x w)
    (hAP : A * Pm = Q.transpose) (q t e W : X → Amb n) (V m : Y → Amb n) (h s : X → ℝ)
    (hm : ∀ y, m y = ∑ x, Q y x • q x) (hW : ∀ x, W x = ∑ y, Pm x y • V y)
    (hq : ∀ x, q x = h x • t x + e x) (hWt : ∀ x, W x = s x • t x)
    (hte : ∀ x, inner ℝ (t x) (e x) = 0) (hV : ∀ y, ‖V y‖ = 1) (hm0 : ∀ y, m y ≠ 0) :
    (∑ x, ∑ w, K x w * inner ℝ (q x) (q w)) / 2 + ∑ y, ‖V y - hat (m y)‖ ^ 2 / 2 -
        (∑ x, ∑ w, A x w * inner ℝ (e x) (e w)) / 2 =
      ∑ y, (1 - ‖m y‖) * (‖V y - hat (m y)‖ ^ 2 / 2 - (1 - ‖m y‖) / 2) +
        ∑ x, ∑ w, A x w / 2 * ((h x - s x) * (h w - s w) * inner ℝ (t x) (t w)) +
        ∑ x, ∑ w, A x w * ((h x - s x) * inner ℝ (t x - t w) (e w)) +
        (∑ _y : Y, (1 / 2 : ℝ) - (∑ x, ∑ w, A x w * inner ℝ (W x) (W w)) / 2) := by
  have hsym (f : X → X → ℝ) : ∑ x, ∑ w, A x w * f w x = ∑ x, ∑ w, A x w * f x w := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => by rw [hA w x]
  have hblock (y : Y) : ‖V y - hat (m y)‖ ^ 2 / 2 - ‖m y‖ ^ 2 / 2 =
      (1 - ‖m y‖) * (‖V y - hat (m y)‖ ^ 2 / 2 - (1 - ‖m y‖) / 2) + 1 / 2 -
        inner ℝ (V y) (m y) := by
    have h1 : inner ℝ (V y) (m y) = ‖m y‖ * inner ℝ (V y) (hat (m y)) := by
      rw [hat, real_inner_smul_right, mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr (hm0 y))]
    have h2 : ‖V y - hat (m y)‖ ^ 2 = 2 - 2 * inner ℝ (V y) (hat (m y)) := by
      rw [norm_sub_sq_real, hV, norm_hat (hm0 y)]
      ring
    rw [h1, h2]
    ring
  have hblocks : ∑ y, ‖V y - hat (m y)‖ ^ 2 / 2 - (∑ y, ‖m y‖ ^ 2) / 2 =
      ∑ y, (1 - ‖m y‖) * (‖V y - hat (m y)‖ ^ 2 / 2 - (1 - ‖m y‖) / 2) +
        ∑ _y : Y, (1 / 2 : ℝ) - ∑ y, inner ℝ (V y) (m y) := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => hblock y
  have hgram : ∑ y, ‖m y‖ ^ 2 = ∑ x, ∑ w, (Q.transpose * Q) x w * inner ℝ (q x) (q w) := by
    have h1 (y : Y) : ‖m y‖ ^ 2 = ∑ x, ∑ w, Q y x * Q y w * inner ℝ (q x) (q w) := by
      rw [← real_inner_self_eq_norm_sq, hm, sum_inner]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
    simp only [h1, mul_apply, transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
  have hcross : ∑ y, inner ℝ (V y) (m y) = ∑ x, ∑ w, A x w * inner ℝ (W w) (q x) := by
    have h1 (x : X) (y : Y) : Q y x = ∑ w, A x w * Pm w y := by
      rw [← transpose_apply Q, ← hAP, mul_apply]
    have h2 (y : Y) : inner ℝ (V y) (m y) =
        ∑ x, ∑ w, A x w * (Pm w y * inner ℝ (V y) (q x)) := by
      rw [hm, inner_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [real_inner_smul_right, h1, Finset.sum_mul]
      exact Finset.sum_congr rfl fun w _ => mul_assoc _ _ _
    simp only [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.mul_sum, hW, sum_inner]
    simp only [real_inner_smul_left]
  have hd (x : X) : q x - W x = (h x - s x) • t x + e x := by
    rw [hq, hWt, sub_smul]
    abel
  have h4 : ∑ x, ∑ w, A x w * inner ℝ (q x - W x) (q w - W w) =
      ∑ x, ∑ w, A x w * inner ℝ (q x) (q w) -
        2 * ∑ x, ∑ w, A x w * inner ℝ (W w) (q x) +
        ∑ x, ∑ w, A x w * inner ℝ (W x) (W w) := by
    have he : ∀ x w, A x w * inner ℝ (q x - W x) (q w - W w) =
        A x w * inner ℝ (q x) (q w) - A x w * inner ℝ (W w) (q x) -
          A x w * inner ℝ (W x) (q w) + A x w * inner ℝ (W x) (W w) := by
      intro x w
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm (q x) (W w)]
      ring
    simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hsym fun x w => inner ℝ (W w) (q x)]
    ring
  have h5 : ∑ x, ∑ w, A x w * inner ℝ (q x - W x) (q w - W w) =
      ∑ x, ∑ w, A x w * ((h x - s x) * (h w - s w) * inner ℝ (t x) (t w)) +
        2 * ∑ x, ∑ w, A x w * ((h x - s x) * inner ℝ (t x - t w) (e w)) +
        ∑ x, ∑ w, A x w * inner ℝ (e x) (e w) := by
    have he : ∀ x w, A x w * inner ℝ (q x - W x) (q w - W w) =
        A x w * ((h x - s x) * (h w - s w) * inner ℝ (t x) (t w)) +
          A x w * ((h x - s x) * inner ℝ (t x - t w) (e w)) +
          A x w * ((h w - s w) * inner ℝ (t w - t x) (e x)) +
          A x w * inner ℝ (e x) (e w) := by
      intro x w
      rw [hd, hd]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        inner_sub_left, hte]
      rw [real_inner_comm (t w) (e x)]
      ring
    simp only [he, Finset.sum_add_distrib]
    rw [hsym fun x w => (h x - s x) * inner ℝ (t x - t w) (e w)]
    ring
  have hKs : ∑ x, ∑ w, K x w * inner ℝ (q x) (q w) =
      ∑ x, ∑ w, A x w * inner ℝ (q x) (q w) - ∑ y, ‖m y‖ ^ 2 := by
    rw [hgram]
    simp only [hK, sub_mul, Finset.sum_sub_distrib]
  have hhalf : ∑ x, ∑ w, A x w / 2 * ((h x - s x) * (h w - s w) * inner ℝ (t x) (t w)) =
      (∑ x, ∑ w, A x w * ((h x - s x) * (h w - s w) * inner ℝ (t x) (t w))) / 2 := by
    simp only [Finset.sum_div, div_mul_eq_mul_div]
  rw [hKs, hhalf]
  linear_combination hblocks - hcross + h5 / 2 - h4 / 2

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

end SigmaModel.ConditionalTaylor
