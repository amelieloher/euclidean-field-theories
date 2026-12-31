module

public import SigmaModel.Proofs.Lift.OffsetFar.Action
public import SigmaModel.Proofs.Lift.OffsetFar.Tail

/-! LiftOffsetFar. The far offset tensor component, L4106–L4109. -/

public section

namespace SigmaModel.LiftOffsetFar

open Bg Classical LiftGrowth Tools MeasureTheory
open scoped ENNReal

noncomputable section

/-- All geometry and coefficient assumptions needed for the expansion of one offset tensor. -/
structure ComponentData {n J : ℕ} (X : TorusChain) (i : Fin J)
    (g : StepGrid) (U : LiftKernel (X.Grp i) (X.Grp (i.val + 1)) n) (s P : ℝ)
    (r k : ℕ) : Prop where
  dim : 0 < n
  lawful : g.IsLawful
  coarse : (X.per i).IsCoarse g (X.per (i.val + 1))
  smooth : LiftSmoothKernel U
  zero : ∀ x a, s ^ 18 < X.liftParentDist g i x.1 a.1 → ∀ q V, U q V x a = 0
  locality : ∀ x a q q' V V',
    Set.EqOn q q' {y | (X.per i).dist x.1 y ≤ s ^ 18} →
    Set.EqOn V V' {Z | X.liftParentDist g i x.1 Z ≤ s ^ 18} →
    U q V x a = U q' V' x a
  card : ∀ a : LiftLabel (X.Grp (i.val + 1)) n, (columnSupport X g i s a).card + 1 ≤ k
  bound : 1 ≤ P
  jet : ∀ x a (w : LocWord (X.Grp i ⊕ X.Grp (i.val + 1)) n), w.length ≤ r → w.IsUnit →
    ∀ q : Config (X.Grp i ⊕ X.Grp (i.val + 1)) n,
      |locWordDeriv w (fun v => U (v ∘ Sum.inl) (v ∘ Sum.inr) x a) q| ≤ P

theorem component_bound {n J h k : ℕ} (hh : 0 < h)
    (X : TorusChain) (i : Fin J) (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)
    (U : LiftKernel (X.Grp i) (X.Grp (i.val + 1)) n) (s P : ℝ)
    (data : ComponentData X i (g i) U s P (h + 1) k)
    (F : Joint (X.Grp i) (X.Grp (i.val + 1)) n → ℝ)
    (hF : ContDiff ℝ (⊤ : ENat) F)
    (he : ∀ q V, F (ambientConfig (Sum.elim q V)) = X.liftReverseAction g b β i q V)
    (τ : RotPlane n) (Y₀ : X.Grp (i.val + 1)) (z : Fin h → X.Grp (i.val + 1))
    (p B : ℝ≥0∞) (hp : 1 ≤ p) (δ : ℝ) (hδ : 0 < δ)
    (hfar : 4 * ((h + 1 : ℕ) : ℝ) * (2 * s ^ 18) + δ ≤ X.liftOffsetRadius i z)
    (hact : ∀ w : LocWord (X.Grp i ⊕ X.Grp (i.val + 1)) n,
      w.length ≤ h + 1 → w.IsUnit →
      (∃ l ∈ w, ∃ k ∈ w, δ ≤ |radialPos X (g i) i Y₀ l.1 -
        radialPos X (g i) i Y₀ k.1|) →
      eLpNorm (fun q : X.LocHistory J n =>
        rotWord w F (ambientConfig (Sum.elim (q i.castSucc) (q i.succ))))
        p (X.locHistoryLaw g b β J) ≤ B) :
    eLpNorm (fun q : X.LocHistory J n =>
      X.liftOffsetTensor g b β i U τ Y₀ (fun j => Y₀ + z j) (q i.castSucc) (q i.succ))
      p (X.locHistoryLaw g b β J) ≤
      ((k * (h + 2) : ℕ) : ℝ≥0∞) ^ (h + 1) * ENNReal.ofReal (P ^ (h + 1)) * B := by
  obtain ⟨M, hM, hU, hv⟩ := local_columns X (g i) i data.dim data.coarse Y₀ s U
    data.smooth data.zero data.locality
  let pos := radialPos X (g i) i Y₀
  let centre (a : LiftLabel (X.Grp (i.val + 1)) n) := pos (.inr a.1)
  have hR : 0 ≤ 2 * s ^ 18 := by positivity
  have hl (a : LiftLabel (X.Grp (i.val + 1)) n) (x : LiftLabel (X.Grp i) n)
      (hx : x ∈ M.support a) : |pos (.inl x.1) - centre a| ≤ 2 * s ^ 18 := by
    rw [hM] at hx
    have h := Finset.mem_filter.mp hx
    exact (radial_parent X (g i) i data.coarse Y₀ a.1 x.1).trans (by linarith [h.2])
  have hr (a : LiftLabel (X.Grp (i.val + 1)) n) :
      |pos (.inr a.1) - centre a| ≤ 2 * s ^ 18 := by
    simp [centre, hR]
  let N := jointFields M pos centre (2 * s ^ 18) hR hl hr hv
  have hlen a : (N.support a).length ≤ k := by
    rw [joint_length, hM]
    exact data.card a
  have hjet a x (w : LocWord (X.Grp i ⊕ X.Grp (i.val + 1)) n)
      (hw : w.length ≤ h + 1) (hu : w.IsUnit) (q : Config (X.Grp i ⊕ X.Grp (i.val + 1)) n) :
      |rotWord w (N.coeff a x) (ambientConfig q)| ≤ P := by
    apply joint_jet M pos centre (2 * s ^ 18) hR hl hr hv (h + 1) P data.bound _ a x w hw hu q
    intro a x w hw hu q
    rw [← word_trace w hu q (M.smooth x a)]
    have ht : ∀ q : Config (X.Grp i ⊕ X.Grp (i.val + 1)) n,
        M.coeff x a (ambientConfig q) = U (q ∘ Sum.inl) (q ∘ Sum.inr) x a := by
      intro q
      have eq : Sum.elim (q ∘ Sum.inl) (q ∘ Sum.inr) = q := by funext j; cases j <;> rfl
      rw [← eq, hU]
      rfl
    simp_rw [ht]
    exact data.jet x a w hw hu q
  let a : LiftLabel (X.Grp (i.val + 1)) n := (Y₀, τ)
  let w := (List.ofFn fun j : Fin h => (Y₀ + z j, τ)).reverse
  have hw : w.length = h := by simp [w]
  obtain ⟨j, hj⟩ := radius_attained (X.per (i.val + 1)) z hh
  let a' : LiftLabel (X.Grp (i.val + 1)) n := (Y₀ + z j, τ)
  have ha' : a' ∈ w := by simp [a', w, List.mem_ofFn]
  have hdist : X.liftOffsetRadius i z ≤ |N.centre a' - N.centre a| := by
    change X.liftOffsetRadius i z ≤ |pos (.inr (Y₀ + z j)) - pos (.inr Y₀)|
    dsimp [pos]
    rw [radial_self, sub_zero, radial_inr X (g i) i data.lawful data.coarse,
      abs_of_nonneg (by positivity [dist_nonneg (X.per (i.val + 1)) Y₀ (Y₀ + z j)])]
    have ht := dist_translate (X.per (i.val + 1)) 0 (z j) Y₀
    rw [zero_add, add_comm (z j)] at ht
    rw [ht, hj, ← offsetRadius_eq]
    exact le_mul_of_one_le_left (by rw [offsetRadius_eq]; exact radius_nonneg _ _)
      (by exact_mod_cast data.lawful.side_pos)
  let v (q : X.LocHistory J n) : Config (X.Grp i ⊕ X.Grp (i.val + 1)) n :=
    Sum.elim (q i.castSucc) (q i.succ)
  have hv' : Measurable (fun q => ambientConfig (v q)) := by
    apply Measurable.of_eval
    intro x
    cases x <;> simp only [v, ambientConfig, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have h := N.far_bound F hF a a' w ha' hδ (by rw [hw]; exact hfar.trans hdist)
    data.bound k hlen (by simpa only [hw] using hjet) v hv' (X.locHistoryLaw g b β J)
    p hp B (by simpa only [hw, N, jointFields, pos, v] using hact)
  have htrace (q : X.LocHistory J n) :
      N.alongWord (fun v => N.along a F v - N.divergence a v) w (ambientConfig (v q)) =
      X.liftOffsetTensor g b β i U τ Y₀ (fun j => Y₀ + z j) (q i.castSucc) (q i.succ) := by
    exact joint_error_word M pos centre (2 * s ^ 18) hR hl hr hv F hF
      (X.liftReverseAction g b β i) he U hU a w _ _
  simpa only [htrace, hw] using h

end
end SigmaModel.LiftOffsetFar
