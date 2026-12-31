module

public import SigmaModel.Proofs.Lift.Range.InverseLocal
public import SigmaModel.Proofs.Lift.VectorPatch.LocalAngle

/-! Locality of the vector inverse with two sets of parent parameters,
L3917, L3950 and L4517. Uses radial patch data from LiftUncutRange. -/

public section

namespace SigmaModel.LiftRange

open Bg Bg.Homotopy MeasureTheory LiftVectorPatchTools
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Weighted version of the common Gaussian marginal identity in GaussianLocal. -/
theorem weightedAngle_agree (U : Finset I) {P Q : Matrix I I ℝ} (hP : P.PosSemidef)
    (hQ : Q.PosSemidef) {m m' z z' : I → ℝ} {f g : (I → ℝ) → ℝ}
    (hf : Continuous f)
    (he : ∀ a b, Set.EqOn a b (U : Set I) → f a = g b)
    (hm : Set.EqOn m m' (U : Set I)) (hz : Set.EqOn z z' (U : Set I))
    (hcov : ∀ i ∈ U, ∀ j ∈ U, P i j = Q i j) (i : U) (w : ℝ → ℝ) :
    weightedAngle P m w f z i = weightedAngle Q m' w g z' i := by
  let R : (I → ℝ) → U → ℝ := fun a j => a j
  have hR : Measurable R := Measurable.of_eval fun j => measurable_pi_apply j.val
  have hE : Continuous (liftZeroExtend U) := (zeroExtendCLM U).continuous
  have hMarg : (gaussianCoords 0 P).map R = (gaussianCoords 0 Q).map R := by
    rw [SpinContraction.centered_gaussian_marginal Subtype.val P hP,
      SpinContraction.centered_gaussian_marginal Subtype.val Q hQ]
    congr 1
    exact Matrix.ext fun j k => hcov j j.property k k.property
  unfold weightedAngle
  apply setIntegral_congr_fun measurableSet_Ioc
  intro θ _
  dsimp only
  congr 1
  unfold angleMoment
  let F (a : U → ℝ) := a i * f (gaussianAngle m z (liftZeroExtend U a) θ)
  have hF : Continuous F := by
    apply (continuous_apply i).mul
    apply hf.comp
    apply continuous_pi
    intro j
    unfold gaussianAngle
    exact continuous_const.add (continuous_const.mul ((continuous_apply j).comp hE))
  have h₁ (a : I → ℝ) : a i * f (gaussianAngle m z a θ) = F (R a) := by
    change _ = a i * f (gaussianAngle m z (liftZeroExtend U (R a)) θ)
    congr 1
    rw [he _ _ (Set.eqOn_refl _ _)]
    symm
    apply he
    intro j hj
    have hj' : j ∈ U := hj
    simp [R, gaussianAngle, liftZeroExtend, hj']
  have h₂ (a : I → ℝ) : a i * g (gaussianAngle m' z' a θ) = F (R a) := by
    change _ = a i * f (gaussianAngle m z (liftZeroExtend U (R a)) θ)
    congr 1
    symm
    apply he
    intro j hj
    have hj' : j ∈ U := hj
    simp [gaussianAngle, liftZeroExtend, hj', R, hm hj, hz hj]
  simp_rw [h₁, h₂]
  rw [← integral_map hR.aemeasurable hF.aestronglyMeasurable, hMarg,
    integral_map hR.aemeasurable hF.aestronglyMeasurable]

/-- Two vector fields supported on the same radial patch, with agreement on the patch. -/
structure VectorPair (ρ : I → ℝ) (r : ℝ)
    (F G : (I → ℝ) → I → ℝ) : Prop where
  jets : ∀ i, HasPolynomialJets (fun z => F z i)
  jets' : ∀ i, HasPolynomialJets (fun z => G z i)
  support : ∀ z i, r < ρ i → F z i = 0 ∧ G z i = 0
  agree : ∀ z z', Set.EqOn z z' {j | ρ j ≤ r} → F z = G z'

namespace VectorPair

variable {ρ : I → ℝ} {r : ℝ} {F G : (I → ℝ) → I → ℝ} (h : VectorPair ρ r F G)

include h in
omit [DecidableEq I] in
theorem depends (i : I) : DependsOn (fun z => F z i) {j | ρ j ≤ r} := by
  intro z z' hz
  exact congrFun ((h.agree z z' hz).trans (h.agree z' z' (Set.eqOn_refl _ _)).symm) i

include h in
omit [DecidableEq I] in
theorem depends' (i : I) : DependsOn (fun z => G z i) {j | ρ j ≤ r} := by
  intro z z' hz
  exact congrFun ((h.agree z z (Set.eqOn_refl _ _)).symm.trans (h.agree z z' hz)) i

end VectorPair

namespace InversePatch

variable {ρ : I → ℝ} {R cap r : ℝ} (D : InversePatch ρ R cap)
variable {F G : (I → ℝ) → I → ℝ} (h : VectorPair ρ r F G)

include D h in
private theorem angle_zero (i j : I) (hi : r + R < ρ i) (z z' : I → ℝ) :
    weightedAngle D.P D.m Real.cos (fun z => F z j) z i = 0 ∧
    weightedAngle D.Q D.m' Real.cos (fun z => G z j) z' i = 0 := by
  refine ⟨weightedAngle_zero D.P D.m _ D.pos (h.jets j) (h.depends j) i ?_ z,
    weightedAngle_zero D.Q D.m' _ D.pos' (h.jets' j) (h.depends' j) i ?_ z'⟩
  · intro k hk
    exact (D.range i k (by change ρ k ≤ r at hk; linarith)).1
  · intro k hk
    exact (D.range i k (by change ρ k ≤ r at hk; linarith)).2

include D h in
private theorem angle_agree (i j : I) (hi : ρ i ≤ r + R) (hcap : r + R ≤ cap)
    (z z' : I → ℝ) (hz : Set.EqOn z z' {k | ρ k ≤ r + R}) :
    weightedAngle D.P D.m Real.cos (fun z => F z j) z i =
      weightedAngle D.Q D.m' Real.cos (fun z => G z j) z' i := by
  classical
  let U := univ.filter fun k => ρ k ≤ r + R
  have hU (k : I) : k ∈ U ↔ ρ k ≤ r + R := by simp [U]
  exact weightedAngle_agree U D.pos.posSemidef D.pos'.posSemidef
    (h.jets j).1.continuous
    (fun a b hab => congrFun (h.agree a b (fun k hk => hab ((hU k).mpr
      (by change ρ k ≤ r at hk; linarith [D.nonneg])))) j)
    (fun k hk => D.mean_eq k (((hU k).mp hk).trans hcap))
    (fun k hk => hz ((hU k).mp hk))
    (fun a ha b hb => D.cov_eq a b (((hU a).mp ha).trans hcap) (((hU b).mp hb).trans hcap))
    ⟨i, (hU i).mpr hi⟩ _

include D h in
private theorem wedge_zero_left (i j : I) (hi : r + R < ρ i) (z z' : I → ℝ) :
    gaussianG1 D.P D.m F z i j = 0 ∧ gaussianG1 D.Q D.m' G z' i j = 0 := by
  have hz (u : I → ℝ) := h.support u i (by linarith [D.nonneg])
  rw [gaussianG1_weighted D.P D.m F h.jets, gaussianG1_weighted D.Q D.m' G h.jets',
    (D.angle_zero h i j hi z z').1, (D.angle_zero h i j hi z z').2]
  simp [weightedAngle, angleMoment, fun u => (hz u).1, fun u => (hz u).2]

include D h in
private theorem wedge_zero (i j : I) (hi : r + R < ρ i ∨ r + R < ρ j) (z z' : I → ℝ) :
    gaussianG1 D.P D.m F z i j = 0 ∧ gaussianG1 D.Q D.m' G z' i j = 0 := by
  rcases hi with hi | hj
  · exact D.wedge_zero_left h i j hi z z'
  · have hz (u : I → ℝ) := h.support u j (by linarith [D.nonneg])
    rw [gaussianG1_weighted D.P D.m F h.jets, gaussianG1_weighted D.Q D.m' G h.jets',
      (D.angle_zero h j i hj z z').1, (D.angle_zero h j i hj z z').2]
    simp [weightedAngle, angleMoment, fun u => (hz u).1, fun u => (hz u).2]

include D h in
private theorem wedge_agree (i j : I) (hcap : r + R ≤ cap)
    (z z' : I → ℝ) (hz : Set.EqOn z z' {k | ρ k ≤ r + R}) :
    gaussianG1 D.P D.m F z i j = gaussianG1 D.Q D.m' G z' i j := by
  by_cases hi : ρ i ≤ r + R
  · by_cases hj : ρ j ≤ r + R
    · rw [gaussianG1_weighted D.P D.m F h.jets, gaussianG1_weighted D.Q D.m' G h.jets',
        D.angle_agree h i j hi hcap z z' hz, D.angle_agree h j i hj hcap z z' hz]
    · exact (D.wedge_zero h i j (Or.inr (lt_of_not_ge hj)) z z').1.trans
        (D.wedge_zero h i j (Or.inr (lt_of_not_ge hj)) z z').2.symm
  · exact (D.wedge_zero h i j (Or.inl (lt_of_not_ge hi)) z z').1.trans
      (D.wedge_zero h i j (Or.inl (lt_of_not_ge hi)) z z').2.symm

private theorem vector_step_jets (P : Matrix I I ℝ) (m : I → ℝ)
    (W : (I → ℝ) → ℝ) (F : (I → ℝ) → I → ℝ) (hP : P.PosDef)
    (hW : HasPolynomialJets W) (hF : ∀ i, HasPolynomialJets (fun z => F z i)) (j : I) :
    HasPolynomialJets (fun z => liftInverseVectorStep P m W F z j) := by
  have hG := (GaussianHomotopyVector.proof P m F hP hF).2.1
  have hsum := jets_sum univ fun i _ => jets_mul (jets_coordDeriv hW i) (hG i j)
  have he : (fun x => liftInverseVectorStep P m W F x j) = (fun _ => (-1 : ℝ)) *
      ∑ i, (coordDeriv i W * fun z => gaussianG1 P m F z i j) := by
    funext z
    simp [liftInverseVectorStep, Finset.sum_apply]
  rw [he]
  exact jets_mul (jets_const _) hsum

include D h in
private theorem vector_step_agree (hcap : r + 2 * R ≤ cap) :
    VectorPair ρ (r + 2 * R) (liftInverseVectorStep D.P D.m D.W F)
      (liftInverseVectorStep D.Q D.m' D.W' G) := by
  refine ⟨vector_step_jets _ _ _ _ D.pos D.jets h.jets,
    vector_step_jets _ _ _ _ D.pos' D.jets' h.jets', ?_, ?_⟩
  · intro z j hj
    have hfar : r + R < ρ j := by linarith [D.nonneg]
    constructor <;> unfold liftInverseVectorStep
    · simp only [fun i => (D.wedge_zero h i j (Or.inr hfar) z z).1,
        mul_zero, sum_const_zero, neg_zero]
    · simp only [fun i => (D.wedge_zero h i j (Or.inr hfar) z z).2,
        mul_zero, sum_const_zero, neg_zero]
  · intro z z' hz
    funext j
    unfold liftInverseVectorStep
    congr 1
    apply sum_congr rfl
    intro i _
    by_cases hi : ρ i ≤ r + R
    · rw [D.wedge_agree h i j (by linarith [D.nonneg]) z z'
        (fun k hk => hz (by change ρ k ≤ r + R at hk; change ρ k ≤ r + 2 * R; linarith [D.nonneg])),
        D.score_eq i (by linarith) z z'
          (fun k hk => hz (by change ρ k ≤ ρ i + R at hk; change ρ k ≤ r + 2 * R; linarith))]
    · rw [(D.wedge_zero h i j (Or.inl (lt_of_not_ge hi)) z z').1,
        (D.wedge_zero h i j (Or.inl (lt_of_not_ge hi)) z z').2, mul_zero, mul_zero]

include D h in
private theorem vector_iterate_agree (k : ℕ) (hcap : r + 2 * (k : ℝ) * R ≤ cap) :
    VectorPair ρ (r + 2 * (k : ℝ) * R)
      ((liftInverseVectorStep D.P D.m D.W)^[k] F)
      ((liftInverseVectorStep D.Q D.m' D.W')^[k] G) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have he : r + 2 * ((k + 1 : ℕ) : ℝ) * R = r + 2 * (k : ℝ) * R + 2 * R := by
      push_cast
      ring
    rw [he] at hcap ⊢
    simp only [Function.iterate_succ_apply']
    exact D.vector_step_agree (ih (by linarith [D.nonneg])) hcap

include D h in
/-- The two vector inverses agree on the common radial patch and vanish if either index
is outside that patch. -/
theorem vector_inverse_agree (J : ℕ) (hcap : r + (2 * (J : ℝ) + 1) * R ≤ cap)
    (z z' : I → ℝ) (hz : Set.EqOn z z' {j | ρ j ≤ cap}) (i j : I) :
    liftInverseVector D.P D.m D.W F J z i j = liftInverseVector D.Q D.m' D.W' G J z' i j ∧
      (cap < ρ i ∨ cap < ρ j → liftInverseVector D.P D.m D.W F J z i j = 0) := by
  unfold liftInverseVector
  have aux (k : ℕ) (hk : k ∈ Finset.range (J + 1)) :
      r + 2 * (k : ℝ) * R + R ≤ cap := by
    have hkj : (k : ℝ) ≤ J := by
      exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    nlinarith [mul_le_mul_of_nonneg_right hkj D.nonneg]
  constructor
  · apply sum_congr rfl
    intro k hk
    have ha := aux k hk
    exact D.wedge_agree (D.vector_iterate_agree h k (by linarith [D.nonneg])) i j ha
      z z' (fun l hl => hz (le_trans hl ha))
  · intro hh
    apply sum_eq_zero
    intro k hk
    have ha := aux k hk
    exact (D.wedge_zero (D.vector_iterate_agree h k (by linarith [D.nonneg])) i j
      (hh.imp (ha.trans_lt ·) (ha.trans_lt ·)) z z').1

end InversePatch
end SigmaModel.LiftRange

