module

public import SigmaModel.Proofs.Lift.VectorPatch.Matrix

/-!
# Propagation of a local vector source (L3917, L3950)

The two wedge indices stay in the covariance enlargement of the source. One
contraction enlarges the argument support further by the score range.
-/

public section

namespace SigmaModel.LiftVectorPatchTools

open Bg Bg.Homotopy Matrix Finset Set
open scoped Matrix

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Supported vector sources that agree after restriction. -/
structure FieldPair (A U : Finset I) (F : (I → ℝ) → I → ℝ)
    (G : (U → ℝ) → U → ℝ) : Prop where
  jets : ∀ i, HasPolynomialJets (fun x => F x i)
  depends : ∀ i, DependsOn (fun x => F x i) (A : Set I)
  support : ∀ x i, i ∉ A → F x i = 0
  agree : ∀ x (i : U), F x i = G (fun j : U => x j) i

/-- The successive argument, covariance, and score supports for a single contraction. -/
structure PatchStep (A D B U : Finset I) (P : Matrix I I ℝ) (Q : Matrix U U ℝ)
    (m : I → ℝ) (m' : U → ℝ) (W : (I → ℝ) → ℝ) : Prop where
  arg_cov : A ⊆ D
  cov_score : D ⊆ B
  score_patch : B ⊆ U
  pos : P.PosDef
  pos' : Q.PosDef
  zero : ∀ i, i ∉ D → ∀ j ∈ A, P i j = 0
  zero' : ∀ i : U, (i : I) ∉ D → ∀ j : U, (j : I) ∈ A → Q i j = 0
  cov : ∀ i j : D, P i j =
    Q ⟨i, score_patch (cov_score i.property)⟩ ⟨j, score_patch (cov_score j.property)⟩
  mean : ∀ i : D, m i = m' ⟨i, score_patch (cov_score i.property)⟩
  score : ∀ i ∈ D, DependsOn (coordDeriv i W) (B : Set I)
  jets : HasPolynomialJets W

variable {A D B U : Finset I} {P : Matrix I I ℝ} {Q : Matrix U U ℝ}
    {m : I → ℝ} {m' : U → ℝ} {W : (I → ℝ) → ℝ}
    {F : (I → ℝ) → I → ℝ} {G : (U → ℝ) → U → ℝ}

private theorem field_restricted_jets (hf : FieldPair A U F G) (i : U) :
    HasPolynomialJets (fun x => G x i) := by
  have he : (fun x => G x i) = (fun x => F x i) ∘ zeroExtendCLM U := by
    funext x
    have h := hf.agree (liftZeroExtend U x) i
    have hx : (fun j : U => liftZeroExtend U x j) = x := by
      funext j
      simp [liftZeroExtend, j.property]
    rw [hx] at h
    exact h.symm
  rw [he]
  exact jets_comp_linear _ (hf.jets i)

private theorem restricted_depends (hf : FieldPair A U F G) (i : U) :
    DependsOn (fun x => G x i) {j : U | (j : I) ∈ A} := by
  intro x y hxy
  have hx : (fun j : U => liftZeroExtend U x j) = x := by
    funext j
    simp [liftZeroExtend, j.property]
  have hy : (fun j : U => liftZeroExtend U y j) = y := by
    funext j
    simp [liftZeroExtend, j.property]
  change G x i = G y i
  rw [← hx, ← hf.agree, ← hy, ← hf.agree]
  apply hf.depends i
  intro j hj
  by_cases h : j ∈ U
  · simp only [liftZeroExtend, dite_eq_left h]
    exact hxy ⟨j, h⟩ hj
  · simp [liftZeroExtend, h]

private theorem weighted_agree (h : PatchStep A D B U P Q m m' W)
    (hf : FieldPair A U F G) (w : ℝ → ℝ) (z : I → ℝ) (i j : U) :
    weightedAngle P m w (fun x => F x j) z i =
      weightedAngle Q m' w (fun x => G x j) (fun k : U => z k) i := by
  by_cases hi : (i : I) ∈ D
  · exact weightedAngle_marginal P m z U Q m' D
      (fun _ hk => h.score_patch (h.cov_score hk)) h.pos.posSemidef h.pos'.posSemidef
      h.cov h.mean w (hf.jets j).1.continuous ((hf.depends j).mono h.arg_cov)
      (fun x => hf.agree x j) ⟨i, hi⟩
  · rw [weightedAngle_zero P m w h.pos (hf.jets j) (hf.depends j) i
        (fun k hk => h.zero i hi k hk),
      weightedAngle_zero Q m' w h.pos' (field_restricted_jets hf j)
        (restricted_depends hf j) i (fun k hk => h.zero' i hi k hk)]

private theorem wedge_agree (h : PatchStep A D B U P Q m m' W)
    (hf : FieldPair A U F G) (z : I → ℝ) (i j : U) :
    gaussianG1 P m F z i j = gaussianG1 Q m' G (fun k : U => z k) i j := by
  rw [gaussianG1_weighted P m F hf.jets, gaussianG1_weighted Q m' G
    (field_restricted_jets hf), weighted_agree h hf, weighted_agree h hf]

private theorem wedge_zero (h : PatchStep A D B U P Q m m' W)
    (hf : FieldPair A U F G) (z : I → ℝ) (i j : I) (hij : i ∉ D ∨ j ∉ D) :
    gaussianG1 P m F z i j = 0 := by
  rw [gaussianG1_weighted P m F hf.jets]
  rcases hij with hi | hj
  · rw [weightedAngle_zero P m _ h.pos (hf.jets j) (hf.depends j) i
      (fun k hk => h.zero i hi k hk)]
    have hh : ∀ x, F x i = 0 := fun x => hf.support x i (fun ha => hi (h.arg_cov ha))
    simp [weightedAngle, angleMoment, hh]
  · rw [weightedAngle_zero P m _ h.pos (hf.jets i) (hf.depends i) j
      (fun k hk => h.zero j hj k hk)]
    have hh : ∀ x, F x j = 0 := fun x => hf.support x j (fun ha => hj (h.arg_cov ha))
    simp [weightedAngle, angleMoment, hh]

private theorem wedge_depends (hf : FieldPair A U F G) (i j : I) :
    DependsOn (fun z => gaussianG1 P m F z i j) (A : Set I) := by
  intro x y hxy
  simp only [gaussianG1_weighted P m F hf.jets]
  have he₁ : weightedAngle P m Real.cos (fun z => F z j) x i =
      weightedAngle P m Real.cos (fun z => F z j) y i :=
    weightedAngle_depends P m Real.cos (hf.depends j) i hxy
  have he₂ : weightedAngle P m Real.cos (fun z => F z i) x j =
      weightedAngle P m Real.cos (fun z => F z i) y j :=
    weightedAngle_depends P m Real.cos (hf.depends i) j hxy
  rw [he₁, he₂]

/-- Agreement and support of the two-vector produced by a single Gaussian inverse. -/
theorem wedge_local (h : PatchStep A D B U P Q m m' W)
    (hf : FieldPair A U F G) :
    (∀ z (i j : U), gaussianG1 P m F z i j =
      gaussianG1 Q m' G (fun k : U => z k) i j) ∧
    ∀ z i j, i ∉ U ∨ j ∉ U → gaussianG1 P m F z i j = 0 := by
  refine ⟨wedge_agree h hf, fun z i j hij => wedge_zero h hf z i j ?_⟩
  exact hij.imp (fun hi hd => hi (h.score_patch (h.cov_score hd)))
    (fun hj hd => hj (h.score_patch (h.cov_score hd)))

private theorem step_jets (h : PatchStep A D B U P Q m m' W)
    (hf : FieldPair A U F G) (j : I) :
    HasPolynomialJets (fun x => liftInverseVectorStep P m W F x j) := by
  have hG := (GaussianHomotopyVector.proof P m F h.pos hf.jets).2.1
  have hsum := jets_sum univ fun i _ => jets_mul (jets_coordDeriv h.jets i) (hG i j)
  have he : (fun x => liftInverseVectorStep P m W F x j) = (fun _ => (-1 : ℝ)) *
      ∑ i, (coordDeriv i W * fun z => gaussianG1 P m F z i j) := by
    funext z
    simp [liftInverseVectorStep, Finset.sum_apply]
  rw [he]
  exact jets_mul (jets_const _) hsum

private theorem score_agree (h : PatchStep A D B U P Q m m' W)
    (z : I → ℝ) (i : U) (hi : (i : I) ∈ D) :
    coordDeriv i (W ∘ liftZeroExtend U) (fun j : U => z j) = coordDeriv (i : I) W z := by
  rw [coordDeriv_zeroExtend U (h.jets.1.differentiable (by simp))]
  apply h.score i hi
  intro k hk
  exact extend_restrict U z ⟨k, h.score_patch hk⟩

/-- One contraction takes a matched source on A to a matched source on B. -/
theorem step_local (h : PatchStep A D B U P Q m m' W)
    (hf : FieldPair A U F G) :
    FieldPair B U (liftInverseVectorStep P m W F)
      (liftInverseVectorStep Q m' (W ∘ liftZeroExtend U) G) := by
  refine ⟨step_jets h hf, ?_, ?_, ?_⟩
  · intro j x y hxy
    have ha : ∀ k ∈ (A : Set I), x k = y k :=
      fun k hk => hxy k (h.cov_score (h.arg_cov hk))
    change -(∑ i, coordDeriv i W x * gaussianG1 P m F x i j) =
      -(∑ i, coordDeriv i W y * gaussianG1 P m F y i j)
    apply congrArg Neg.neg
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ D
    · have hs : coordDeriv i W x = coordDeriv i W y := h.score i hi hxy
      have hg : gaussianG1 P m F x i j = gaussianG1 P m F y i j := wedge_depends hf i j ha
      rw [hs, hg]
    · rw [wedge_zero h hf x i j (Or.inl hi), wedge_zero h hf y i j (Or.inl hi),
        mul_zero, mul_zero]
  · intro z j hj
    have hj' : j ∉ D := fun hd => hj (h.cov_score hd)
    unfold liftInverseVectorStep
    simp only [wedge_zero h hf z _ j (Or.inr hj'), mul_zero, sum_const_zero, neg_zero]
  · intro z j
    unfold liftInverseVectorStep
    congr 1
    rw [sum_patch U _ (fun i hi => by
      rw [wedge_zero h hf z i j (Or.inl (fun hd => hi (h.score_patch (h.cov_score hd)))),
        mul_zero])]
    apply sum_congr rfl
    intro i _
    rw [← wedge_agree h hf z i j]
    by_cases hi : (i : I) ∈ D
    · rw [score_agree h z i hi]
    · rw [wedge_zero h hf z i j (Or.inl hi), mul_zero, mul_zero]

end
end SigmaModel.LiftVectorPatchTools
