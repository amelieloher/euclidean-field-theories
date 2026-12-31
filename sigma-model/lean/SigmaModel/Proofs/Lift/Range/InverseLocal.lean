module

public import SigmaModel.Proofs.Lift.Range.GaussianLocal

/-! Radius propagation for the scalar inverse in LiftUncutRange (L3950, L4016). -/

public section

namespace SigmaModel.LiftRange

open Bg

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Local data for comparing two finite scalar inverses. The radius function assigns a distance
from the source to each coordinate. The common ball has radius `cap`. -/
structure InversePatch (ρ : I → ℝ) (R cap : ℝ) where
  P : Matrix I I ℝ
  Q : Matrix I I ℝ
  m : I → ℝ
  m' : I → ℝ
  W : (I → ℝ) → ℝ
  W' : (I → ℝ) → ℝ
  pos : P.PosDef
  pos' : Q.PosDef
  jets : HasPolynomialJets W
  jets' : HasPolynomialJets W'
  nonneg : 0 ≤ R
  range : ∀ i j, ρ j + R < ρ i → P i j = 0 ∧ Q i j = 0
  cov_eq : ∀ i j, ρ i ≤ cap → ρ j ≤ cap → P i j = Q i j
  mean_eq : ∀ i, ρ i ≤ cap → m i = m' i
  score_eq : ∀ i, ρ i + R ≤ cap → ∀ z z',
    Set.EqOn z z' {j | ρ j ≤ ρ i + R} →
      coordDeriv i W z = coordDeriv i W' z'

namespace InversePatch

variable {ρ : I → ℝ} {R cap : ℝ} (D : InversePatch ρ R cap)

omit [Fintype I] [DecidableEq I] in
private theorem depends_left {r : ℝ} {f g : (I → ℝ) → ℝ}
    (h : ∀ z z', Set.EqOn z z' {j | ρ j ≤ r} → f z = g z') :
    DependsOn f {j | ρ j ≤ r} := fun z z' hz =>
  (h z z' hz).trans (h z' z' (Set.eqOn_refl _ _)).symm

omit [Fintype I] [DecidableEq I] in
private theorem depends_right {r : ℝ} {f g : (I → ℝ) → ℝ}
    (h : ∀ z z', Set.EqOn z z' {j | ρ j ≤ r} → f z = g z') :
    DependsOn g {j | ρ j ≤ r} := fun z z' hz =>
  (h z z (Set.eqOn_refl _ _)).symm.trans (h z z' hz)

/-- The outer Gaussian step has zero coefficients beyond one covariance radius. -/
theorem gaussian_zero {r : ℝ} {f g : (I → ℝ) → ℝ}
    (hf : HasPolynomialJets f) (hg : HasPolynomialJets g)
    (h : ∀ z z', Set.EqOn z z' {j | ρ j ≤ r} → f z = g z')
    (i : I) (hi : r + R < ρ i) (z z' : I → ℝ) :
    gaussianG0 D.P D.m f z i = 0 ∧ gaussianG0 D.Q D.m' g z' i = 0 := by
  refine ⟨gaussianG0_zero_of_local _ D.pos D.m hf (depends_left h) z i ?_,
    gaussianG0_zero_of_local _ D.pos' D.m' hg (depends_right h) z' i ?_⟩
  · intro j hj
    exact (D.range i j (by change ρ j ≤ r at hj; linarith)).1
  · intro j hj
    exact (D.range i j (by change ρ j ≤ r at hj; linarith)).2

theorem gaussian_agree {r : ℝ} {f g : (I → ℝ) → ℝ}
    (hf : HasPolynomialJets f)
    (h : ∀ z z', Set.EqOn z z' {j | ρ j ≤ r} → f z = g z')
    (hcap : r + R ≤ cap) (i : I) (hi : ρ i ≤ r + R)
    {z z' : I → ℝ} (hz : Set.EqOn z z' {j | ρ j ≤ r + R}) :
    gaussianG0 D.P D.m f z i = gaussianG0 D.Q D.m' g z' i := by
  classical
  let U := Finset.univ.filter fun j => ρ j ≤ r + R
  have hU (j : I) : j ∈ U ↔ ρ j ≤ r + R := by simp [U]
  have hi' := (hU i).mpr hi
  apply gaussianG0_agree U D.pos.posSemidef D.pos'.posSemidef hf.1.continuous
    (i := ⟨i, hi'⟩)
  · intro a b hab
    apply h
    intro j hj
    apply hab
    exact (hU j).mpr (by change ρ j ≤ r at hj; linarith [D.nonneg])
  · intro j hj
    exact D.mean_eq j (((hU j).mp hj).trans hcap)
  · intro j hj
    exact hz ((hU j).mp hj)
  · intro j hj k hk
    exact D.cov_eq j k (((hU j).mp hj).trans hcap) (((hU k).mp hk).trans hcap)

private theorem step_jets (P : Matrix I I ℝ) (m : I → ℝ)
    {W f : (I → ℝ) → ℝ} (hW : HasPolynomialJets W) (hf : HasPolynomialJets f) :
    HasPolynomialJets (spinInverseStep P m W f) := by
  have h := Homotopy.jets_sum Finset.univ fun i (_ : i ∈ Finset.univ) =>
    Homotopy.jets_mul (Homotopy.jets_coordDeriv hW i) (Homotopy.jets_gaussianG0 P m hf i)
  have h' := Homotopy.jets_mul (Homotopy.jets_const (-1)) h
  convert h' using 1
  funext z
  simp [spinInverseStep, Finset.sum_apply]

private theorem step_agree {r : ℝ} {f g : (I → ℝ) → ℝ}
    (hf : HasPolynomialJets f) (hg : HasPolynomialJets g)
    (h : ∀ z z', Set.EqOn z z' {j | ρ j ≤ r} → f z = g z')
    (hcap : r + 2 * R ≤ cap) (z z' : I → ℝ)
    (hz : Set.EqOn z z' {j | ρ j ≤ r + 2 * R}) :
    spinInverseStep D.P D.m D.W f z = spinInverseStep D.Q D.m' D.W' g z' := by
  unfold spinInverseStep
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : ρ i ≤ r + R
  · rw [D.gaussian_agree hf h (by linarith [D.nonneg]) i hi
      (fun j hj => hz (by
        change ρ j ≤ r + R at hj
        change ρ j ≤ r + 2 * R
        linarith [D.nonneg])),
      D.score_eq i (by linarith) z z' (fun j hj => hz (by
        change ρ j ≤ ρ i + R at hj
        change ρ j ≤ r + 2 * R
        linarith))]
  · rw [(D.gaussian_zero hf hg h i (lt_of_not_ge hi) z z').1,
      (D.gaussian_zero hf hg h i (lt_of_not_ge hi) z z').2, mul_zero, mul_zero]

private theorem iterate_agree {r : ℝ} {f g : (I → ℝ) → ℝ}
    (hf : HasPolynomialJets f) (hg : HasPolynomialJets g)
    (h : ∀ z z', Set.EqOn z z' {j | ρ j ≤ r} → f z = g z') :
    ∀ k : ℕ, r + 2 * (k : ℝ) * R ≤ cap →
      let fₖ := (spinInverseStep D.P D.m D.W)^[k] f
      let gₖ := (spinInverseStep D.Q D.m' D.W')^[k] g
      HasPolynomialJets fₖ ∧ HasPolynomialJets gₖ ∧
        ∀ z z', Set.EqOn z z' {j | ρ j ≤ r + 2 * (k : ℝ) * R} → fₖ z = gₖ z' := by
  intro k
  induction k with
  | zero => simpa using (fun _ => ⟨hf, hg, h⟩ :
      r ≤ cap → HasPolynomialJets f ∧ HasPolynomialJets g ∧
        ∀ z z', Set.EqOn z z' {j | ρ j ≤ r} → f z = g z')
  | succ k ih =>
    intro hc
    have he : r + 2 * ((k + 1 : ℕ) : ℝ) * R = r + 2 * (k : ℝ) * R + 2 * R := by
      push_cast
      ring
    rw [he] at hc
    obtain ⟨hf', hg', h'⟩ := ih (by linarith [D.nonneg])
    simp only [Function.iterate_succ_apply', he]
    exact ⟨step_jets D.P D.m D.jets hf', step_jets D.Q D.m' D.jets' hg',
      fun z z' hz => D.step_agree hf' hg' h' hc z z' hz⟩

/-- The finite scalar inverse agrees on the common input ball and is supported there.
Only the radius of the source plus one Gaussian propagation and two radii per contraction
are charged. -/
theorem inverse_agree {r : ℝ} {f g : (I → ℝ) → ℝ}
    (hf : HasPolynomialJets f) (hg : HasPolynomialJets g)
    (h : ∀ z z', Set.EqOn z z' {j | ρ j ≤ r} → f z = g z')
    (J : ℕ) (hcap : r + (2 * (J : ℝ) + 1) * R ≤ cap)
    (z z' : I → ℝ) (hz : Set.EqOn z z' {j | ρ j ≤ cap}) (i : I) :
    spinInverse D.P D.m D.W f J z i = spinInverse D.Q D.m' D.W' g J z' i ∧
      (cap < ρ i → spinInverse D.P D.m D.W f J z i = 0) := by
  unfold spinInverse
  have aux (k : ℕ) (hk : k ∈ Finset.range (J + 1)) :
      r + 2 * (k : ℝ) * R + R ≤ cap := by
    have hkj : (k : ℝ) ≤ J := by
      exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    nlinarith [mul_le_mul_of_nonneg_right hkj D.nonneg]
  constructor
  · apply Finset.sum_congr rfl
    intro k hk
    have ha := aux k hk
    obtain ⟨hf', hg', h'⟩ := D.iterate_agree hf hg h k (by linarith [D.nonneg, ha])
    by_cases hi : ρ i ≤ r + 2 * (k : ℝ) * R + R
    · exact D.gaussian_agree hf' h' ha i hi fun j hj => hz (le_trans hj ha)
    · rw [(D.gaussian_zero hf' hg' h' i (lt_of_not_ge hi) z z').1,
        (D.gaussian_zero hf' hg' h' i (lt_of_not_ge hi) z z').2]
  · intro hi
    apply Finset.sum_eq_zero
    intro k hk
    have ha := aux k hk
    obtain ⟨hf', hg', h'⟩ := D.iterate_agree hf hg h k (by linarith [D.nonneg, ha])
    exact (D.gaussian_zero hf' hg' h' i (ha.trans_lt hi) z z').1

end InversePatch
end SigmaModel.LiftRange
