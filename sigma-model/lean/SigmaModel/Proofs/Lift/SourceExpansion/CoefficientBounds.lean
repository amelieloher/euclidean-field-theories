module

public import SigmaModel.Proofs.Lift.SourceExpansion.StepKernels
public import SigmaModel.Proofs.Lift.SourceExpansion.LocalizedPolynomial
public import SigmaModel.Proofs.Lift.SourceExpansion.VelocityPolynomials

/-!
# Weighted source polynomials for LiftSourceExpansion (L4026–L4042)

The uniform coefficient sums precede the jet constant and the stiffness
threshold.
-/

public section

namespace SigmaModel.LiftSource

open MvPolynomial Bg Classical
open scoped Matrix

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

@[expose] def sourceRho (Y : Coarse D) : Fine D ⊕ Coarse D → ℝ :=
  Sum.elim (fun x => fullPrediction D x Y) (Pi.single Y 1)

@[expose] def rawSource₀ (e : Sph n) (α : LiftLabel (Coarse D) n) :
    MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ :=
  direction (stepQuadratic D) (velocity₁ e (planeGenerator α.2) (sourceRho D α.1))

@[expose] def rawSource₁ (e : Sph n) (α : LiftLabel (Coarse D) n)
    (U : Fine D → MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ) :
    MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ :=
  direction (stepQuadratic D) (velocity₂ e (planeGenerator α.2) (sourceRho D α.1)) +
    direction (∑ x, U x) (velocity₀ e (planeGenerator α.2) (sourceRho D α.1))

theorem sourceRho_decay {a B ε : ℝ} (hB : 1 ≤ B) (h : StepKernelBounds D a B ε)
    (Y : Coarse D) (s : Fine D ⊕ Coarse D) :
    |sourceRho D Y s| ≤ B * Real.exp (-a * stepDist D s (Sum.inr Y)) := by
  cases s with
  | inl x => exact h.prediction x Y
  | inr Z =>
    change |(Pi.single Y (1 : ℝ) : Coarse D → ℝ) Z| ≤ _
    by_cases hz : Z = Y
    · subst Z
      rw [Pi.single_eq_same, abs_one, show stepDist D (.inr Y) (.inr Y) = 0 from
        sourceDist_self (liftAux L D.strength) D.grid 0 _, mul_zero, Real.exp_zero, mul_one]
      exact hB
    · rw [Pi.single_eq_of_ne hz, abs_zero]
      positivity [zero_le_one.trans hB]

theorem sourceRho_bound {a B ε : ℝ} (ha : 0 ≤ a) (hB : 1 ≤ B)
    (h : StepKernelBounds D a B ε) (Y : Coarse D) (s : Fine D ⊕ Coarse D) :
    |sourceRho D Y s| ≤ B := (sourceRho_decay D hB h Y s).trans
  (mul_le_of_le_one_right (zero_le_one.trans hB) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sourceDist_nonneg _ _ _ _ _))))

theorem weight_eq {φ : ℝ → ℝ} {A : ℕ → ℝ} (hg : D.grid.IsRegular A)
    (hgrid : D.grid = ordinaryGrid φ L) (a : ℝ) (Y : Coarse D)
    (i : D.InputCoord ⊕ D.OutputCoord) :
    D.polyWeight a Y i = Real.exp (a * stepDist D (labelSite i) (Sum.inr Y)) := by
  let X := liftAux L D.strength
  have hT : (X.per 0).IsCoarse D.grid (X.per 1) := by
    rw [hgrid]
    exact LiftFlat.auxiliary_compatible φ L _
  cases i with
  | inl i =>
    change Real.exp (a * X.liftParentDist D.grid 0 i.1 Y) =
      Real.exp (a * sourceDist X D.grid 0 (Sum.inl i.1) (Sum.inr Y))
    rw [sourceDist_mixed X D.grid 0 hT]
  | inr i =>
    change Real.exp (a * L * (X.per 1).dist i.1 Y) =
      Real.exp (a * sourceDist X D.grid 0 (Sum.inr i.1) (Sum.inr Y))
    rw [sourceDist_coarse X D.grid 0 hg.lawful hT,
      show D.grid.side = L by rw [hgrid]; rfl]
    ring_nf

private theorem quadRow_budget {a B ε : ℝ} (h : StepKernelBounds D a B ε)
    (i : D.InputCoord ⊕ D.OutputCoord) :
    let H := jointTensor (n := n) (jointQuadratic D.fullKinetic D.chart.avg)
    liftPolyNorm (fun j => Real.exp (a * stepDist D (labelSite j) (labelSite i)))
      (quadraticRow H i) ≤ B := by
  intro H
  let w (j : D.InputCoord ⊕ D.OutputCoord) := Real.exp (a * stepDist D (labelSite j) (labelSite i))
  have hw (j) : 0 ≤ w j := (Real.exp_pos _).le
  have hi : w i = 1 := by
    change Real.exp (a * stepDist D (labelSite i) (labelSite i)) = 1
    rw [show stepDist D (labelSite i) (labelSite i) = 0 from sourceDist_self _ _ _ _,
      mul_zero, Real.exp_zero]
  refine (quadraticRow_norm H w hw i).trans ?_
  rw [hi]
  have hh : ∑ j, |H i j| * w j ≤ B := by
    have he : (∑ j, |H i j| * w j) =
        ∑ j, Real.exp (a * stepDist D (labelSite i) (labelSite j)) * ‖H i j‖ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      change |H i j| * Real.exp (a * stepDist D (labelSite j) (labelSite i)) =
        Real.exp (a * stepDist D (labelSite i) (labelSite j)) * ‖H i j‖
      rw [show stepDist D (labelSite j) (labelSite i) = stepDist D (labelSite i) (labelSite j) from
        sourceDist_symm _ _ _ _ _, Real.norm_eq_abs]
      ring
    rw [he, jointTensor_row_mass]
    exact h.quadRows _
  have hb : 0 ≤ B := (Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (hw j))).trans hh
  calc
    _ ≤ 1 / 2 * B := mul_le_mul_of_nonneg_left hh (by norm_num)
    _ ≤ _ := mul_le_of_le_one_left hb (by norm_num)

theorem quadratic_unweighted {a B ε : ℝ} (ha : 0 ≤ a) (h : StepKernelBounds D a B ε) :
    liftPolyNorm (fun _ => 1) (stepQuadratic D) ≤
      (Fintype.card (D.InputCoord ⊕ D.OutputCoord) : ℝ) * B := by
  unfold stepQuadratic quadraticPoly
  refine (LiftFlat.polyNorm_sum _ (fun _ => zero_le_one) _ _).trans ?_
  calc
    _ ≤ ∑ _ : D.InputCoord ⊕ D.OutputCoord, B := Finset.sum_le_sum fun i _ =>
      (LiftFlat.polyNorm_mono (fun _ => zero_le_one) (fun j => Real.one_le_exp
        (mul_nonneg ha (sourceDist_nonneg _ _ _ _ _))) _).trans (quadRow_budget D h i)
    _ = _ := by simp [nsmul_eq_mul]

theorem rawSource_degrees (e : Sph n) (α : LiftLabel (Coarse D) n)
    (U : Fine D → MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ)
    (hU : ∀ x, (U x).totalDegree ≤ 4) :
    (rawSource₀ D e α).totalDegree ≤ 2 ∧ (rawSource₁ D e α U).totalDegree ≤ 3 := by
  have hQ : (stepQuadratic D).totalDegree ≤ 2 := quadraticPoly_degree _
  have hUt : (∑ x, U x).totalDegree ≤ 4 := LiftFlat.degree_sum_le _ _ _ (fun x _ => hU x)
  have hv := velocityDegrees e (planeGenerator α.2) (sourceRho D α.1)
  refine ⟨degree_direction _ _ 2 1 (by decide) hQ (fun i => (hv i).2.1), ?_⟩
  exact (totalDegree_add _ _).trans (max_le
    (degree_direction _ _ 2 2 (by decide) hQ (fun i => (hv i).2.2))
    (degree_direction _ _ 4 0 (by decide) hUt (fun i => (hv i).1)))

/-- The source coefficients have a uniform weighted sum, even though the
auxiliary period grows with the stiffness. -/
theorem source_coefficients {φ : ℝ → ℝ} {A : ℕ → ℝ}
    (hg : D.grid.IsRegular A) (hgrid : D.grid = ordinaryGrid φ L)
    {a B C ε : ℝ} (ha : 0 < a) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hker : StepKernelBounds D (16 * a) B ε) (e : Sph n) (α : LiftLabel (Coarse D) n)
    (hA : ‖planeGenerator α.2‖ ≤ 1)
    (U : Fine D → MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ)
    (hU : ∀ x, (U x).totalDegree ≤ 4 ∧
      liftPolyNorm (D.polyWeight (16 * a) (D.chart.parent x)) (U x) ≤ C) :
    let N := ((n : ℝ) + 1) ^ 3 * B
    let J := ((n : ℝ) + 1) * (1 + Real.exp (a * L))
    let S := (n : ℝ) * (1 + Real.exp (a * L)) * DriftHighPrediction.latticeExpSum a
    let T := Real.exp (2 * a * L) * DriftHighPrediction.latticeExpSum a
    liftPolyNorm (D.polyWeight a α.1) (centeredPoly e D.chart.parent (rawSource₀ D e α)) +
      liftPolyNorm (D.polyWeight a α.1) (centeredPoly e D.chart.parent (rawSource₁ D e α U)) ≤
      2 * J ^ 2 * (N * 2 * B * S) + 2 * J ^ 3 * (N * 2 * B * S + N * 4 * C * T) := by
  intro N J S T
  let X := liftAux L D.strength
  let d := stepDist D
  let Y : Fine D ⊕ Coarse D := Sum.inr α.1
  let w (s : Fine D ⊕ Coarse D) := Real.exp (a * d s Y)
  let ρ := sourceRho D α.1
  let P := planeGenerator α.2
  let V₀ := velocity₀ e P ρ
  let V₁ := velocity₁ e P ρ
  let V₂ := velocity₂ e P ρ
  let H := jointTensor (n := n) (jointQuadratic D.fullKinetic D.chart.avg)
  have hT : (X.per 0).IsCoarse D.grid (X.per 1) := by
    rw [hgrid]
    exact LiftFlat.auxiliary_compatible φ L _
  have hside : D.grid.side = L := by rw [hgrid]; rfl
  have hmass : ∑ i : D.InputCoord ⊕ D.OutputCoord, Real.exp (-a * d (labelSite i) Y) ≤ S := by
    rw [Fintype.sum_sum_type]
    rw [Fintype.sum_prod_type (α₁ := Fine D) (α₂ := Fin n),
      Fintype.sum_prod_type (α₁ := Coarse D) (α₂ := Fin n)]
    change (∑ x : Fine D, ∑ _ : Fin n, Real.exp (-a * d (Sum.inl x) Y)) +
      (∑ z : Coarse D, ∑ _ : Fin n, Real.exp (-a * d (Sum.inr z) Y)) ≤ S
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hf := sourceDist_fine_mass X D.grid 0 hg.lawful hT ha α.1
    have hc := sourceDist_coarse_mass X D.grid 0 hg.lawful hT ha α.1
    rw [hside] at hf
    calc
      _ ≤ (n : ℝ) * (Real.exp (a * L) * DriftHighPrediction.latticeExpSum a) +
          n * DriftHighPrediction.latticeExpSum a :=
        add_le_add (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
      _ = _ := by dsimp [S]; ring
  have hmass' : ∑ x, Real.exp (-a * d (Sum.inr (D.chart.parent x)) Y) ≤ T := by
    have hh := sourceDist_parent_mass X D.grid 0 hg.lawful hT ha α.1
    rw [hside] at hh
    exact hh
  have hN : 0 ≤ N := by dsimp [N]; positivity [zero_le_one.trans hB]
  have hB₀ := zero_le_one.trans hB
  have hv' (k : ℕ) (V : (D.InputCoord ⊕ D.OutputCoord) →
      MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ)
      (hv : ∀ i z, liftPolyNorm (fun j => Real.exp (a * d (labelSite j) z)) (V i) ≤
        ((n : ℝ) + 1) ^ 3 * |ρ (labelSite i)| *
          Real.exp (a * d (labelSite i) z) ^ k) :
      ∀ i z, liftPolyNorm (fun j => Real.exp (a * d (labelSite j) z)) (V i) ≤
        N * Real.exp (-(16 * a) * d (labelSite i) Y) *
          Real.exp (a * d (labelSite i) z) ^ k := by
    intro i z
    refine (hv i z).trans ?_
    have hh := sourceRho_decay D hB hker α.1 (labelSite i)
    dsimp [N]
    calc
      _ ≤ (((n : ℝ) + 1) ^ 3 * (B * Real.exp (-(16 * a) * d (labelSite i) Y))) *
          Real.exp (a * d (labelSite i) z) ^ k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) (by positivity)
      _ = _ := by ring
  have hv₀ := hv' 0 V₀ (fun i z => by
    simpa only [pow_zero, mul_one, Function.comp_def, V₀] using
      (velocityNorms e P hA ρ (fun s => Real.exp (a * d s z))
        (fun _ => (Real.exp_pos _).le) i).1)
  have hv₁ := hv' 1 V₁ (fun i z => by
    simpa only [pow_one, Function.comp_def, V₁] using
      (velocityNorms e P hA ρ (fun s => Real.exp (a * d s z))
      (fun _ => (Real.exp_pos _).le) i).2.1)
  have hv₂ := hv' 2 V₂ (fun i z => (velocityNorms e P hA ρ (fun s => Real.exp (a * d s z))
      (fun _ => (Real.exp_pos _).le) i).2.2)
  have hdegree := velocityDegrees e P ρ
  have hquad (i : D.InputCoord ⊕ D.OutputCoord) :
      (quadraticRow H i).totalDegree ≤ 2 ∧
        liftPolyNorm (fun j => Real.exp (16 * a * d (labelSite j) (labelSite i)))
          (quadraticRow H i) ≤ B :=
    ⟨quadraticRow_degree _ _, quadRow_budget D hker i⟩
  have hU' (x : Fine D) : (U x).totalDegree ≤ 4 ∧
      liftPolyNorm (fun j => Real.exp (16 * a * d (labelSite j) (Sum.inr (D.chart.parent x))))
        (U x) ≤ C := by
    refine ⟨(hU x).1, ?_⟩
    have he := funext (weight_eq D hg hgrid (16 * a) (D.chart.parent x))
    rw [← he]
    exact (hU x).2
  let hloc := fun {J : Type} [Fintype J] =>
    localized_direction (J := J) d (sourceDist_nonneg X D.grid 0)
      (sourceDist_symm X D.grid 0) (sourceDist_triangle X D.grid 0)
      (labelSite (X := Fine D) (Y := Coarse D) (n := n))
  have h₀ := hloc labelSite Y a B N ha hB₀ hN (quadraticRow H) V₁ 2 1
    (by decide) (by decide) (by decide) hquad (fun i => (hdegree i).2.1) hv₁
  have h₁ := hloc labelSite Y a B N ha hB₀ hN (quadraticRow H) V₂ 2 2
    (by decide) (by decide) (by decide) hquad (fun i => (hdegree i).2.2) hv₂
  have h₂ := hloc (fun x => Sum.inr (D.chart.parent x)) Y a C N ha hC hN U V₀ 4 0
    (by decide) (by decide) (by decide) hU' (fun i => (hdegree i).1) hv₀
  have h₀' : liftPolyNorm (w ∘ labelSite) (rawSource₀ D e α) ≤ N * 2 * B * S :=
    h₀.trans (mul_le_mul_of_nonneg_left hmass (by positivity))
  have h₁' : liftPolyNorm (w ∘ labelSite) (rawSource₁ D e α U) ≤ N * 2 * B * S + N * 4 * C * T :=
    (LiftFlat.polyNorm_add _ (fun _ => (Real.exp_pos _).le) _ _).trans
      (add_le_add (h₁.trans (mul_le_mul_of_nonneg_left hmass (by positivity)))
        (h₂.trans (mul_le_mul_of_nonneg_left hmass' (by positivity))))
  have hparent (x : Fine D) : w (Sum.inr (D.chart.parent x)) ≤
      Real.exp (a * L) * w (Sum.inl x) := by
    dsimp only [w]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hd : d (Sum.inr (D.chart.parent x)) Y ≤
        d (Sum.inr (D.chart.parent x)) (Sum.inl x) + d (Sum.inl x) Y :=
      sourceDist_triangle X D.grid 0 _ _ _
    have hsym : d (Sum.inr (D.chart.parent x)) (Sum.inl x) =
        d (Sum.inl x) (Sum.inr (D.chart.parent x)) := sourceDist_symm X D.grid 0 _ _
    rw [hsym] at hd
    have hn : d (Sum.inl x) (Sum.inr (D.chart.parent x)) ≤ (L : ℝ) :=
      (sourceDist_parent X D.grid 0 hg.lawful hT x).trans_eq (by rw [hside])
    linarith [mul_le_mul_of_nonneg_left hd ha.le, mul_le_mul_of_nonneg_left hn ha.le]
  have hdegree' := rawSource_degrees D e α U (fun x => (hU x).1)
  have hT₀ : 1 ≤ Real.exp (a * L) := Real.one_le_exp (by positivity)
  rw [funext (weight_eq D hg hgrid a α.1)]
  exact add_le_add
    ((centeredPoly_norm e D.chart.parent _ 2 hdegree'.1 w (fun _ => (Real.exp_pos _).le)
      _ hT₀ hparent).trans (mul_le_mul_of_nonneg_left h₀' (by positivity)))
    ((centeredPoly_norm e D.chart.parent _ 3 hdegree'.2 w (fun _ => (Real.exp_pos _).le)
      _ hT₀ hparent).trans (mul_le_mul_of_nonneg_left h₁' (by positivity)))

end
end SigmaModel.LiftSource

