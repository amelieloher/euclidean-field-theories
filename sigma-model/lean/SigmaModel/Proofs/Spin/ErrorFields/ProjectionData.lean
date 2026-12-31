module

public import SigmaModel.Proofs.Spin.ErrorFields.ChartSource
public import SigmaModel.Proofs.Spin.ErrorFields.ProjectedInverse
public import SigmaModel.Proofs.Spin.ErrorFields.FieldProjection
public import SigmaModel.Proofs.Spin.Prediction.Coordinates

/-!
# Local estimates for the projected transferred field (L3574–L3591).
-/

public section

namespace SigmaModel.SpinErrorFieldsBounds

open MeasureTheory Bg SpinContraction SpinDivergence SpinPredictionBounds
open scoped ENNReal NNReal RealInnerProductSpace

/-- The source estimates used in the projected inverse. -/
structure SourceData (S : Type) [Fintype S] [DecidableEq S] (n l : ℕ) (g : ℝ) where
  test : (S → Amb n) → Tensor n l
  row : S → ℝ
  weight : S → ℝ
  valueBound : ℝ
  rowMass : ℝ
  rowBound : ℝ
  valueBound_nonneg : 0 ≤ valueBound
  rowBound_nonneg : 0 ≤ rowBound
  smooth : SpinCOne test
  value : ∀ q : Config S n, ‖test (ambientConfig q)‖ ≤ valueBound
  weight_nonneg : ∀ y, 0 ≤ weight y
  weight_le_one : ∀ y, weight y ≤ 1
  mass : ∑ y, row y = 1
  abs_mass : ∑ y, |row y| ≤ rowMass
  row_bound : ∀ y, |row y| ≤ rowBound * weight y
  derivative : ∀ q : Config S n, ∀ y, spinSiteDeriv test q y ≤
    ENNReal.ofReal (valueBound * weight y)
  remainder : ∀ q : Config S n, ∀ y, spinSiteDeriv (test - spinLinear l row) q y ≤
    ENNReal.ofReal (g * weight y)

variable {S X : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
  {n l : ℕ} {g : ℝ}

/-- The chart source and its component derivatives. -/
theorem SourceData.coordinate_bound (D : SourceData S n l g)
    (e : Sph n) (σ : ℝ) (hg : 0 ≤ g) (hσ : 0 < σ)
    (hsmall : g * (2*σ^20) ≤ 1/2) (ι : S → X) (hinj : Function.Injective ι)
    (V : ℝ) (hV : 0 ≤ V)
    (hv : ∀ (z v : X × Fin n → ℝ) (x : X),
      let q := spinChartReadAmbient e g σ z
      let d := fderiv ℝ (fun w => (spinChartReadAmbient e g σ w x : Amb n)) z v
      inner ℝ (q x : Amb n) d = 0 ∧ ‖d‖ ≤ V * |g| * ‖LiftFlatScore.siteVector x v‖) :
    let f := fun j z => D.test (fun y => spinChartReadAmbient e g σ z (ι y)) j
    ∀ j, ContDiff ℝ 1 (f j) ∧ (∀ z, |f j z| ≤ D.valueBound) ∧
      ∀ z i, |coordDeriv i (f j) z| ≤ V*g*D.valueBound := by
  intro f j
  let π := EuclideanSpace.proj (𝕜 := ℝ) j
  have hc : SpinCOne (fun q => D.test q j) := by
    obtain ⟨U,hU,hF,hmem⟩ := D.smooth
    exact ⟨U,hU,π.contDiff.comp_contDiffOn hF,hmem⟩
  have hd (q : Config S n) (y : S) :
      spinSiteDeriv (fun q => D.test q j) q y ≤ spinSiteDeriv D.test q y := by
    have hdiff := SpinGrouped.cOne_diff D.smooth q
    unfold spinSiteDeriv
    refine iSup_le fun v => iSup_le fun hv => iSup_le fun ht => ?_
    apply le_trans _ (le_iSup_of_le v (le_iSup_of_le hv (le_iSup_of_le ht le_rfl)))
    apply ENNReal.ofReal_le_ofReal
    change ‖fderiv ℝ (π ∘ D.test) (ambientConfig q) (Pi.single y v)‖ ≤ _
    rw [fderiv_comp _ π.differentiableAt hdiff, π.fderiv]
    exact PiLp.norm_apply_le _ _
  obtain ⟨hf,hder⟩ := source_derivative_envelope e g σ hg hσ hsmall ι
    (fun q => D.test q j) hc (fun y => D.valueBound * D.weight y)
    (fun y => mul_nonneg D.valueBound_nonneg (D.weight_nonneg y))
    (fun q y => (hd q y).trans (D.derivative q y)) V hV hv
  refine ⟨hf, fun z => (PiLp.norm_apply_le _ _).trans (D.value _), fun z i => ?_⟩
  refine (hder z i).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hV hg)
  exact fibre_bound ι hinj _ (fun _ => D.valueBound) (fun _ => D.valueBound_nonneg)
    (fun y => mul_le_of_le_one_right D.valueBound_nonneg (D.weight_le_one y)) _

/-- The projected inverse uses the same finite field as the componentwise
divergence transfer. The leading term retains the radial profile. -/
theorem SourceData.projected_inverse_bound [AddCommGroup X]
    (D : SourceData S n l g) (T : Periods X) (o : X)
    (hn : 3 ≤ n) (hl : 1 ≤ l) (e : Sph n) (σ : ℝ)
    (hg : 0 ≤ g) (hσ : 0 < σ) (hsmall : g*(2*σ^20) ≤ 1/2)
    (ι : S → X) (hinj : Function.Injective ι)
    (hw : ∀ y, D.weight y ≤ spinDecay (T.dist (ι y) o))
    (V B C : ℝ) (hV : 0 ≤ V) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hproj : ∀ (e : Sph n) (v u : Amb n), ‖v‖ ≤ D.rowMass →
      |inner ℝ (fderiv ℝ (SpinLinearBounds.selectedHarmonic l) v u) (harmonic l e)| ≤
        C * ‖v-e‖ * ‖u‖)
    (hch : ∀ z : X × Fin n → ℝ, ∀ x : X,
      ‖(spinChartReadAmbient e g σ z x : Amb n)-e‖ ≤ B*g*∑ j : Fin n, |z (x,j)|)
    (hv : ∀ (z v : X × Fin n → ℝ) (x : X),
      let q := spinChartReadAmbient e g σ z
      let d := fderiv ℝ (fun w => (spinChartReadAmbient e g σ w x : Amb n)) z v
      inner ℝ (q x : Amb n) d = 0 ∧
        ‖d‖ ≤ V* |g| * ‖LiftFlatScore.siteVector x v‖)
    (P : Matrix (X × Fin n) (X × Fin n) ℝ) (m : X × Fin n → ℝ)
    (W : (X × Fin n → ℝ) → ℝ) (hP : P.PosDef) (hW : ContDiff ℝ 2 W)
    (s : X × Fin n → ℝ) (H : Matrix (X × Fin n) (X × Fin n) ℝ)
    (hs : ∀ z i, |coordDeriv i W z| ≤ s i)
    (hH : ∀ z i j, |coordDeriv j (coordDeriv i W) z| ≤ H i j)
    (a Bcov Cpoly K : ℝ) (ha : 0 ≤ a) (hBc : 0 ≤ Bcov)
    (hCp : 0 ≤ Cpoly) (hK : 0 ≤ K) (hKsmall : K ≤ 1/2)
    (hrow : ∀ i, ∑ j, Real.exp (a*T.dist i.1 j.1)* |P i j| ≤ Bcov)
    (hpoly : ∀ d ≥ 0, (1+d)^10 ≤ Cpoly * Real.exp (a*d))
    (hN : ∀ i, ∑ j, |spinInverseEnvelope P s H i j| ≤ K)
    (J : ℕ) (z : X × Fin n → ℝ) (i : X × Fin n) :
    let f := fun j w => D.test (fun y => spinChartReadAmbient e g σ w (ι y)) j
    let b := fun j : X × Fin n =>
      C*D.rowBound*B * ∑ y ∈ Finset.univ.filter (fun y => ι y = j.1), |D.row y|
    |∑ j, (harmonic l e) j * spinInverse P m W (f j) J z i| ≤
      (V*g^2*Cpoly*Bcov*spinDecay (T.dist i.1 o)) *
        (1 + ∑ j, b j * (|m j| + |z j-m j| + Real.sqrt (P j j))) +
      Fintype.card (Fin l → Fin n) * (Bcov*(V*g*D.valueBound)*(2*K)) := by
  intro f b
  have hcoord := D.coordinate_bound e σ hg hσ hsmall ι hinj V hV hv
  obtain ⟨hf,hder⟩ := projected_chart_source hn hl e ι g σ hg hσ hsmall D.test D.smooth
    D.row D.weight D.weight_nonneg D.rowMass C D.rowBound B V hC D.rowBound_nonneg hB hV
    D.abs_mass D.mass D.row_bound hproj D.remainder hch hv
  let a₀ := fun i : X × Fin n => V*g^2 *
    ∑ y ∈ Finset.univ.filter (fun y => ι y = i.1), D.weight y
  have hsum : ∑ j, |P i j| * a₀ j ≤ V*g^2*Cpoly*Bcov*spinDecay (T.dist i.1 o) := by
    have h := weighted_row_decay T o P a Bcov Cpoly hCp hpoly hrow i
    calc
      _ ≤ ∑ j, |P i j| * (V*g^2*spinDecay (T.dist j.1 o)) := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact mul_le_mul_of_nonneg_left
          (fibre_bound ι hinj _ _ (fun x => decay_nonneg (Tools.dist_nonneg T x o)) hw _)
          (by positivity)
      _ = V*g^2 * ∑ j, |P i j| * spinDecay (T.dist j.1 o) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)
  have hpr (i : X × Fin n) : ∑ j, |P i j| ≤ Bcov :=
    (Finset.sum_le_sum fun j _ => le_mul_of_one_le_left (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg ha (Tools.dist_nonneg T i.1 j.1)))).trans (hrow i)
  have he : (fun z => ∑ j, (harmonic l (e : Amb n)) j * f j z) =
      fun z => inner ℝ (D.test (fun y => spinChartReadAmbient e g σ z (ι y))) (harmonic l e) := by
    funext z
    simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,f]
  have H' := projected_inverse_le P m W f (fun j => harmonic l (e : Amb n) j)
    hP hW (fun j => (hcoord j).1) D.valueBound (V*g*D.valueBound) Bcov K
    (mul_nonneg (mul_nonneg hV hg) D.valueBound_nonneg) hBc hK hKsmall s H hs hH
    (fun j => (hcoord j).2.2) (fun j => (hcoord j).2.1)
    (fun j => (PiLp.norm_apply_le _ _).trans_eq ((HarmonicNorm.proof n l (by omega) hl e).2))
    hpr hN a₀ b 1
    (fun i => mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => D.weight_nonneg y))
    (fun i => mul_nonneg (mul_nonneg (mul_nonneg hC D.rowBound_nonneg) hB)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)) zero_le_one
    (by rw [he]; exact hder) J z i
  refine H'.trans (add_le_add (mul_le_mul_of_nonneg_right hsum ?_) le_rfl)
  apply add_nonneg zero_le_one
  exact Finset.sum_nonneg fun j _ => mul_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg hC D.rowBound_nonneg) hB)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (by positivity)

/-- The projected gradient on the original period is bounded by the weighted
chords to the chosen output pole. -/
theorem SourceData.gradient_projection_le {G : Type} [Fintype G] [DecidableEq G]
    (D : SourceData S n l g) (hn : 3 ≤ n) (hl : 1 ≤ l) (hg : 0 ≤ g)
    (ι : S → G) (hinj : Function.Injective ι) (q : Config G n) (e : Sph n)
    (x : G) (C : ℝ) (hC : 0 ≤ C)
    (hproj : ∀ (e : Sph n) (v u : Amb n), ‖v‖ ≤ D.rowMass →
      |inner ℝ (fderiv ℝ (SpinLinearBounds.selectedHarmonic l) v u) (harmonic l e)| ≤
        C * ‖v - e‖ * ‖u‖)
    (w : G → ℝ) (hw : ∀ x, 0 ≤ w x) (hw' : ∀ y, D.weight y ≤ w (ι y)) :
    (spinSiteDeriv (fun v => inner ℝ (D.test (fun y => v (ι y))) (harmonic l e)) q x).toReal ≤
      w x * (g + C * D.rowBound * ∑ y, |D.row y| * ‖(q (ι y) : Amb n)-e‖) := by
  let f := fun v => inner ℝ (D.test v) (harmonic l e)
  let Q : Config S n := fun y => q (ι y)
  let A := g + C * D.rowBound * ∑ y, |D.row y| * ‖(q (ι y) : Amb n)-e‖
  have hA : 0 ≤ A := add_nonneg hg (mul_nonneg (mul_nonneg hC D.rowBound_nonneg)
    (Finset.sum_nonneg fun _ _ => by positivity))
  have hF : SpinCOne f := by
    simpa [f] using SpinGrouped.project_cOne D.test D.smooth 0 (harmonic l e)
  have hd (y : S) : spinSiteDeriv f Q y ≤ ENNReal.ofReal (A * D.weight y) := by
    refine (projected_site_bound hC hproj hn hl D.row D.abs_mass D.mass
      D.test D.smooth Q e y _ (mul_nonneg hg (D.weight_nonneg y)) (D.remainder Q y)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ g*D.weight y + C*(D.rowBound*D.weight y)*∑ t, |D.row t| *  ‖(Q t : Amb n)-e‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (D.row_bound y) hC)
          (Finset.sum_nonneg fun _ _ => by positivity))
      _ = _ := by dsimp [A,Q]; ring
  have hh := siteDeriv_restrict_le ι f hF q x (fun y => A*D.weight y)
    (fun y => mul_nonneg hA (D.weight_nonneg y)) hd
  have hsum : ∑ y ∈ Finset.univ.filter (fun y => ι y=x), A*D.weight y ≤ A*w x := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (fibre_bound ι hinj _ w hw hw' x) hA
  have hh' := hh.trans (ENNReal.ofReal_le_ofReal hsum)
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh'
  rw [ENNReal.toReal_ofReal (mul_nonneg hA (hw x)), mul_comm A] at h
  exact h

end SigmaModel.SpinErrorFieldsBounds



