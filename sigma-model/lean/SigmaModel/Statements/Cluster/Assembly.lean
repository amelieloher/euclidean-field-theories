module

public import SigmaModel.Statements.Cluster.Reversal

/-!
# Assembly of u.s1415.reversal
L6169–L6177. The finite sum changes variables by the component flip.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

theorem screenReversal_assembly (energy : ScreenLabelEnergy.Stmt)
    (increment : ScreenIncrement.Stmt) (symmetry : ScreenPosteriorSymmetry.Stmt)
    (independent : ScreenCellIndependence.Stmt) (sign : ScreenCellMeanFlip.Stmt) :
    ScreenReversal.Stmt := by
  intro n a b t w S _ _ _ _ hn htorus β o η e σ J x y hdisconnect
  let C := screenCorners (screenOwner a b o S x)
  let D := screenCorners (screenOwner a b o S y)
  let F : ScreenLabels (Site a b) → ℝ := screenLogWeight hn β o S η σ
  let W := screenIncrement e F
  let moment : ScreenLabels (Site a b) → ℝ := fun g =>
    ∫ q, screenSpinProduct hn x y q ∂(screenSpinFiber hn β o S η σ g)
  change (∑ g, screenPosteriorWeight W J g * moment g) = 0
  change ¬ screenConnects screenUnitBall J C D at hdisconnect
  obtain ⟨hleft, hcells⟩ := energy n a b t w S hn htorus β o η σ
  have hlegal := htorus
  obtain ⟨_, ha, hb, _, _⟩ := hlegal
  obtain ⟨_, hshift, hlocal, _⟩ :=
    increment a b (by omega) (by omega) e F hleft hcells
  obtain ⟨T, hT, hweight⟩ := symmetry screenUnitBall W hshift hlocal J C
  have howners : screenOwner a b o S x ≠ screenOwner a b o S y := by
    intro h
    have hc : screenOwner a b o S x ∈ C := by simp [C, screenCorners]
    have hd : screenOwner a b o S x ∈ D := by simp [h, D, screenCorners]
    exact hdisconnect ⟨_, hc, _, hd, Relation.ReflTransGen.refl⟩
  have hfirst (g : ScreenLabels (Site a b)) (v : Site a b) (hv : v ∈ C) :
      T g v = 1 + g v := by
    rw [hT]
    have h : ∃ z ∈ C, screenConnected screenUnitBall J z v :=
      ⟨v, hv, Relation.ReflTransGen.refl⟩
    simp [screenFlip, h]
  have hsecond (g : ScreenLabels (Site a b)) (v : Site a b) (hv : v ∈ D) :
      T g v = g v := by
    rw [hT]
    have h : ¬ ∃ z ∈ C, screenConnected screenUnitBall J z v := by
      rintro ⟨z, hz, hconn⟩
      exact hdisconnect ⟨z, hz, v, hv, hconn⟩
    simp [screenFlip, h]
  have hmoment (g : ScreenLabels (Site a b)) : moment (T g) = -moment g := by
    have hx := sign n a b t w S hn htorus β o η σ g (T g) x true
      (by simpa using hfirst g)
    have hy := sign n a b t w S hn htorus β o η σ g (T g) y false
      (by simpa using hsecond g)
    dsimp [moment]
    rw [independent n a b t w S hn htorus β o η σ (T g) x y howners,
      independent n a b t w S hn htorus β o η σ g x y howners, hx, hy]
    simp
  have hsum := Equiv.sum_comp T (fun g => screenPosteriorWeight W J g * moment g)
  simp only [hweight, hmoment, mul_neg, Finset.sum_neg_distrib] at hsum
  linarith

theorem screenConditionalReversal_assembly (reversal : ScreenReversal.Stmt)
    (law : ScreenSpinPosteriorLaw.Stmt) : ScreenConditionalReversal.Stmt := by
  intro n a b t w S _ _ _ _ hn htorus β o η e σ J x y hdisconnect _ hpos
  have hcontinuous : Continuous (screenSpinProduct hn x y : Config (Site t w) n → ℝ) := by
    unfold screenSpinProduct screenFirst
    fun_prop
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcontinuous.continuousOn
  have hbounded : ∃ M : ℝ, ∀ q, |screenSpinProduct hn x y q| ≤ M :=
    ⟨M, fun q => by simpa [Real.norm_eq_abs] using hM q (Set.mem_univ q)⟩
  obtain ⟨_, hintegral⟩ := law n a b t w S hn htorus β o η e σ J hpos
  rw [hintegral _ hcontinuous.measurable hbounded,
    reversal n a b t w S hn htorus β o η e σ J x y hdisconnect, zero_div]

end SigmaModel
