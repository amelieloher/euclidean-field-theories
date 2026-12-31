module

public import SigmaModel.Proofs.Exp.WeightFactor.ChartPair
public import SigmaModel.Proofs.Exp.WeightFactor.AffineRotation
public import SigmaModel.Proofs.Exp.WeightFactor.MeanActual
public import SigmaModel.Proofs.Exp.WeightFactor.UniformJets

/-! # Uniform affine and mean perturbations on the fixed read region (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

variable {n j : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {X₀ : StepOn ℝ n G G'} {B : Finset G'} {m : Finset (Mark G G')} {K w u Kc : ℝ}

/-- The additional fixed-region inputs for the affine and covariance readouts. -/
structure RegularChart (X₀ : StepOn ℝ n G G') (B : Finset G') (m : Finset (Mark G G'))
    (j : ℕ) (K w u Kc : ℝ) (Ag : ℕ → ℝ) extends ChartPair X₀ j K w where
  regular : X.g.IsRegular Ag
  regular' : Y.g.IsRegular Ag
  coarse : X.T.IsCoarse X.g X.T'
  coarse' : Y.T.IsCoarse Y.g Y.T'
  tolerance : t ≤ 1
  scaleU : X.u = u
  scaleU' : X.u' = w
  scaleK : X.Kc = Kc
  cov : ∀ x y, ‖X.covK B m x y‖ ≤ K ∧ ‖Y.covK B m x y‖ ≤ K ∧
    ‖X.covK B m x y - Y.covK B m x y‖ ≤ K*t

namespace RegularChart

variable {Ag : ℕ → ℝ}
local notation "P" => RegularChart X₀ B m j K w u Kc Ag
local notation "E" => (Fin j → ℝ)

@[expose] noncomputable def state (p : P) (z : E) : StepState n G G' :=
  p.toChartPair.state B m z

/-- Common finite budgets for all affine-source rows and for their differences. -/
theorem affine_pairs (r : ℕ) (hK : 0 ≤ K) (hu : 0 < u) (hw : 0 < w)
    (hwU : w ≤ 2*u) (hw' : 8*w ≤ 1) (hKc : 1 ≤ Kc) (hj : j ≤ 8) (hr : r ≤ 8) :
    ∃ A L : ℝ, 0 ≤ A ∧ 0 ≤ L ∧ ∀ (p : P) (h : RowOf G ⊕ G'),
      h ∈ ((Finset.univ ×ˢ X₀.edges B).disjSum B) →
      LiftFlatScore.JetAt r (fun z => p.X.affine (p.state z) h) 0 A ∧
      LiftFlatScore.JetAt r (fun z => p.Y.affine (p.state z) h) 0 A ∧
      LiftFlatScore.JetAt r (fun z => p.X.affine (p.state z) h-p.Y.affine (p.state z) h) 0
        (L*p.t) := by
  classical
  obtain ⟨C,hC,hAffine⟩ := affine_rotation_difference n
  let M := 4+C*Kc*u
  let N := (X₀.edges B).card
  let N' := (X₀.T'.bondsIn B).card
  let Nf := (X₀.fixed B m).card
  let F : ℝ := (1+N)*(K*M)+2*N'*(K*((1+N')*(K*M)))+Nf*(K*M)
  let L : ℝ := N*M+2*N'*((1+N')*(K*M)+K*(N'*M))+Nf*M
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨F+L,L,by positivity,hL,?_⟩
  intro p h hh
  have hScaleU : 0 < p.X.u := by rw [p.scaleU]; exact hu
  have hScaleU' : 0 < p.X.u' := by rw [p.scaleU']; exact hw
  have hA : ∀ i y v, ‖Matrix.toEuclideanLin (p.A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      p.X.u'*‖v‖ := by rw [p.scaleU']; exact p.unit
  -- The parametrized state uses the original base configuration of the rotations.
  let s₀ : StepState n G G' := ⟨B,m,p.V,p.q⟩
  have H := hAffine p.X p.Y s₀ j r p.A K p.t M Ag p.common p.kernels p.regular p.regular'
    p.coarse p.coarse' hK p.nonneg
    (by dsimp [M]; linarith [mul_nonneg (by positivity : 0 ≤ C*Kc) hu.le])
    (by rw [p.scaleK,p.scaleU]; dsimp [M]; linarith)
    hScaleU hScaleU' (by rw [p.scaleU,p.scaleU']; exact hwU)
    (by rw [p.scaleU']; exact hw') (by rw [p.scaleK]; exact hKc) hj hr hA h
    (by rw [p.geometry.edges]; exact hh)
  have hF' : affineAmplitude p.X s₀ K M = F := by
    simp only [affineAmplitude,s₀,p.geometry.edges,p.geometry.coarse,p.geometry.fixed,F,N,N',Nf]
  have hL' : affineDifferenceAmplitude p.X s₀ K M p.t = L*p.t := by
    simp only [affineDifferenceAmplitude,s₀,p.geometry.edges,p.geometry.coarse,p.geometry.fixed,
      L,N,N',Nf]
    ring
  have hleft : LiftFlatScore.JetAt r (fun z => p.X.affine (p.state z) h) 0 F := by
    simpa only [hF',state,ChartPair.state,ChartPair.output,varyingState,s₀] using H.1
  have hdiff : LiftFlatScore.JetAt r
      (fun z => p.X.affine (p.state z) h-p.Y.affine (p.state z) h) 0 (L*p.t) := by
    simpa only [hL',state,ChartPair.state,ChartPair.output,varyingState,s₀] using H.2
  refine ⟨hleft.mono (by linarith),?_,hdiff⟩
  have H' := hleft.sub hdiff
  have he : (fun z => p.Y.affine (p.state z) h) =
      fun z => p.X.affine (p.state z) h -
        (p.X.affine (p.state z) h-p.Y.affine (p.state z) h) := by funext z; abel
  rw [he]
  exact H'.mono (by linarith [mul_le_of_le_one_right hL p.tolerance])

end RegularChart
end SigmaModel.WeightFactor

