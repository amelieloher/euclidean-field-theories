module

public import SigmaModel.Proofs.Spin.ErrorFields.ProjectionData
public import SigmaModel.Proofs.Spin.ErrorFields.Weights
public import SigmaModel.Proofs.Spin.ErrorFields.Geometry
public import SigmaModel.Proofs.Spin.Grouped.Projection

/-!
# The projected transferred field on the joint law (L3586–L3591).
-/

public section

namespace SigmaModel.SpinErrorFieldsBounds

open MeasureTheory Bg SpinContraction SpinPredictionBounds SpinGrouped
open scoped ENNReal NNReal RealInnerProductSpace

/-- The analytic constants for a chart with the prescribed source. -/
structure ProjectionConstants where
  velocity : ℝ
  chord : ℝ
  harmonic : ℝ
  covariance : ℝ
  polynomial : ℝ
  rate : ℝ
  radial : ℝ
  moment : ℝ
  velocity_nonneg : 0 ≤ velocity
  chord_nonneg : 0 ≤ chord
  harmonic_nonneg : 0 ≤ harmonic
  covariance_nonneg : 0 ≤ covariance
  polynomial_nonneg : 0 ≤ polynomial
  rate_nonneg : 0 ≤ rate
  radial_nonneg : 0 ≤ radial
  moment_nonneg : 0 ≤ moment

variable {L r n l : ℕ} [NeZero L]
  {G G' : Type} [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G']

/-- Data of the auxiliary chart and the actual source on the lifted square. -/
structure LocalChart (S : Finset Lattice) where
  aux : SpinAuxiliary L r n
  grid : StepGrid
  T : Periods G
  T' : Periods G'
  o : Lattice
  outWindow : Finset Lattice
  b' : ℝ
  J : ℕ
  source : SourceData S n l (spinNoise aux.b)

namespace LocalChart

variable {S : Finset Lattice} (D : LocalChart (L := L) (r := r) (n := n) (l := l)
  (G := G) (G' := G') S)

@[expose] noncomputable def inputSite (y : S) : (spinAux L r).Grp 0 := inputLabel D.grid D.o y.1

@[expose] noncomputable def outerSite (y : (spinAux L r).Grp 0) : G :=
  D.T.proj (SpinAuxiliary.inputLift D.grid (D.grid.index D.o) y)

@[expose] noncomputable def output (q : Config G' n) : Config ((spinAux L r).Grp 1) n :=
  SpinAuxiliary.pullOutput D.T' (D.grid.index D.o) q

@[expose] noncomputable def pole (q : Config G' n) : Sph n := SpinAuxiliary.pole (D.output q)

@[expose] noncomputable def coords (q : Config G n × Config G' n) :
    (spinAux L r).Grp 0 × Fin n → ℝ :=
  fun i => ((spinNoise D.aux.b)⁻¹ • Bg.spinProj (D.pole q.2) (q.1 (D.outerSite i.1) : Amb n)) i.2

@[expose] noncomputable def mean (q : Config G n × Config G' n) : (spinAux L r).Grp 0 × Fin n → ℝ :=
  D.aux.mean (D.output q.2)

@[expose] noncomputable def covariance : Matrix ((spinAux L r).Grp 0 × Fin n)
    ((spinAux L r).Grp 0 × Fin n) ℝ := spinCovCoords n D.aux.ops.cov

@[expose] noncomputable def test (q : Config ((spinAux L r).Grp 0) n) : Tensor n l :=
  D.source.test (fun y => q (D.inputSite y))

@[expose] noncomputable def field (q : Config G n × Config G' n) : SpinTensorField G n l :=
  fun y j => spinTransferredField D.aux D.grid D.T D.T' D.o D.outWindow D.b'
    (fun v => D.test v j) D.J q.1 q.2 y

@[expose] noncomputable def affineWeight (C : ProjectionConstants)
    (i : (spinAux L r).Grp 0 × Fin n) : ℝ :=
  C.harmonic*D.source.rowBound*C.chord * ∑ y ∈ Finset.univ.filter
    (fun y => D.inputSite y = i.1), |D.source.row y|

@[expose] noncomputable def majorant (C : ProjectionConstants) (q : Config G n × Config G' n) : ℝ :=
  1 + ∑ i, D.affineWeight C i *
    (|D.coords q i| + 2*|D.mean q i| + Real.sqrt (D.covariance i i))

end LocalChart

variable {S : Finset Lattice}

omit [Fintype G'] in
/-- The projection uses the actual field returned by the component transfer.
The correction envelope is absorbed on the support before the chart differential. -/
theorem projected_field_moment
    (D : LocalChart (L := L) (r := r) (n := n) (l := l) (G := G) (G' := G') S)
    (C : ProjectionConstants) (hn : 3 ≤ n) (hl : 1 ≤ l)
    (μ : Measure (Config G n × Config G' n)) [IsProbabilityMeasure μ]
    (p : ℝ≥0) (hp : 1 ≤ p)
    (hnoise : 0 ≤ spinNoise D.aux.b) (hσ : 0 < D.aux.σ)
    (hsmall : spinNoise D.aux.b*(2*D.aux.σ^20) ≤ 1/2)
    (hin : Function.Injective D.inputSite) (hout : Function.Injective D.outerSite)
    (hw : ∀ y, D.source.weight y ≤ spinDecay
      (((spinAux L r).per 0).dist (D.inputSite y) (inputLabel D.grid D.o D.o)))
    (hgeo : ∀ y, spinDecay (((spinAux L r).per 0).dist y (inputLabel D.grid D.o D.o)) ≤
      C.radial * spinDecay (D.T.dist (D.outerSite y) (D.T.proj D.o)))
    (hproj : ∀ (e : Sph n) (v u : Amb n), ‖v‖ ≤ D.source.rowMass →
      |inner ℝ (SpinLinearBounds.selectedHarmonic l |> fun f => fderiv ℝ f v u)
        (harmonic l e)| ≤ C.harmonic * ‖v-e‖ * ‖u‖)
    (hch : ∀ (e : Sph n) (z : (spinAux L r).Grp 0 × Fin n → ℝ) (x : (spinAux L r).Grp 0),
      ‖(spinChartReadAmbient e (spinNoise D.aux.b) D.aux.σ z x : Amb n)-e‖ ≤
        C.chord*spinNoise D.aux.b*∑ j : Fin n, |z (x,j)|)
    (hv : ∀ (e : Sph n) (z v : (spinAux L r).Grp 0 × Fin n → ℝ) (x : (spinAux L r).Grp 0),
      let q := spinChartReadAmbient e (spinNoise D.aux.b) D.aux.σ z
      let d := fderiv ℝ
        (fun z => (spinChartReadAmbient e (spinNoise D.aux.b) D.aux.σ z x : Amb n)) z v
      inner ℝ (q x : Amb n) d = 0 ∧
        ‖d‖ ≤ C.velocity * |spinNoise D.aux.b| * ‖LiftFlatScore.siteVector x v‖)
    (hP : D.covariance.PosDef)
    (hrow : ∀ i, ∑ j, Real.exp (C.rate*((spinAux L r).per 0).dist i.1 j.1)* |D.covariance i j| ≤
      C.covariance)
    (hpoly : ∀ d ≥ 0, (1+d)^10 ≤ C.polynomial * Real.exp (C.rate*d))
    (S₀ K : ℝ) (hK : 0 ≤ K) (hKsmall : K ≤ 1/2)
    (hpot : ∀ v, spinGood D.b' 3 (spinRestrict D.T' D.outWindow v) →
      let W := D.aux.potential D.grid (D.output v)
      ContDiff ℝ 2 W ∧ (∀ z i, |coordDeriv i W z| ≤ S₀) ∧
      (∀ z i j, |coordDeriv j (coordDeriv i W) z| ≤ S₀))
    (hN : ∀ i, ∑ j, |spinInverseEnvelope D.covariance (fun _ => S₀) (fun _ _ => S₀) i j| ≤ K)
    (hKdec : ∀ y, K ≤ spinNoise D.aux.b *
      spinDecay (D.T.dist (D.outerSite y) (D.T.proj D.o)))
    (hmajor : SpinLpLe μ p (D.majorant C) C.moment)
    (hfield : StronglyMeasurable D.field) :
    ∀ x : G, SpinLpLe μ p
      (fun q => spinFieldProject (D.field q) (harmonic l (D.pole q.2)) x)
      (C.velocity * Real.sqrt n *
        (C.velocity*C.polynomial*C.covariance*C.radial*C.moment +
          Fintype.card (Fin l → Fin n) * (2*C.covariance*C.velocity*D.source.valueBound)) *
        spinNoise D.aux.b^3 * spinDecay (D.T.dist x (D.T.proj D.o))) := by
  classical
  intro x
  let g := spinNoise D.aux.b
  let w := spinDecay (D.T.dist x (D.T.proj D.o))
  let A := C.velocity*C.polynomial*C.covariance*C.radial
  let B := Fintype.card (Fin l → Fin n) * (2*C.covariance*C.velocity*D.source.valueBound)
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (mul_nonneg C.velocity_nonneg
    C.polynomial_nonneg) C.covariance_nonneg) C.radial_nonneg
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg
    (mul_nonneg (by norm_num) C.covariance_nonneg) C.velocity_nonneg) D.source.valueBound_nonneg)
  have hw₀ : 0 ≤ w := decay_nonneg (Tools.dist_nonneg D.T _ _)
  have hE : StronglyMeasurable (fun q : Config G n × Config G' n =>
      harmonic l (D.pole q.2 : Amb n)) := by
    apply Measurable.stronglyMeasurable
    apply (measurable_harmonic l).comp
    change Measurable (fun q : Config G n × Config G' n => (q.2 (D.T'.proj (D.grid.index D.o +
      ((spinAux L r).per 1).lift 0)) : Amb n))
    fun_prop
  have hM := lp_scale hA hmajor
  have hc : SpinLpLe μ p (fun _ => B) B :=
    lp_bound stronglyMeasurable_const hB hp (fun _ => by simp [Real.norm_of_nonneg hB])
  have hsum := lp_sub_triangle hp (mul_nonneg hA C.moment_nonneg) hB hM hc
  let factor := C.velocity*Real.sqrt n*g^3*w
  have hfactor : 0 ≤ factor :=
    mul_nonneg (mul_nonneg (mul_nonneg C.velocity_nonneg (Real.sqrt_nonneg _))
      (pow_nonneg hnoise 3)) hw₀
  have hLp := lp_scale hfactor hsum
  have hmeas := ((measurable_pi_apply x).comp
    (project_field_measurable D.field (fun q => harmonic l (D.pole q.2))
      hfield hE).measurable).stronglyMeasurable
  refine ⟨hmeas, (eLpNorm_mono_real (g := fun q => factor*(A*D.majorant C q+B))
    hmeas.aestronglyMeasurable ?_).trans ?_⟩
  · intro q
    let bound := g^2*w*(A*D.majorant C q+B)
    have hwt (j) : 0 ≤ D.affineWeight C j := by
      unfold LocalChart.affineWeight
      exact mul_nonneg (mul_nonneg (mul_nonneg C.harmonic_nonneg D.source.rowBound_nonneg)
        C.chord_nonneg) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hmajor₀ : 0 ≤ D.majorant C q := by
      unfold LocalChart.majorant
      exact add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => mul_nonneg (hwt j) (by positivity))
    have hbnd : 0 ≤ bound := by
      exact mul_nonneg (mul_nonneg (sq_nonneg g) hw₀)
        (add_nonneg (mul_nonneg hA hmajor₀) hB)
    have hfield' := projected_transfer_le D.aux D.grid D.T D.T' D.o D.outWindow D.b'
      D.J D.test q.1 q.2 (harmonic l (D.pole q.2)) x C.velocity C.velocity_nonneg
      hnoise (fun e z v x => (hv e z v x).2) bound hbnd hout
    refine (hfield' ?_).trans_eq ?_
    · intro hg y hy k
      obtain ⟨hW,hs,hH⟩ := hpot q.2 hg
      have hh := D.source.projected_inverse_bound ((spinAux L r).per 0)
        (inputLabel D.grid D.o D.o) hn hl (D.pole q.2) D.aux.σ hnoise hσ hsmall
        D.inputSite hin hw C.velocity C.chord C.harmonic C.velocity_nonneg C.chord_nonneg
        C.harmonic_nonneg hproj (hch _) (hv _) D.covariance (D.mean q)
        (D.aux.potential D.grid (D.output q.2)) hP hW _ _ hs hH C.rate C.covariance
        C.polynomial K C.rate_nonneg C.covariance_nonneg C.polynomial_nonneg hK hKsmall
        hrow hpoly hN D.J (D.coords q) (y,k)
      refine hh.trans ?_
      have hdec := hgeo y
      change D.outerSite y = x at hy
      rw [hy] at hdec
      have hK' := hKdec y
      rw [hy] at hK'
      have hmaj : 1 + ∑ j, D.affineWeight C j *
          (|D.mean q j| + |D.coords q j - D.mean q j| + Real.sqrt (D.covariance j j)) ≤
            D.majorant C q := by
        unfold LocalChart.majorant
        apply add_le_add_right
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ _
        · linarith only [abs_sub (D.coords q j) (D.mean q j)]
        · exact hwt j
      let v := spinDecay (((spinAux L r).per 0).dist y (inputLabel D.grid D.o D.o))
      let M := 1 + ∑ j, D.affineWeight C j *
          (|D.mean q j| + |D.coords q j - D.mean q j| + Real.sqrt (D.covariance j j))
      have hM₀ : 0 ≤ M := add_nonneg zero_le_one (Finset.sum_nonneg fun j _ =>
        mul_nonneg (hwt j) (by positivity))
      change v ≤ C.radial*w at hdec
      change K ≤ g*w at hK'
      change M ≤ D.majorant C q at hmaj
      have hfac : 0 ≤ C.velocity*g^2*C.polynomial*C.covariance :=
        mul_nonneg (mul_nonneg (mul_nonneg C.velocity_nonneg (sq_nonneg g))
          C.polynomial_nonneg) C.covariance_nonneg
      have H₁ := mul_le_mul (mul_le_mul_of_nonneg_left hdec hfac) hmaj hM₀
        (mul_nonneg hfac (mul_nonneg C.radial_nonneg hw₀))
      have H₂ := mul_le_mul_of_nonneg_left hK' (show 0 ≤
        (Fintype.card (Fin l → Fin n) : ℝ)*(C.covariance*(C.velocity*g*D.source.valueBound)*2) from
          mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg C.covariance_nonneg
            (mul_nonneg (mul_nonneg C.velocity_nonneg hnoise) D.source.valueBound_nonneg))
            (by norm_num)))
      change C.velocity*g^2*C.polynomial*C.covariance*v*M +
        Fintype.card (Fin l → Fin n)*(C.covariance*(C.velocity*g*D.source.valueBound)*(2*K)) ≤ bound
      dsimp only [bound,A,B]
      nlinarith only [H₁,H₂]
    · dsimp [factor,bound]
      ring
  · refine hLp.2.trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp [A,B,factor,w,g]
    ring_nf
    exact le_rfl

end SigmaModel.SpinErrorFieldsBounds



