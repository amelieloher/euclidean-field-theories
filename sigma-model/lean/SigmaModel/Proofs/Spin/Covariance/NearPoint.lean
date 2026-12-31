module

public import SigmaModel.Proofs.Spin.Covariance.NearReadout
public import SigmaModel.Proofs.Spin.Covariance.NearLeading
public import SigmaModel.Proofs.Spin.Covariance.NearAverage

/-! L3673–L3698. The near expansion on a common input window, for
the two sharp rows associated to the actual test centres. -/

public section

namespace SigmaModel.SpinCovarianceProof

open Bg MeasureTheory SpinContraction SpinSource

/-- Uniform pointwise chart bounds after fixing the level and the ordinary grid. -/
structure NearLevel {L n i : ℕ} [NeZero L] (b : ℕ → ℝ) (φ : ℝ → ℝ)
    (D : SpinAuxiliary L (spinRadius 1 (b i)) n) (η B K c : ℝ) : Prop where
  outputRoom : ∀ o : Lattice, ∀ y : (spinAux L (spinRadius 1 (b i))).Grp 1,
    (ordinaryGrid φ L).index o+((spinAux L (spinRadius 1 (b i))).per 1).lift y ∈
      spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 (b (i+1)))
  chart : ∀ (o : Lattice) (x : spinWindow o (spinRadius 1 (b i))), x.1 = o →
    ∀ (Y : spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 (b (i+1)))),
      Y.1 = (ordinaryGrid φ L).index o →
    ∀ (V : Config (spinWindow ((ordinaryGrid φ L).index o)
        (spinRadius 1 (b (i+1)))) n), spinGood (b (i+1)) 3 V →
    let P := stepPoint (b i) (b (i+1)) 1 D φ o x Y (outputRoom o) V
    let T := (spinAux L (spinRadius 1 (b i))).per 0
    ∀ y : (spinAux L (spinRadius 1 (b i))).Grp 0,
      let r := T.dist (P.inLabel P.x) y
      r ≤ spinRadius 1 (b i) →
      ∀ p q : (spinAux L (spinRadius 1 (b i))).Grp 0 → ℝ,
      (∑ v, p v) = 1 → (∑ v, q v) = 1 →
      (∑ v, Real.exp (η*T.dist (P.inLabel P.x) v)*|p v|) ≤ B →
      (∑ v, Real.exp (η*T.dist y v)*|q v|) ≤ B →
      let f := fun z => spinLinear (n := n) 1 p
        (fun x => spinChartReadAmbient P.pole (spinNoise (b i)) D.σ z x)
      let h := fun z => spinLinear (n := n) 1 q
        (fun x => spinChartReadAmbient P.pole (spinNoise (b i)) D.σ z x)
      IsProbabilityMeasure P.law ∧ D.outputAt P.pole P.coords = P.output ∧
      |spinContractedCovariance P.law f h -
        spinNoise (b i)^2*((n:ℝ)-1)*(∑ u, ∑ v, p u*D.ops.cov u v*q v)| ≤
        K*(spinNoise (b i)^4*P.outputSize^6*Real.exp (-c*r)+
          spinNoise (b i)^4/(1+r)^2)

/-- The normalized harmonic depends only on the weighted spin mean. -/
theorem harmonic_pushforward {I J : Type} [Fintype I] [Fintype J] {n : ℕ}
    (p : I → ℝ) (q : J → ℝ) (ι : I → J)
    (h : ∀ f : J → Amb n, (∑ j, q j • f j) = ∑ i, p i • f (ι i))
    (v : J → Amb n) :
    spinLinear 1 p (fun i => v (ι i)) = spinLinear 1 q v := by
  unfold spinLinear
  rw [h]

/-- The pushed rows represent exactly the same readouts in the chart. -/
theorem near_pair_readout {L n i : ℕ} [NeZero L]
    (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (D : SpinAuxiliary L (spinRadius 1 (b i)) n)
    (o o' : Lattice) (x : spinWindow o (spinRadius 1 (b i)))
    (y : spinWindow o' (spinRadius 1 (b i))) (p q : Lattice → ℝ) (η B : ℝ)
    (A : NearPairRows (L := L) (X.per i) (g i) o o' x y p q η B)
    (Y : spinWindow ((g i).index o) (spinRadius 1 (b (i+1))))
    (hS : ∀ y : (spinAux L (spinRadius 1 (b i))).Grp 1,
      (g i).index o+((spinAux L (spinRadius 1 (b i))).per 1).lift y ∈
        spinWindow ((g i).index o) (spinRadius 1 (b (i+1))))
    (V : Config (X.Grp (i+1)) n)
    (hv : spinGood (b (i+1)) 3 (spinRestrict (X.per (i+1))
      (spinWindow ((g i).index o) (spinRadius 1 (b (i+1)))) V))
    (hDb : D.b = b i) (hσ : 0 < D.σ)
    (hclip : |spinNoise (b i)| * (2*D.σ^20) ≤ 1/2) :
    let F := spinLinear (n := n) 1 (spinSharp x (spinRadius 1 (b i)) p)
    let G := spinLinear (n := n) 1 A.second
    let P : PredictionPoint L (spinRadius 1 (b i)) n _ _ :=
      ⟨D,g i,o,x,Y,1,b (i+1),hS,spinRestrict (X.per (i+1)) _ V⟩
    SpinCOne F → SpinCOne G →
    (∀ v, ‖F (ambientConfig v)‖ ≤ 1 ∧ ‖G (ambientConfig v)‖ ≤ 1) →
    IsProbabilityMeasure P.law → D.outputAt P.pole P.coords = P.output →
    nearPrediction X g b D o F G V = spinContractedCovariance P.law
      (fun w => spinLinear (n := n) 1 A.fineFirst
        (fun u => spinChartReadAmbient P.pole (spinNoise (b i)) D.σ w u))
      (fun w => spinLinear (n := n) 1 A.fineSecond
        (fun u => spinChartReadAmbient P.pole (spinNoise (b i)) D.σ w u)) := by
  intro F G P hF hG hB hμ hrecover
  have hclipD : |spinNoise D.b| * (2*D.σ^20) ≤ 1/2 := by rw [hDb]; exact hclip
  have hread := nearPrediction_read X g b D o x Y
    hS V hv hσ hclipD F G hF hG hB hμ hrecover
  have h₁ (w : Src L (spinRadius 1 (b i)) n) :
      F (ambientConfig (P.q w)) = spinLinear (n := n) 1 A.fineFirst
        (fun u => spinChartReadAmbient P.pole (spinNoise (b i)) D.σ w u) := by
    change spinLinear 1 (spinSharp x (spinRadius 1 (b i)) p)
      (fun u => (spinChartReadAmbient P.pole (spinNoise D.b) D.σ w
        (inputLabel (g i) o u.1) : Amb n)) = _
    rw [hDb]
    exact harmonic_pushforward (n := n) (spinSharp x (spinRadius 1 (b i)) p)
      A.fineFirst (fun u => inputLabel (g i) o u.1)
      (fun f => A.fineFirstRead f)
      (fun u => (spinChartReadAmbient P.pole (spinNoise (b i)) D.σ w u : Amb n))
  have h₂ (w : Src L (spinRadius 1 (b i)) n) :
      G (ambientConfig (P.q w)) = spinLinear (n := n) 1 A.fineSecond
        (fun u => spinChartReadAmbient P.pole (spinNoise (b i)) D.σ w u) := by
    change spinLinear 1 A.second
      (fun u => (spinChartReadAmbient P.pole (spinNoise D.b) D.σ w
        (inputLabel (g i) o u.1) : Amb n)) = _
    rw [hDb]
    exact harmonic_pushforward (n := n) A.second A.fineSecond
      (fun u => inputLabel (g i) o u.1) (fun f => A.fineSecondRead f)
      (fun u => (spinChartReadAmbient P.pole (spinNoise (b i)) D.σ w u : Amb n))
  change nearPrediction X g b D o F G V =
    spinContractedCovariance P.law (fun w => F (ambientConfig (P.q w)))
      (fun w => G (ambientConfig (P.q w))) at hread
  rw [hread]
  simp_rw [h₁,h₂]

/-- The ordinary-grid chart bound and the common-window row pushforwards
give a pointwise estimate for the actual scalar prediction combination. -/
theorem near_point_rows {L n i : ℕ} [NeZero L]
    (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ) (φ : ℝ → ℝ)
    (hg : g = fun _ => ordinaryGrid φ L)
    (D : SpinAuxiliary L (spinRadius 1 (b i)) n) (η B K c : ℝ)
    (H : NearLevel b φ D η B K c) (hr : 0 < spinRadius 1 (b i))
    (hDb : D.b = b i) (hσ : 0 < D.σ)
    (hclip : |spinNoise (b i)| * (2*D.σ^20) ≤ 1/2)
    (o o' : Lattice) (x : spinWindow o (spinRadius 1 (b i)))
    (y : spinWindow o' (spinRadius 1 (b i))) (hx : x.1 = o)
    (p q : Lattice → ℝ)
    (A : NearPairRows (L := L) (X.per i) (g i) o o' x y p q η B)
    (hnear : (X.per i).dist ((X.per i).proj o) ((X.per i).proj o') ≤
      (spinRadius 1 (b i):ℝ)/2)
    (hF : SpinCOne (spinLinear (n := n) 1 (spinSharp x (spinRadius 1 (b i)) p)))
    (hG : SpinCOne (spinLinear (n := n) 1 A.second))
    (hB : ∀ v : Config (spinWindow o (spinRadius 1 (b i))) n,
      ‖spinLinear 1 (spinSharp x (spinRadius 1 (b i)) p) (ambientConfig v)‖ ≤ 1 ∧
        ‖spinLinear 1 A.second (ambientConfig v)‖ ≤ 1)
    (V : Config (X.Grp (i+1)) n) :
    let S' := spinWindow ((g i).index o) (spinRadius 1 (b (i+1)))
    let v := spinRestrict (X.per (i+1)) S' V
    let Y : S' := ⟨(g i).index o,spinWindow_centre _ _⟩
    let r := (X.per i).dist ((X.per i).proj o) ((X.per i).proj o')
    let F := spinLinear (n := n) 1 (spinSharp x (spinRadius 1 (b i)) p)
    let G := spinLinear (n := n) 1 A.second
    let lead := spinNoise (b i)^2*((n:ℝ)-1)*
      (∑ u, ∑ v, A.fineFirst u*D.ops.cov u v*A.fineSecond v)
    spinGood (b (i+1)) 3 v →
      |nearPrediction X g b D o F G V-lead| ≤
        K*(spinNoise (b i)^4*(spinSize Y (b (i+1)) 1 v).toReal^6*
          Real.exp (-c*r)+spinNoise (b i)^4/(1+r)^2) := by
  subst g
  intro S' v Y r F G lead hv
  let P := stepPoint (b i) (b (i+1)) 1 D φ o x Y (H.outputRoom o) v
  let z := inputLabel (L := L) (r := spinRadius 1 (b i)) (ordinaryGrid φ L) o A.centre.1
  have he : ((spinAux L (spinRadius 1 (b i))).per 0).dist (P.inLabel P.x) z = r := by
    change ((spinAux L (spinRadius 1 (b i))).per 0).dist
      (inputLabel (ordinaryGrid φ L) o x.1) z = r
    rw [hx]
    exact (auxiliary_near_distance (ordinaryGrid φ L) hr o A.centre.1
      (A.centreDistance.trans_le hnear)).trans A.centreDistance
  have hr' : ((spinAux L (spinRadius 1 (b i))).per 0).dist (P.inLabel P.x) z ≤
      spinRadius 1 (b i) := by
    rw [he]
    exact hnear.trans (by linarith [Nat.cast_nonneg (α := ℝ) (spinRadius 1 (b i))])
  have hpB : (∑ v, Real.exp (η*((spinAux L (spinRadius 1 (b i))).per 0).dist
      (P.inLabel P.x) v)*|A.fineFirst v|) ≤ B := by
    change (∑ v, Real.exp (η*((spinAux L (spinRadius 1 (b i))).per 0).dist
      (inputLabel (ordinaryGrid φ L) o x.1) v)*|A.fineFirst v|) ≤ B
    rw [hx]
    exact A.fineFirstBudget
  obtain ⟨hμ,hrecover,hcov⟩ := H.chart o x hx Y rfl v hv z hr'
    A.fineFirst A.fineSecond A.fineFirstMass A.fineSecondMass hpB A.fineSecondBudget
  have hread := near_pair_readout X (fun _ => ordinaryGrid φ L) b D o o' x y p q η B A
    Y (H.outputRoom o) V hv hDb hσ hclip hF hG hB hμ hrecover
  rw [hread]
  change |spinContractedCovariance P.law _ _ - lead| ≤ _
  change |spinContractedCovariance P.law _ _ - lead| ≤
    K*(spinNoise (b i)^4*P.outputSize^6*Real.exp (-c*r)+spinNoise (b i)^4/(1+r)^2)
  change |spinContractedCovariance P.law
    (fun w => spinLinear (n := n) 1 A.fineFirst
      (fun u => spinChartReadAmbient P.pole (spinNoise (b i)) D.σ w u))
    (fun w => spinLinear (n := n) 1 A.fineSecond
      (fun u => spinChartReadAmbient P.pole (spinNoise (b i)) D.σ w u))-lead| ≤
    K*(spinNoise (b i)^4*P.outputSize^6*Real.exp
      (-c*((spinAux L (spinRadius 1 (b i))).per 0).dist (P.inLabel P.x) z)+
      spinNoise (b i)^4/(1+((spinAux L (spinRadius 1 (b i))).per 0).dist (P.inLabel P.x) z)^2)
      at hcov
  rw [he] at hcov
  exact hcov

end SigmaModel.SpinCovarianceProof


