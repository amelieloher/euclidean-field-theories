module

public import SigmaModel.Proofs.Spin.Covariance.CompanionPair
public import SigmaModel.Proofs.Spin.Covariance.AssembleLevel

/-! L3668–L3715. Pointwise error on the admitted rectangular tower from
the companion estimates and two remainder bounds. -/

public section

namespace SigmaModel.SpinCovarianceProof

open Bg MeasureTheory ProbabilityTheory SpinPredictionBounds ObsFold ObsTorus
open scoped Matrix ENNReal

/-- Changing the window along an equality preserves the same sharp companion. -/
theorem sharp_readout_window {G : Type} [AddCommGroup G] {n : ℕ}
    (T : Periods G) (S S' : Finset Lattice) (hS : S = S')
    (z : S) (z' : S') (hz : z.1 = z'.1) (r : ℝ) (p : Lattice → ℝ) :
    (fun v : Config G n => spinLinear 1 (spinSharp z r p)
      (ambientConfig (spinRestrict T S v))) =
    (fun v : Config G n => spinLinear 1 (spinSharp z' r p)
      (ambientConfig (spinRestrict T S' v))) := by
  subst S'
  have he : z = z' := Subtype.ext hz
  subst z'
  rfl

/-- The local estimates assemble into the original covariance error, with
the Gaussian leading term expressed on the microscopic period. -/
theorem level_covariance_error {L n i j t w : ℕ} [NeZero L] [NeZero t] [NeZero w]
    (φ : ℝ → ℝ) (b : ℕ → ℝ) (β : ℝ) (C : ℕ → Lattice → Lattice → ℝ)
    (Ag : ℕ → ℝ) (hn : 3 ≤ n) (hi : i < j)
    (D : SpinAuxiliary L (spinRadius 1 (b i)) n)
    (η B V Ch Cd K Kp T₀ rate c M A R W E Cv : ℝ)
    (hη : 0 < η) (hB : 0 < B) (hV : 0 ≤ V) (hCh : 0 ≤ Ch)
    (hCd : 0 ≤ Cd) (hK : 0 ≤ K) (hKp : 0 ≤ Kp) (hT₀ : 0 ≤ T₀) (hrate : 0 ≤ rate)
    (hM : 0 ≤ M) (hA : 1 ≤ A) (hR : 0 ≤ R) (hW : 0 ≤ W) (hE : 0 ≤ E) (hCv : 0 ≤ Cv) :
    let g := fun _ => ordinaryGrid φ L
    let X := rectChain (towerSide L t j) (towerSide L w j)
    let T := X.per i
    X.IsCompatible g (i+1) →
    (∀ k < i+1, (g k).IsRegular Ag ∧ 0 < b k) →
    CompanionLevel X g b β φ D (C i) η B V Ch Cd K Kp T₀ rate c M →
    (∀ k Z x y, C k (x+(ordinaryGrid φ L).mat *ᵥ Z)
      (y+(ordinaryGrid φ L).mat *ᵥ Z) = C k x y) →
    AbsBound (predChain g C 0 i) →
    (∀ x, StarLe η (ancestor g 0 x i) (predChain g C 0 i x) B ∧
      HasSum (predChain g C 0 i x) 1) →
    (∀ z : X.Grp i, ∑ v, (1+T.dist v z)^2*spinDecay (T.dist v z) ≤ Cv) →
    ∀ Dpred : SpinPredictionData n 1 g b 0,
    (∀ x : Lattice,
      let o := ancestor g 0 x i
      let S := spinPredWindow g b 0 i x
      let z : S := ⟨o,spinWindow_centre _ _⟩
      Nonempty (CovarianceLevelTest (i := i) X g b β S o A R W E M (Dpred.test i x)
        (spinPredLinear 1 g C b 0 i x z))) →
    SpinCovPointwise C β X i Dpred M
      (companionBudget n B V Ch Cd K Kp T₀ M+
        2*(Fintype.card (Fin 1 → Fin n) : ℝ)*(W*R*Cv+2*(A+1)*E)) := by
  classical
  intro g X T hcomp hr H hblock hAbs hrow hMass Dpred Htests
  let μ := X.locMarginal (n := n) g b β (i+1)
  let ν := X.locMarginal (n := n) g b β i
  let π := LocHistoryProof.bayesKernel (n := n) X g b β i
  let : IsProbabilityMeasure μ :=
    (LocHistoryMarginals.proof n hn g Ag b β (i+1) X hcomp hr).2
      ⟨i+1,by omega⟩ |>.2.2.1
  let : IsProbabilityMeasure ν :=
    (LocHistoryMarginals.proof n hn g Ag b β (i+1) X hcomp hr).2
      ⟨i,by omega⟩ |>.2.2.1
  let : IsMarkovKernel π := LocHistoryProof.bayes_markov X g b β BlockKernel.proof Ag
    (by omega) hr i (by omega)
  have hν : MeasurePreserving Prod.snd (μ ⊗ₘ π) ν :=
    (SpinErrorFieldsBounds.joint_marginals (β := β) hn hcomp hr).1.comp
      (joint_swap (β := β) hn hcomp hr)
  let P := rectangleQuotient (towerSide L t j i) (towerSide L w j i)
  have hper (z x y : Lattice) :
      C i (x+rectangleShift (towerSide L t j i) (towerSide L w j i) z)
        (y+rectangleShift (towerSide L t j i) (towerSide L w j i) z) = C i x y := by
    rw [rectangle_block_shift φ L t w j i hi]
    exact hblock i _ x y
  have hCi : P.Invariant P (C i) := by
    intro z x y
    change C i (rectangleShift _ _ z+x) (rectangleShift _ _ z+y) = _
    rw [add_comm _ x,add_comm _ y]
    exact hper z x y
  have hCabs : AbsBound (C i) :=
    AbsBound.of_weighted hη.le (fun _ _ => euclNorm_nonneg _) H.cov
  let Claim (k : ℕ) : Prop := ∀ x y : Lattice,
    let r := (X.per k).dist ((X.per k).proj (ancestor g 0 x i))
      ((X.per k).proj (ancestor g 0 y i))
    |spinCovError X g b β C (fun x q => spinRankOne (Dpred.eval (X.per k) i x q)) x y| ≤
      (companionBudget n B V Ch Cd K Kp T₀ M+
        2*(Fintype.card (Fin 1 → Fin n) : ℝ)*(W*R*Cv+2*(A+1)*E))*
        (spinNoise (b i)^4/(1+r)^2+(b i)^(-M))
  change Claim (0+i)
  rw [Nat.zero_add]
  intro x y
  let o := ancestor g 0 x i
  let o' := ancestor g 0 y i
  let S := spinPredWindow g b 0 i x
  let S' := spinPredWindow g b 0 i y
  let z : S := ⟨o,spinWindow_centre _ _⟩
  let z' : S' := ⟨o',spinWindow_centre _ _⟩
  let p := predChain g C 0 i x
  let q := predChain g C 0 i y
  let F := Dpred.test i x
  let F' := Dpred.test i y
  let G := spinPredLinear (n := n) 1 g C b 0 i x z
  let G' := spinPredLinear (n := n) 1 g C b 0 i y z'
  let lead := spinNoise (b i)^2*((n:ℝ)-1)*spinPeriodCov (X.per 0) g C i x y
  let z₀ : spinWindow o (spinRadius 1 (b i)) := ⟨o,spinWindow_centre _ _⟩
  let z₀' : spinWindow o' (spinRadius 1 (b i)) := ⟨o',spinWindow_centre _ _⟩
  have hs : S = spinWindow o (spinRadius 1 (b i)) := by
    simp only [S,spinPredWindow,Nat.zero_add,o]
  have hs' : S' = spinWindow o' (spinRadius 1 (b i)) := by
    simp only [S',spinPredWindow,Nat.zero_add,o']
  have hG := sharp_readout_window (n := n) T S _ hs z z₀ rfl (spinRadius 1 (b i)) p
  have hG' := sharp_readout_window (n := n) T S' _ hs' z' z₀' rfl (spinRadius 1 (b i)) q
  have hcompanion := companion_pair_error X g b β φ D (C i) η B V Ch Cd K Kp T₀ rate c M
    H hn hη hB hV hCh hCd hK hKp hT₀ hrate hM μ π ν hν rfl rfl P rfl rfl hCi
    o o' z₀ z₀' rfl rfl p q (hrow x).1 (hrow y).1 (hrow x).2 (hrow y).2
  have hperiod := rectangle_covariance_bilinear φ L t w j i hi.le C hblock hAbs
    hCabs hper x y
  change spinPeriodCov (X.per 0) g C i x y = _ at hperiod
  have hlead : lead = spinNoise (b i)^2*((n:ℝ)-1)*
      (∑ u : X.Grp i, ∑ v : X.Grp i, (∑' z : {z // T.proj z = u}, p z.1)*
        foldKernel T.lift T.proj (C i) u v*(∑' z : {z // T.proj z = v}, q z.1)) := by
    dsimp only [lead]
    rw [hperiod]
  obtain ⟨Hx⟩ := Htests x
  obtain ⟨Hy⟩ := Htests y
  have hG₁ : (fun v : Config (X.Grp i) n => liftedReadout T S G (ambientConfig v)) =
      (fun v => spinLinear 1 (spinSharp z₀ (spinRadius 1 (b i)) p)
        (ambientConfig (spinRestrict T _ v))) := by
    have hEq : spinRadius 1 (b (0+i)) = spinRadius 1 (b i) := by rw [Nat.zero_add]
    unfold G spinPredLinear
    rw [hEq]
    exact hG
  have hG₂ : (fun v : Config (X.Grp i) n => liftedReadout T S' G' (ambientConfig v)) =
      (fun v => spinLinear 1 (spinSharp z₀' (spinRadius 1 (b i)) q)
        (ambientConfig (spinRestrict T _ v))) := by
    have hEq : spinRadius 1 (b (0+i)) = spinRadius 1 (b i) := by rw [Nat.zero_add]
    unfold G' spinPredLinear
    rw [hEq]
    exact hG'
  have hbound := assemble_level_covariance X g b β o o' A R W E M Cv S S' F G F' G'
    Hx Hy hA hR hW hE hCv (by linarith [H.strength]) μ π rfl rfl hν hMass lead
    (companionBudget n B V Ch Cd K Kp T₀ M) (by rw [hlead,hG₁,hG₂]; exact hcompanion)
  let f := Dpred.eval T i x
  let h := Dpred.eval T i y
  have hf : StronglyMeasurable f :=
    (continuous_config Hx.testCOne).stronglyMeasurable.comp_measurable
    (lift_measurePreserving T S ν).measurable
  have hh : StronglyMeasurable h :=
    (continuous_config Hy.testCOne).stronglyMeasurable.comp_measurable
    (lift_measurePreserving T S' ν).measurable
  have he := conditional_rankOne (β := β) (X := X) (i := i) hn hr f h hf hh A
    (fun q => ⟨Hx.testBound (spinRestrict T S q),Hy.testBound (spinRestrict T S' q)⟩)
  change |spinConditionalCov X g b β (fun q => spinRankOne (f q)) (fun q => spinRankOne (h q)) -
    ((n:ℝ)-1)*spinNoise (b i)^2*spinPeriodCov (X.per 0) g C i x y| ≤ _
  rw [he,mul_comm ((n:ℝ)-1)]
  exact hbound

end SigmaModel.SpinCovarianceProof

