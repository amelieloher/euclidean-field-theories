module

public import SigmaModel.Proofs.Spin.Covariance.RemainderPair
public import SigmaModel.Proofs.Spin.Prediction.LiftedMoments

/-! L3704–L3715. At each level the prediction test and its sharp
companion have transferred radial fields and a remainder majorant. -/

public section

namespace SigmaModel.SpinCovarianceProof

open Bg MeasureTheory ProbabilityTheory SpinPredictionBounds SpinErrorFieldsBounds
open scoped ENNReal

/-- The ambient lift of a readout from a fixed window. -/
@[expose] def liftedReadout {G : Type} [AddCommGroup G] {n : ℕ}
    (T : Periods G) (S : Finset Lattice) (F : (S → Amb n) → Tensor n 1) :
    (G → Amb n) → Tensor n 1 := fun v => F (fun y => v (T.proj y.1))

open Classical in
/-- At a fixed level the two bounded tests share the radial transfer envelope,
while their difference admits an integrated derivative majorant. -/
structure CovarianceLevelTest {n i : ℕ} (X : TorusChain) (g : ℕ → StepGrid)
    (b : ℕ → ℝ) (β : ℝ) (S : Finset Lattice) (o : Lattice) (A R W E M : ℝ)
    (F G : (S → Amb n) → Tensor n 1) where
  testCOne : SpinCOne F
  companionCOne : SpinCOne G
  testBound : ∀ q, ‖F (ambientConfig q)‖ ≤ A
  companionBound : ∀ q, ‖G (ambientConfig q)‖ ≤ 1
  testTransfer : VectorTransfer (X.locMarginal (n := n) g b β (i+1))
    (LocHistoryProof.bayesKernel X g b β i)
    (fun q => liftedReadout (X.per i) S F (ambientConfig q))
    (fun v => W*spinNoise (b i)^2*spinDecay ((X.per i).dist v ((X.per i).proj o)))
    (E*(b i)^(-M))
  companionTransfer : VectorTransfer (X.locMarginal (n := n) g b β (i+1))
    (LocHistoryProof.bayesKernel X g b β i)
    (fun q => liftedReadout (X.per i) S G (ambientConfig q))
    (fun v => W*spinNoise (b i)^2*spinDecay ((X.per i).dist v ((X.per i).proj o)))
    (E*(b i)^(-M))
  remainderCOne : SpinCOne (liftedReadout (X.per i) S (F-G))
  remainder : DerivativeMajorant (X.locMarginal (n := n) g b β i)
    (liftedReadout (X.per i) S (F-G))
    (fun v => R*spinNoise (b i)^2/(1+(X.per i).dist ((X.per i).proj o) v)^2)

/-- The radial transfer also applies when the window was produced by
the prediction data, with a propositionally equal radius. -/
theorem step_radial_transfer_window {L n i : ℕ} [NeZero L] {X : TorusChain}
    {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ}
    {D : SpinAuxiliary L (spinRadius 1 (b i)) n} {Cd c M : ℝ}
    (H : StepCovarianceTransfer X g b β D Cd c M)
    (hCd : 0 ≤ Cd) (hc : 0 ≤ c) (hσ : 0 < D.σ) (hb : 0 < b i)
    (o : Lattice) (S : Finset Lattice) (hS : S = spinWindow o (spinRadius 1 (b i)))
    (F : (S → Amb n) → Tensor n 1)
    (A Q Cv : ℝ) (hA : 0 ≤ A) (hQ : 0 ≤ Q)
    (hF : SpinCOne F) (hB : ∀ q, ‖F (ambientConfig q)‖ ≤ A)
    (hD : ∀ q y, spinSiteDeriv F q y ≤
      ENNReal.ofReal (Q*spinDecay (euclNorm (y.1-o))))
    (hinj : Set.InjOn (X.per i).proj S)
    (hconv : ∀ x y, ∑ v, spinDecay ((X.per i).dist x v)*spinDecay ((X.per i).dist v y) ≤
      Cv*spinDecay ((X.per i).dist x y)) :
    Nonempty (VectorTransfer (X.locMarginal (n := n) g b β (i+1))
      (LocHistoryProof.bayesKernel X g b β i)
      (fun q => liftedReadout (X.per i) S F (ambientConfig q))
      (fun v => Cd*Q*Cv*spinNoise (b i)^2*spinDecay ((X.per i).dist v ((X.per i).proj o)))
      ((Cd*(A+Q))*(b i)^(-M))) := by
  subst S
  exact step_radial_transfer H hCd hc hσ hb o F A Q Cv hA hQ hF hB hD hinj hconv

/-- The window moment statements depend only on the window and the centre. -/
theorem window_moment_transport {G : Type} [AddCommGroup G] {n : ℕ}
    (T : Periods G) (S S' : Finset Lattice) (b : ℝ) (μ : Measure (Config G n))
    (z : S) (z' : S') (hS : S = S') (hz : z.1 = z'.1) (R M : ℝ) :
    let ν := μ.map (spinRestrict T S)
    let ν' := μ.map (spinRestrict T S')
    Integrable (fun q => (spinSize z b 1 q).toReal^6) ν ∧
    (∫ q, (spinSize z b 1 q).toReal^6 ∂ν) ≤ R ∧
    ν {q | ¬ spinGood b (1/2) q} ≤ ENNReal.ofReal (b^(-M)) →
    Integrable (fun q => (spinSize z' b 1 q).toReal^6) ν' ∧
    (∫ q, (spinSize z' b 1 q).toReal^6 ∂ν') ≤ R ∧
    ν' {q | ¬ spinGood b (1/2) q} ≤ ENNReal.ofReal (b^(-M)) := by
  subst S'
  have he : z = z' := Subtype.ext hz
  subst z'
  exact id

/-- All required information about one prediction test, using its assumed
moment estimates and the uniform sharp-row budgets. -/
theorem prediction_covariance_test {L n i j d : ℕ} [NeZero L] {X : TorusChain}
    {g : ℕ → StepGrid} {b B : ℕ → ℝ} {β M Cd rate A' : ℝ}
    {C : ℕ → Lattice → Lattice → ℝ}
    {D : SpinAuxiliary L (spinRadius 1 (b i)) n}
    (H : StepCovarianceTransfer X g b β D Cd rate M)
    (hCd : 0 ≤ Cd) (hrate : 0 ≤ rate) (hσ : 0 < D.σ)
    (Dpred : SpinPredictionData n 1 g b 0)
    (ht : SpinPredictionTests C B j A' d Dpred)
    (hm : SpinPredictionMoments C B j β 2 M A' X Dpred) (hi : i ≤ j) (x : Lattice)
    (hn : 2 ≤ n) (hb : 1 < b i) (hM : 2 ≤ M)
    (A Q Cv T₀ : ℝ) (hA : 1 ≤ A) (hA' : A' ≤ A) (hQ : A ≤ Q)
    (_hCv : 0 ≤ Cv) (hT : 0 ≤ T₀)
    (hμ : IsProbabilityMeasure (X.locMarginal (n := n) g b β i))
    (hconv : ∀ x y, ∑ v, spinDecay ((X.per i).dist x v)*spinDecay ((X.per i).dist v y) ≤
        Cv*spinDecay ((X.per i).dist x y)) :
    let o := ancestor g 0 x i
    let S := spinPredWindow g b 0 i x
    let z : S := ⟨o,spinWindow_centre _ _⟩
    let F := Dpred.test i x
    let G := spinPredLinear 1 g C b 0 i x z
    let μ := X.locMarginal (n := n) g b β i
    let ν := μ.map (spinRestrict (X.per i) S)
    let σ := 1+Real.log (B i)
    Set.InjOn (X.per i).proj S → 0 ≤ σ →
    SpinCOne G → (∀ q, ‖G (ambientConfig q)‖ ≤ 1) →
    (∀ q y, spinSiteDeriv G q y ≤ ENNReal.ofReal (Q*spinDecay (euclNorm (y.1-o)))) →
    Integrable (fun q => (spinSize z (b i) 1 q).toReal^6) ν →
    (∫ q, (spinSize z (b i) 1 q).toReal^6 ∂ν) ≤ T₀ →
    ν {q | ¬ spinGood (b i) (1/2) q} ≤ ENNReal.ofReal ((b i)^(-M)) →
    (∀ y : S, σ^d*(b i)^(-2:ℝ) ≤ (1+euclNorm (y.1-o))⁻¹^2) →
    Nonempty (CovarianceLevelTest (i := i) X g b β S o A
      (4*A*T₀+(Fintype.card (Fin 1 → Fin n) : ℝ)^2*A+A)
      (Cd*Q*Cv) (Cd*(A+Q)) M F G) := by
  classical
  intro o S z F G μ ν σ hinj hσ₀ hG hGB hGd hsize hsizei htail hcut
  have htest := ht i (by omega) x
  have hF : SpinCOne F := htest.2.2.2.1
  have hFB (q) : ‖F (ambientConfig q)‖ ≤ A := (htest.2.2.2.2.2.2.2 q).1.trans hA'
  have hFd (q y) : spinSiteDeriv F q y ≤ ENNReal.ofReal (Q*spinDecay (euclNorm (y.1-o))) :=
    ((htest.2.2.2.2.2.2.2 q).2 y).1.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hA'.trans hQ) (decay_nonneg (ObsTorus.euclNorm_nonneg _))))
  have htail' : (ν {q | ¬ spinGood (b i) (1/2) q}).toReal ≤ (b i)^(-2:ℝ) := by
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (by linarith : 0 ≤ b i) _)] at ht
    exact ht.trans (Real.rpow_le_rpow_of_exponent_le hb.le (by linarith))
  have hcut' (y : S) : σ^d*(ν {q | ¬ spinGood (b i) (1/2) q}).toReal ≤
      (1+euclNorm (y.1-o))⁻¹^2 :=
    (mul_le_mul_of_nonneg_left htail' (pow_nonneg hσ₀ _)).trans (hcut y)
  have hS : S = spinWindow o (spinRadius 1 (b i)) := by
    simp only [S,spinPredWindow,Nat.zero_add,o]
  have hN := level_remainder_majorant Dpred ht β M X hm i (by omega) x hn
    (by simpa only [Nat.zero_add] using hb)
    A T₀ (by linarith) hA' hT
  let Claim (k : ℕ) : Prop :=
    let T := X.per k
    let μ := X.locMarginal (n := n) g b β k
    let ν := μ.map (spinRestrict T S)
    IsProbabilityMeasure μ → Set.InjOn T.proj S → 0 ≤ 1+Real.log (B k) →
    Integrable (fun q => (spinSize z (b k) 1 q).toReal^6) ν →
    (∫ q, (spinSize z (b k) 1 q).toReal^6 ∂ν) ≤ T₀ →
    (∀ y : S, (1+Real.log (B k))^d*(ν {q | ¬ spinGood (b k) (1/2) q}).toReal ≤
      (1+euclNorm (y.1-o))⁻¹^2) →
    SpinCOne (liftedReadout T S (F-G)) ∧
    Nonempty (DerivativeMajorant μ (liftedReadout T S (F-G))
      (fun v => ((4*A*T₀+(Fintype.card (Fin 1 → Fin n) : ℝ)^2*A+A)*
        spinNoise (b k)^2)/(1+T.dist (T.proj o) v)^2))
  have hN' : Claim (0+i) := hN
  rw [Nat.zero_add] at hN'
  obtain ⟨hN₀,⟨R⟩⟩ := hN' hμ hinj hσ₀ hsize hsizei hcut'
  obtain ⟨UF⟩ := step_radial_transfer_window H hCd hrate hσ (by linarith) o S hS F A Q Cv
    (by linarith) (by linarith) hF hFB hFd hinj hconv
  obtain ⟨UG⟩ := step_radial_transfer_window H hCd hrate hσ (by linarith) o S hS G 1 Q Cv
    zero_le_one (by linarith) hG hGB hGd hinj hconv
  have he : Cd*(1+Q)*(b i)^(-M) ≤ Cd*(A+Q)*(b i)^(-M) := by
    gcongr
  exact ⟨⟨hF,hG,hFB,hGB,UF,UG.mono (fun _ => le_rfl) he,hN₀,R⟩⟩

end SigmaModel.SpinCovarianceProof

