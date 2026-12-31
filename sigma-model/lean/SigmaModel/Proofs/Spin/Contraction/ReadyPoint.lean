module

public import SigmaModel.Proofs.Spin.Contraction.PointMoments
public import SigmaModel.Proofs.Spin.Contraction.PointVelocity
public import SigmaModel.Proofs.Spin.Contraction.PointScore
public import SigmaModel.Proofs.Spin.Contraction.PointArithmetic
public import SigmaModel.Proofs.Spin.Contraction.SourceBounds
public import SigmaModel.Proofs.Spin.Contraction.IntegratedAlignment

/-!
# Estimates of the prediction at a regular chart point
L3445–L3468. The conditional moments, tail, score and tangent bounds
are all for the same reduced-potential law. Integrate them against the
globally extended source.
-/

@[expose] public section

namespace SigmaModel.SpinContraction

open MeasureTheory Bg
open scoped ENNReal Topology

namespace PredictionPoint

variable {L r n : ℕ} [NeZero L] {S S' : Finset Lattice}
variable (P : PredictionPoint L r n S S')

/-- Quantitative chart properties at one output, prior to inserting the test. -/
structure Ready (M D₀ T H E : ℝ) (k : ℕ) : Prop where
  sigma : 1 < P.D.σ
  strength : 1 < P.D.b
  noise : 0 < spinNoise P.D.b
  noise_le : spinNoise P.D.b ≤ 1
  clip : |spinNoise P.D.b| * (2 * P.D.σ ^ 20) ≤ 1 / 2
  sizeLower : 1 ≤ P.outputSize
  sizeUpper : P.outputSize ≤ 97 * P.D.σ ^ 2
  hemisphere : ∀ y, 0 < inner ℝ (P.pole : Amb n) (P.output y : Amb n)
  coordsSmall : ∀ y, ‖P.D.coords P.output y‖ < P.D.σ ^ 20
  coordsRoom : ‖P.coords‖ < (1 + 48 * 4 ^ 12) * P.D.σ ^ 12
  potentialSmooth : ContDiff ℝ 1 P.potential
  jet : ∃ B : ℝ, ∀ z v, ‖v‖ ≤ (1 + 48 * 4 ^ 12) * P.D.σ ^ 12 →
    |P.potential (z,v)| + ‖fderiv ℝ P.potential (z,v)‖ ≤ B
  covariancePos : P.covariance.PosDef
  probability : IsProbabilityMeasure P.law
  moments : P.MomentBounds T
  badMeasurable : MeasurableSet P.bad
  tail : E * P.D.σ ^ (k + 20) * (P.law P.bad).toReal ≤ spinNoise P.D.b
  scoreSmall : ∀ u, SpinVelocity P.Y P.b' P.V u →
    ∀ z, |P.score u z| ≤ spinNoise P.D.b
  goodVelocity : ∀ u, SpinVelocity P.Y P.b' P.V u → ∀ z ∉ P.bad,
    spinGood P.D.b 1 (P.q z) ∧ ∃ (R : Amb n →L[ℝ] Amb n),
      SpinSkew R ∧ ‖R‖ ≤ D₀ * spinNoise P.D.b ∧
      ‖P.vel u z P.x‖ ≤ D₀ * spinNoise P.D.b ∧
      (∀ y, inner ℝ (P.q z y : Amb n) (P.vel u z y - R (P.q z y)) = 0) ∧
      ∀ y, ‖P.vel u z y - R (P.q z y)‖ ≤
        M * (spinNoise P.D.b * euclNorm (y.1 - P.x.1) ^ 2)
  globalVelocity : ∀ u, SpinVelocity P.Y P.b' P.V u → ∀ z y,
    inner ℝ (P.q z y : Amb n) (P.vel u z y) = 0 ∧
      ‖P.vel u z y‖ ≤ spinNoise P.D.b * (H * P.D.σ ^ 20)

/-- Uniform derivative-error coefficient of L3462 and L3468. -/
noncomputable def derivativeConstant (n l : ℕ) (C Mmax D₀ T : ℝ) : ℝ :=
  let R := ((Fintype.card (Fin l → Fin n) : ℝ) ^ 2 * l) * D₀ * C
  let K := 1 + R + C * Mmax + C * R + C ^ 2 * D₀
  1 + 128 * R + 256 * C + K * (128 + (T + 1) * 64 + (T + 1) * 128)

theorem derivativeConstant_nonneg (n l : ℕ) {C Mmax D₀ T : ℝ}
    (hC : 0 ≤ C) (hMmax : 0 ≤ Mmax) (hD₀ : 0 ≤ D₀) (hT : 0 ≤ T) :
    0 ≤ derivativeConstant n l C Mmax D₀ T := by
  unfold derivativeConstant
  positivity

/-- The moment formula gives the two integrated derivative bounds at this point. -/
theorem point_test_derivative {l : ℕ} {M Mmax D₀ T H C Cs : ℝ} {k : ℕ}
    (hready : P.Ready M D₀ T H (H * Cs) k)
    (hM : 0 < M) (hMM : M ≤ Mmax) (hD₀ : 0 ≤ D₀) (hT : 0 ≤ T)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hCs : 0 ≤ Cs)
    (hn : 2 ≤ n) (A : ℕ → ℝ) (hreg : P.grid.IsRegular A)
    (hY : P.Y.1 = P.grid.index P.o)
    (U : In L r n → ℝ) (hU : ContDiff ℝ 1 U)
    (hUa : ∀ q, U (ambientConfig q) = P.D.action q)
    (f F : (S → Amb n) → Tensor n l) (hf : SpinTestNear P.D.b f)
    (heq : SpinEquivariant f) (hF : ContDiff ℝ 1 F)
    (hExt : ∀ q : Config S n, F =ᶠ[𝓝 (ambientConfig q)]
      fun z => spinChordCutoff (descendingCutoff 1 2) P.D.b z • f z)
    (hHarm : ∀ e q : Sph n, ‖harmonic l (e : Amb n) - harmonic l q‖ ≤ C * ‖(e : Amb n) - q‖)
    (hHd : ∀ e : Sph n, ‖fderiv ℝ (harmonic l) (e : Amb n)‖ ≤ C)
    (hvalue : ∀ q : Config S n, ‖F (ambientConfig q)‖ ≤
      C * (spinSemi P.x P.D.b P.J 6 f).toReal * (spinSize P.x P.D.b P.J q).toReal ^ 7)
    (hsite : ∀ q : Config S n, ENNReal.ofReal ‖F (ambientConfig q)‖ +
      ENNReal.ofReal (spinNoise P.D.b) * ∑ y, spinSiteDeriv F q y ≤
      ENNReal.ofReal (Cs * P.D.σ ^ k) * ENNReal.ofReal (spinSemi P.x P.D.b P.J 6 f).toReal)
    (Q : (S' → Amb n) → Tensor n l)
    (hQ : DifferentiableAt ℝ Q (ambientConfig P.V))
    (hread : ∀ V, Q (ambientConfig V) = P.D.predictOn P.grid P.o P.Y F V)
    (u : S' → Amb n) (hu : SpinVelocity P.Y P.b' P.V u) :
    let N := (spinSemi P.x P.D.b P.J 6 f).toReal
    let N₁ := (spinSemi P.x P.D.b P.J 10 (spinParallel P.x f)).toReal
    let Cd := derivativeConstant n l C Mmax D₀ T
    let a := P.outputSize
    let g := spinNoise P.D.b
    ‖fderiv ℝ Q (ambientConfig P.V) u‖ ≤ M * (2 * a) ^ 6 * N + Cd * g * N * a ^ 7 + g * N ∧
    |inner ℝ (fderiv ℝ Q (ambientConfig P.V) u) (harmonic l (P.pole : Amb n))| ≤
      M * (2 * a) ^ 10 * N₁ + Cd * g * N * a ^ 8 + g * N := by
  intro N N₁ Cd a g
  let : IsProbabilityMeasure P.law := hready.probability
  have hσ : 0 < P.D.σ := zero_lt_one.trans hready.sigma
  have hN := seminorm_ne_top P.x P.D.b P.J 6 f hf
  have hN₁ := seminorm_ne_top P.x P.D.b P.J 10 (spinParallel P.x f)
    (spinParallel_near hn P.x f hf)
  obtain ⟨Bj, hjet⟩ := hready.jet
  obtain ⟨_, hsi, hFi, hdi, hcov, hder⟩ := lifted_predict_derivative P A hn hreg
    (zero_lt_one.trans hready.strength) hσ hready.noise.ne' hready.clip U hU hUa
    F hF Q hQ hread u hu hY hready.hemisphere hready.coordsSmall hready.covariancePos
    hready.potentialSmooth hready.coordsRoom hjet
  let Bbad := (H * P.D.σ ^ 20) * (Cs * P.D.σ ^ k)
  have hBbad : 0 ≤ Bbad := by dsimp only [Bbad]; positivity
  have herr (z : Src L r n) (_hz : z ∈ P.bad) :
      ‖fderiv ℝ F (ambientConfig (P.q z)) (P.vel u z)‖ ≤ Bbad * N :=
    global_tangent_derivative F (P.q z) (P.vel u z) hready.noise (by positivity)
      (by positivity) ENNReal.toReal_nonneg (fun y => (hready.globalVelocity u hu z y).1)
      (fun y => (hready.globalVelocity u hu z y).2) (hsite (P.q z))
  have hgval (z : Src L r n) (hz : z ∉ P.bad) :
      ‖f (ambientConfig (P.q z))‖ ≤ C * N * P.size z ^ 7 := by
    have he := (source_good_first_order hready.strength hn P.x (P.q z)
      (hready.goodVelocity u hu z hz).1 f F hf hExt).1
    rw [← he]
    exact hvalue _
  have hm := hready.moments.sizeMoment
  have hc := hready.moments.poleMoment
  have Hbounds := point_derivative_bounds hn hready.strength P.x P.pole P.law P.bad
    hready.badMeasurable P.q (P.vel u) f F hf heq hExt (P.score u) hM hC hD₀
    hready.noise hready.sizeLower hBbad hT hN hN₁ hHarm hHd
    (ae_of_all _ (hready.scoreSmall u hu)) hready.noise.le hsi
    (hready.goodVelocity u hu) hgval herr hdi hFi hcov
    hready.moments.sizeMeasurable hready.moments.poleMeasurable hm hc.1 hc.2
  change ‖fderiv ℝ Q (ambientConfig P.V) u‖ ≤ _ ∧ _
  have hbad : Bbad * N * (P.law P.bad).toReal ≤ g * N := by
    have hh := hready.tail
    rw [show k + 20 = 20 + k by omega, pow_add] at hh
    dsimp only [Bbad]
    have H := mul_le_mul_of_nonneg_right hh (show 0 ≤ N by positivity)
    nlinarith only [H]
  have hvol : (∫ z, ‖F (ambientConfig (P.q z))‖ ∂P.law) ≤ C * N * (2 * a) ^ 7 := by
    have h7 := hm 7 (by decide) (by decide)
    refine (integral_mono hFi.norm (h7.1.const_mul (C * N)) (fun z => hvalue (P.q z))).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h7.2 (by positivity)
  let R := ((Fintype.card (Fin l → Fin n) : ℝ) ^ 2 * l) * D₀ * C
  have HR := derivative_error_arithmetic hM.le hMM hC (show 0 ≤ R by positivity)
    hD₀ hT hready.noise.le hready.noise_le hready.sizeLower
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg hbad hvol Hbounds.1 Hbounds.2
  rw [hder]
  exact HR

/-- Alignment uses the same chart moments, with output size one. -/
theorem point_test_alignment {l : ℕ} {M D₀ T H E C : ℝ} {k : ℕ}
    (hready : P.Ready M D₀ T H E k) (hA : P.outputSize = 1)
    (hT : 0 ≤ T) (hC : 0 ≤ C)
    (F : (S → Amb n) → Tensor n l) (hF : ContDiff ℝ 1 F) (N N₁ : ℝ)
    (hN : 0 ≤ N) (hN₁ : 0 ≤ N₁)
    (hvalue : ∀ q : Config S n, ‖F (ambientConfig q)‖ ≤
      C * N * (spinSize P.x P.D.b P.J q).toReal ^ 7)
    (hparallel : ∀ q : Config S n, |inner ℝ (F (ambientConfig q)) (harmonic l (q P.x : Amb n))| ≤
      C * N₁ * (spinSize P.x P.D.b P.J q).toReal ^ 11)
    (hHarm : ∀ e q : Sph n, ‖harmonic l (e : Amb n) - harmonic l q‖ ≤ C * ‖(e : Amb n) - q‖) :
    let a := inner ℝ (harmonic l (P.pole : Amb n)) (P.D.predictOn P.grid P.o P.Y F P.V)
    |a| ≤ C * 2 ^ 11 * N₁ + C ^ 2 * (T + 1) * 2 ^ 7 * spinNoise P.D.b * N ∧
    |a| ≤ C * 2 ^ 7 * N := by
  intro a
  let : IsProbabilityMeasure P.law := hready.probability
  let F₀ := fun z => F (ambientConfig (P.q z))
  have hm := hready.moments.sizeMoment
  have h7 := hm 7 (by decide) (by decide)
  have h11 := hm 11 (by decide) (by decide)
  have h14 := hm 14 (by decide) (by decide)
  have hc := hready.moments.poleMoment
  rw [hA] at h7 h11 h14 hc
  have hmF : AEStronglyMeasurable F₀ P.law :=
    (hF.continuous.comp (continuous_pi fun y => point_readout_continuous P
      (zero_lt_one.trans hready.sigma) hready.clip y)).aestronglyMeasurable
  have hFi : Integrable F₀ P.law := (h7.1.const_mul (C * N)).mono' hmF
    (ae_of_all _ fun z => hvalue (P.q z))
  have ha := integrated_alignment_bound P.law P.pole (fun z => P.q z P.x) F₀ hFi P.size
    P.poleDist (fun _ => ENNReal.toReal_nonneg) (fun _ => norm_nonneg _)
    hready.moments.sizeMeasurable hready.moments.poleMeasurable h7.1 h11.1 h14.1 hc.1
    hN hN₁ hC hready.noise hT (by simpa using h7.2) (by simpa using h11.2)
    (by simpa using h14.2) (by simpa using hc.2)
    (fun z => hvalue (P.q z)) (fun z => hparallel (P.q z))
    (fun z => (hHarm P.pole (P.q z P.x)).trans_eq (by rw [norm_sub_rev]; rfl))
  dsimp only [a]
  rw [lifted_predict_value P (zero_lt_one.trans hready.sigma) hready.noise.ne' hready.clip
    (fun y => (hready.hemisphere y).le) (fun y => (hready.coordsSmall y).le)]
  exact ha

end PredictionPoint

end SigmaModel.SpinContraction

