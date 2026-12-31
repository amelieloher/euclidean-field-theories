module

public import Phi44.Proofs.S1314.Cubic.LevelEnergy
public import Phi44.Proofs.S1314.Cubic.TunedMoments
public import Phi44.Proofs.S1314.Cubic.TunedScoreInputs
public import Phi44.Proofs.S1314.Cubic.SourceReplacement
public import Phi44.Statements.S1011.TunedEnergies
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Cubic energy comparison on tuned tori

The tuned-mass window, Wick moments, and local Gaussian comparison
give the inputs for the energy estimate at every admissible rate.
-/

open Matrix MeasureTheory Filter Set
open scoped ENNReal Topology Matrix

namespace Phi44.Proofs

/-- Zero momentum folds to zero on every level. -/
public theorem cubic_foldMomentum_zero {N n : ℕ} [NeZero n] :
    foldMomentum (0 : TorusSite N) = (0 : TorusSite n) := by
  ext i
  simp [foldMomentum]

/-- The order-g energy comparison in lines 4816–4819, uniformly
above the fixed lower rate s₂. -/
public theorem cubic_tuned_energies (hE : FlowExports.Stmt) (hT : TunedMass.Stmt)
    (hS : SourceResolvent.Stmt) (hCmp : GaussianChainComparison.Stmt) (hW : WickMoments.Stmt)
    (hO : OddObservable.Stmt) (hExp : EnergyExpansion.Stmt)
    (hG : GaussianReference.Stmt) (ha : GaussianReference.alias.Stmt) :
    TunedSetup.Eventually fun D => ∃ g₀ > (0 : ℝ), ∀ s₂ > (0 : ℝ), ∃ K > (0 : ℝ),
      ∀ g ∈ Ioo 0 g₀, ∀ T : TunedFlow D g, ∀ j : ℕ, ∃ M₀ : ℕ, ∀ M ≥ M₀,
      1 ≤ M → ∀ hj : j ≤ M, ∀ u ≥ s₂,
      let N := D.levSide M j
      let _H := flowEnergy D.b D.Q M (T.lam M) g j
      let t := schedAt D.b M D.θ j
      let ν := T.nu M j
      let γ := T.coup M j
      let μ := T.law M j
      let z := (depthChain D.b D.Q M (T.lam M) g).source 0 j hj
      let V (φ : TorusField N) (i : TorusSite N) :=
        (sitePartial i (cubicReferenceSolution D.b j N ν t u) φ : ℂ)
      3 ≤ D.b ∧ Odd D.b ∧ Even N ∧ t ∈ Ioc 0 1 ∧ 1 ≤ t * (N : ℝ) ^ 2 ∧
      0 < γ ∧ ν ∈ Icc (1 / 2 : ℝ) 2 ∧ (refCov D.b j N ν t).PosDef ∧
      MemLp (wave (0 : TorusSite N)) 2 μ ∧ ∀ (f : TorusField N → ℂ) (G : TorusField N → TorusSite N → ℂ),
        IsFormResolvent μ (sectorPerp μ (foldMomentum (0 : TorusSite (D.side M)))) u z f G →
        |(sqNormField μ G).toReal / γ ^ 2 -
          ν ^ 4 * (sqNormField (refLaw D.b j N ν t) V).toReal| ≤ K * (γ + (1 / 2 : ℝ) ^ (M - j)) := by
  have hRef := hG
  obtain ⟨c, hc, P, hP, hRef⟩ := hRef
  refine MobilityAux.tunedEventually_mono ?_ (MobilityAux.tunedEventually_and
    (cubic_tuned_score_inputs hT hO hExp) (MobilityAux.tunedEventually_and
    (cubic_tuned_moments_force hE) (MobilityAux.tunedEventually_and
    (cubic_tuned_source_replacement hE hT hS) (MobilityAux.tunedEventually_and hCmp hW))))
  intro D ⟨⟨ϱ, hϱ, B, hB, R, hR, g₁, hg₁, hScore⟩,
    ⟨C₀, hC₀, hMom⟩, ⟨S₀, hS₀, hSource⟩, ⟨C₂, hC₂, hCmp⟩, ⟨C₁, hC₁, hW⟩⟩
  obtain ⟨g₂, hg₂, hSmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hMom.and (hSource.and (hCmp.and hW)))
  let g₀ := min g₁ g₂
  refine ⟨g₀, lt_min hg₁ hg₂, ?_⟩
  intro s₂ hs
  obtain ⟨r₁, hr₁, Q, hQ, hKernel⟩ := cubic_referenceKernel_localized hG ha hs
  let r := min (ϱ / 16) (min (c / 128) (r₁ / 8))
  have hr : 0 < r := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hrϱ₀ : r ≤ ϱ / 16 := min_le_left ..
  have hrc₀ : r ≤ c / 128 := (min_le_right ..).trans (min_le_left ..)
  have hr₁₀ : r ≤ r₁ / 8 := (min_le_right ..).trans (min_le_right ..)
  have hrϱ : 8 * r ≤ ϱ := by linarith only [hrϱ₀, hϱ]
  have hrc : 8 * r ≤ c / 16 := by linarith only [hrc₀]
  obtain ⟨O, hO, hScore⟩ := hScore r ⟨hr, by linarith only [hrϱ₀, hϱ]⟩ 2 (by norm_num)
  let G₀ := (2 * C₀) ^ 4
  let E := B + R + 24 * (P ^ 4 * (2 * (1 + 8 / c)) ^ 4)
  let L := 6 * Q * (1 + (2 + P) * coerciveExpMass (8 * r))
  let P₀ := 3 * Q * (coerciveExpMass (8 * r)) ^ 2 * C₁ + 5 * C₀ * (O * (6 * Q))
  let B₀ := O * (14 * E * L * coerciveExpMass r ^ 3)
  let C₃ := (S₀ + 4 * (B₀ + P₀ * (5 * C₀))) / (2 * Real.sqrt s₂) + 4 * P₀
  let C₄ := 3 * Q * (coerciveExpMass (8 * r)) ^ 2 * Real.sqrt (2 * G₀ + 2 * P ^ 2)
  let C₅ := C₃ * (C₃ + 8 * C₄) + 16 * C₂ * (36 * Q ^ 2 * (1 + P) * (coerciveExpMass (8 * r)) ^ 4)
  have hMass := coerciveExpMass_pos hr
  have hMass' := coerciveExpMass_pos (show 0 < 8 * r by positivity)
  have hC₅ : 0 < C₅ := by dsimp [C₅, C₄, C₃, B₀, E, L, P₀, G₀]; positivity
  refine ⟨C₅, hC₅, ?_⟩
  intro g hg T j
  have hg₁' : g ∈ Ioo 0 g₁ := ⟨hg.1, hg.2.trans_le (min_le_left ..)⟩
  obtain ⟨hMom, hSource, hCmp, hW⟩ := hSmall ⟨hg.1, hg.2.trans_le (min_le_right ..)⟩
  obtain ⟨MS, hMS⟩ := hSource T j
  obtain ⟨MW, hMW⟩ := hW T j
  refine ⟨max MS MW, ?_⟩
  intro M hM hM₁ hj u hu N H t ν γ μ z V
  obtain ⟨hb, ho, hN, ht, hm, hγ, hγ₁, hν, hH, hC, hRest, hHess, _, hY, hYpos, hOdd⟩ :=
    hScore g hg₁' T M hM₁ j hj
  refine ⟨hb, ho, hN, ht, hm, hγ, hν, hC, hY, ?_⟩
  intro f G hf
  obtain ⟨hProb, hMo, hFour, hWick, hMix⟩ := hMom T M hM₁ j hj
  have hProb' : IsProbabilityMeasure (gibbsLaw H) := hProb
  obtain ⟨_, hzM, hz⟩ := hMS M ((le_max_left ..).trans hM) hj
  rw [cubic_foldMomentum_zero] at hzM hz hf
  obtain ⟨_, _, hProf, hCov, _, _, _⟩ := (hRef D.b hb ho).1 N hN j ν hν t ht |>.2.2.2.2
  have hCC (i k : TorusSite N) : |refCov D.b j N ν t i k| ≤ P := by
    refine (hCov hm i k).trans (div_le_self hP.le ?_)
    have hd := coercive_dist_nonneg i k
    nlinarith only [hd, sq_nonneg (torusDist i k)]
  have hJ (x : TorusSite (D.b ^ j * N)) (y : TorusSite N) :
      |condMean D.b 0 j N ν t x y| ≤
        P / ((D.b : ℝ) ^ j) * Real.exp (-c * torusDist x (scaleSite (D.b ^ j) y) / (D.b : ℝ) ^ j) := by
    have hh := hProf 0 (Nat.zero_le j) x y
    simp only [Nat.sub_zero, div_eq_mul_inv, mul_assoc] at hh ⊢
    exact (le_add_of_nonneg_right (by positivity)).trans ((le_add_of_nonneg_right (by positivity)).trans hh)
  have hK (p) : |cubicReferenceKernel D.b j N ν t u p| ≤
      Q / (N : ℝ) ^ 2 * Real.exp (-(8 * r) * cubicRelativeWeight p) := by
    refine (hKernel D.b N hb ho hN j ν t u hν ht hu p).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    have h : 0 ≤ cubicRelativeWeight p := add_nonneg (coercive_dist_nonneg ..) (coercive_dist_nonneg ..)
    exact mul_le_mul_of_nonneg_right (by linarith only [hr₁₀]) h
  have hWick₂ (i k : TorusSite N) : Integrable (fun φ => φ i * φ k - refCov D.b j N ν t i k) μ ∧
      |∫ φ, φ i * φ k - refCov D.b j N ν t i k ∂μ| ≤ C₁ * γ := by
    have hh := (hMW M ((le_max_right ..).trans hM)).2.2.2.2 2 (Or.inl rfl) ![i, k]
    let C (i k : TorusSite N) := refCov D.b j N ν t i k
    have hEq : wickProduct C 2 ![i, k] = (fun φ => φ i * φ k - C i k) := by
      funext φ
      exact wickProduct_two C ![i, k] φ
    change Integrable (wickProduct C 2 ![i, k]) μ ∧ |∫ φ, wickProduct C 2 ![i,k] φ ∂μ| ≤ C₁ * γ at hh
    rwa [hEq] at hh
  have hMean (F f) (hF : IsStarBound F f) :
      |(∫ φ, F φ ∂μ) - ∫ φ, F φ ∂refLaw D.b j N ν t| ≤ C₂ * (γ + (1 / 2 : ℝ) ^ (M - j)) * starSum f :=
    (hCmp T M j j hM₁ le_rfl hj).2.2 F f hF |>.2.2
  have hz' := (cubic_norm_eq_lpNorm hzM).trans_le hz
  have hG₀ : 0 ≤ G₀ := by dsimp [G₀]; positivity
  exact @cubic_level_energy_estimate N (inferInstanceAs (NeZero (D.levSide M j))) ha D.b inferInstance
    hb ho hN j ν t γ u s₂ ϱ c P B R r Q P G₀ C₀ C₁ C₂ O ((1 / 2 : ℝ) ^ (M - j))
    hν ht hγ hγ₁ hs hu hc hP.le hB.le hR.le hr hrϱ hrc hQ.le hP.le hG₀ hC₀.le hC₁.le hC₂.le hO.le
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _) H hH hProb' hC hCC hK hHess hRest hJ hMo
    hFour hWick₂ hOdd hMean hYpos hWick hMix z f G hf S₀ hS₀.le hz'

end Phi44.Proofs
