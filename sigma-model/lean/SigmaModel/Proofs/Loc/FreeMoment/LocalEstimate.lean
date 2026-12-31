module

public import SigmaModel.Proofs.Loc.FreeMoment.Slope
public import SigmaModel.Proofs.Loc.FreeMoment.Tests
public import SigmaModel.Proofs.Loc.FreeMoment.Future
public import SigmaModel.Proofs.Loc.FreeMoment.Moment
public import SigmaModel.Proofs.Loc.FreeMoment.Scales
import Mathlib.Tactic.GCongr
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! The weighted estimate at one step for `LocFreeMoment` (L3078–L3089). -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.LocFreeMoment

open Bg

noncomputable section

private theorem weighted_stein_from_future {n J : ℕ} {X : TorusChain} {g : ℕ → StepGrid}
    {b : ℕ → ℝ} {β : ℝ} (i : Fin J) (q₀ : X.LocHistory J n)
    (μ := X.locHistoryLaw (n := n) g b β J) [IsFiniteMeasure μ]
    (W : X.LocHistory J n → ℝ) (hW : X.IsLocFuture (i.val + 1) W) (hiW : Integrable W μ)
    (hK :
      let I := {l : Fin (J + 1) // i.succ ≤ l}
      let o : I := ⟨i.succ, le_rfl⟩
      let future : X.LocHistory J n → (∀ l : I, Config (X.Grp l.val.val) n) :=
        fun q l => q l.val
      ∃ reverse : Kernel (∀ l : I, Config (X.Grp l.val.val) n) (Config (X.Grp i) n),
        IsMarkovKernel reverse ∧ (∀ V, reverse V = X.locBelow g b β i (V o)) ∧
        (μ.map future) ⊗ₘ reverse = μ.map (fun q => (future q, q i.castSucc)))
    {Z S T : Config (X.Grp (i + 1)) n × Config (X.Grp i) n → ℝ}
    (hZ : Measurable Z) (hS : Measurable S) (hT : Measurable T) {z s t : ℝ}
    (hz : ∀ q, |Z q| ≤ z) (hs : ∀ q, |S q| ≤ s) (ht : ∀ q, |T q| ≤ t)
    (k : ℕ) (heq : ∀ V, (∫ q, Z (V, q) ^ (k + 1) * S (V, q) ∂X.locBelow g b β i V) =
      ∫ q, (k + 1) * Z (V, q) ^ k * T (V, q) ∂X.locBelow g b β i V) :
    (∫ q, W q * (Z (q i.succ, q i.castSucc) ^ (k + 1) * S (q i.succ, q i.castSucc)) ∂μ) =
      ∫ q, W q * ((k + 1) * Z (q i.succ, q i.castSucc) ^ k * T (q i.succ, q i.castSucc)) ∂μ := by
  apply futureIntegralEq i q₀ μ W hW hiW hK
    ((hZ.pow_const _).mul hS) ((measurable_const.mul (hZ.pow_const _)).mul hT)
    (max (z ^ (k + 1) * s) ((k + 1) * z ^ k * t)) _ _ heq
  · intro q
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_pow]
    exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hz q) _) (hs q) (abs_nonneg _)
      (pow_nonneg ((abs_nonneg _).trans (hz q)) _)).trans (le_max_left _ _)
  · intro q
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hz q) _)
      (by positivity)) (ht q) (abs_nonneg _)
      (mul_nonneg (by positivity) (pow_nonneg ((abs_nonneg _).trans (hz q)) _))).trans
      (le_max_right _ _)

private theorem residualPair_measurable {X : TorusChain} {n i : ℕ}
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (C : Lattice → Lattice → ℝ)
    (x : X.Grp i) (y : Option (X.Grp i)) (d : Sph n → Amb n) (hd : Measurable d) :
    let pole := fun V : Config (X.Grp (i + 1)) n =>
      V ((X.per i).blockOf (g i) (X.per (i + 1)) x)
    Measurable (fun p : Config (X.Grp (i + 1)) n × Config (X.Grp i) n =>
      inner ℝ (d (pole p.1)) (locFreeResidual (X := X) g b C i x y p.2 p.1)) := by
  intro pole
  let U := Config (X.Grp (i + 1)) n × Config (X.Grp i) n
  have hpole : Measurable pole := measurable_pi_apply _
  have he : Measurable (fun p : U => (pole p.1 : Amb n)) :=
    continuous_subtype_val.measurable.comp (hpole.comp measurable_fst)
  have hq (j : X.Grp i) :=
    continuous_subtype_val.measurable.comp ((measurable_pi_apply j).comp measurable_snd :
      Measurable (fun p : U => p.2 j))
  have hv (j : X.Grp (i + 1)) :=
    continuous_subtype_val.measurable.comp ((measurable_pi_apply j).comp measurable_fst :
      Measurable (fun p : U => p.1 j))
  have hproj {f : U → Amb n} (hf : Measurable f) :
      Measurable (fun p : U => spinProj (pole p.1 : Amb n) (f p)) :=
    hf.sub ((he.inner (𝕜 := ℝ) hf).smul he)
  let P := foldKernel (X.per i).lift (X.per (i + 1)).proj ((g i).pred C)
  let z (p : U) (j : X.Grp i) := Real.sqrt (b i) • spinProj (pole p.1 : Amb n) (p.2 j)
  let w (p : U) (j : X.Grp (i + 1)) :=
    Real.sqrt (b (i + 1)) • spinProj (pole p.1 : Amb n) (p.1 j)
  have hz (j : X.Grp i) : Measurable (fun p => z p j) :=
    (hproj (hq j)).const_smul (Real.sqrt (b i))
  have hw (j : X.Grp (i + 1)) : Measurable (fun p => w p j) :=
    (hproj (hv j)).const_smul (Real.sqrt (b (i + 1)))
  let R (p : U) (j : X.Grp i) := z p j - ∑ Y, P j Y • w p Y
  have hR (j : X.Grp i) : Measurable (fun p => R p j) :=
    (hz j).sub (Finset.measurable_sum _ fun Y _ => (hw Y).const_smul (P j Y))
  have hdp : Measurable (fun p : U => d (pole p.1)) := (hd.comp hpole).comp measurable_fst
  change Measurable (fun p => inner ℝ (d (pole p.1)) (locRead x y (R p)))
  apply hdp.inner (𝕜 := ℝ)
  cases y with
  | none => exact hR x
  | some y => exact (hR x).sub (hR y)

private theorem sectionIdentity {X : TorusChain} {n i : ℕ}
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (C : Lattice → Lattice → ℝ)
    (x : X.Grp i) (y : Option (X.Grp i)) (a c : X.Grp i → ℝ)
    (ha : a = readoutWeights x y) (d : Sph n → Amb n)
    (hd : ∀ e : Sph n, inner ℝ (e : Amb n) (d e) = 0)
    (V : Config (X.Grp (i + 1)) n) (k : ℕ)
    (Φ : (X.Grp i → Amb n) × (X.Grp (i + 1) → Amb n) → ℝ)
    (hΦf : ContDiff ℝ 1 (fun p => Φ (p, ambientConfig V)))
    (hΦe : ∀ q, Φ (ambientConfig q, ambientConfig V) =
      X.locDensity g b β i q * X.locTransition g b i q V)
    (hΦ₀ : ∀ q, 0 < Φ (ambientConfig q, ambientConfig V))
    (hpos : 0 < X.locDensity g b β (i + 1) V) (hb : 0 < b i) :
    let e := V ((X.per i).blockOf (g i) (X.per (i + 1)) x)
    let Z (q : Config (X.Grp i) n) :=
      inner ℝ (d e) (locFreeResidual (X := X) g b C i x y q V)
    let S (q : Config (X.Grp i) n) := ∑ j, extendedScore (Real.sqrt (b i)) (c j) e (d e) j
      (fun q => negativeLogGradient (fun u => Φ (u, ambientConfig V)) q j
        (spinGenerator (e : Amb n) (d e) (q j))) q
    let T (q : Config (X.Grp i) n) := ∑ j, extendedDriver (c j) (a j) e (d e) j q
    (∫ q, Z q ^ (k + 1) * S q ∂X.locBelow g b β i V) =
      ∫ q, (k + 1) * Z q ^ k * T q ∂X.locBelow g b β i V := by
  intro e Z S T
  let m := -inner ℝ (d e) (locRead x y (fun a =>
    ∑ Y, foldKernel (X.per i).lift (X.per (i + 1)).proj ((g i).pred C) a Y •
      (Real.sqrt (b (i + 1)) • spinProj (e : Amb n) (V Y))))
  have hz (q : Config (X.Grp i) n) :
      Z q = residualReadout (Real.sqrt (b i)) a (d e) m q := by
    rw [ha]
    exact residualReadout_eq g b C i x y q V _ (hd e)
  let F' (u : X.Grp i → Amb n) := Φ (u, ambientConfig V) / X.locDensity g b β (i + 1) V
  have hF's : ContDiff ℝ 1 F' := hΦf.div_const _
  have hF'e (q : Config (X.Grp i) n) :
      F' (ambientConfig q) = X.locDensity g b β i q * X.locTransition g b i q V /
        X.locDensity g b β (i + 1) V := by
    dsimp only [F']
    rw [hΦe]
  have hF'₀ (q : Config (X.Grp i) n) : 0 < F' (ambientConfig q) := div_pos (hΦ₀ q) hpos
  have hgrad (q : Config (X.Grp i) n) (j : X.Grp i) :
      negativeLogGradient F' q j =
        negativeLogGradient (fun u => Φ (u, ambientConfig V)) q j :=
    gradient_div_const (hΦf.differentiable (by simp)) q (hΦ₀ q) j hpos
  simp_rw [hz]
  have hh := conditionalSteinBelow g b β i V F' hF's hF'e hF'₀ (Real.sqrt (b i)) m a c
    e (d e) (hd e) (Real.sqrt_pos.2 hb).ne' k
  simpa only [hgrad, S, T] using hh

private theorem momentFromTests {X : TorusChain} {n J : ℕ} {g : ℕ → StepGrid}
    {b : ℕ → ℝ} {β : ℝ} (i : Fin J) (hn : 3 ≤ n)
    (μ : Measure (X.LocHistory J n)) [IsFiniteMeasure μ]
    (hK :
      let I := {l : Fin (J + 1) // i.succ ≤ l}
      let o : I := ⟨i.succ, le_rfl⟩
      let future : X.LocHistory J n → (∀ l : I, Config (X.Grp l.val.val) n) :=
        fun q l => q l.val
      ∃ reverse : Kernel (∀ l : I, Config (X.Grp l.val.val) n) (Config (X.Grp i) n),
        IsMarkovKernel reverse ∧ (∀ V, reverse V = X.locBelow g b β i (V o)) ∧
        (μ.map future) ⊗ₘ reverse = μ.map (fun q => (future q, q i.castSucc)))
    {Z S T : Config (X.Grp (i + 1)) n × Config (X.Grp i) n → ℝ}
    (hZ : Measurable Z) (hS : Measurable S) (hT : Measurable T)
    {M a : ℝ} (hM : 1 ≤ M) (ha : 0 ≤ a)
    (hz : ∀ q, |Z q| ≤ M) (hs : ∀ q, |S q| ≤ M) (ht : ∀ q, |T q| ≤ a)
    (W : X.LocHistory J n → ℝ) (hW : X.IsLocFuture (i.val + 1) W)
    (hW₂ : MemLp W 2 μ) (hW₀ : ∀ᵐ q ∂μ, 0 ≤ W q)
    (good : Set (X.LocHistory J n)) (hg : MeasurableSet good)
    (hgood : ∀ q ∈ good, |Z (q i.succ, q i.castSucc) - S (q i.succ, q i.castSucc)| ≤ 1)
    (p : ℕ) (hp : Even p) (hp₂ : 2 ≤ p)
    (heq : ∀ (k : ℕ) V, (∫ q, Z (V, q) ^ (k + 1) * S (V, q) ∂X.locBelow g b β i V) =
      ∫ q, (k + 1) * Z (V, q) ^ k * T (V, q) ∂X.locBelow g b β i V) :
    locMoment μ p W (fun q => Z (q i.succ, q i.castSucc)) ≤
      ENNReal.ofReal (4 * (1 + Real.sqrt a) * Real.sqrt p) * locMoment μ p W (fun _ => 1) +
      (ENNReal.ofReal (4 * M ^ p) * μ goodᶜ ^ (1 / 2 : ℝ)) ^ (p : ℝ)⁻¹ *
        eLpNorm W 2 μ ^ (p : ℝ)⁻¹ := by
  let e₀ : Sph n := ⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ),
    Metric.mem_sphere.mpr (by simp)⟩
  let q₀ : X.LocHistory J n := fun _ _ => e₀
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = k + 2 := ⟨p - 2, by omega⟩
  have hpair : Measurable (fun q : X.LocHistory J n => (q i.succ, q i.castSucc)) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  exact momentOfScoreIdentity hW₂ hW₀ (hZ.comp hpair) (hS.comp hpair) (hT.comp hpair)
    ha hM (fun _ => hz _) (fun _ => hs _) (fun _ => ht _) hg hgood k hp
    (weighted_stein_from_future i q₀ μ W hW (hW₂.integrable (by norm_num)) hK
      hZ hS hT hz hs ht k (heq k))

/-- `extendedScore` reads its function at one point only. -/
private theorem extendedScore_congr {G : Type*} {n : ℕ} (s c : ℝ) (e : Sph n) (d : Amb n) (j : G)
    (q : Config G n) {D D' : Config G n → ℝ} (h : D q = D' q) :
    extendedScore s c e d j D q = extendedScore s c e d j D' q := by
  simp only [extendedScore, h]

private theorem chartTest_eq {X : TorusChain} {n i : ℕ} {g : ℕ → StepGrid} {b : ℕ → ℝ}
    {β : ℝ} (C : Lattice → Lattice → ℝ) (x : X.Grp i) (y : Option (X.Grp i)) (r : ℝ)
    (e : Sph n) (d : Amb n) (hd : inner ℝ (e : Amb n) d = 0) (hb : 0 < b i)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) {F : (X.Grp i → Amb n) → ℝ}
    (hF : Differentiable ℝ (fun p => ambientJoint g b i F (p, ambientConfig V)))
    (hF' : ∀ q, F (ambientConfig q) = X.locDensity g b β i q)
    (hPos : ∀ q : Config (X.Grp i) n, 0 < X.locDensity g b β i q)
    (hTrans : ∀ q, 0 < X.locTransition g b i q V)
    (hGood : ∀ j, ((X.per i).graphDist x j : ℝ) ≤ r →
      3 / 4 < inner ℝ (e : Amb n) (q j : Amb n)) :
    locConditionalScore g b β i e (locScoreDirection C i x y r d) q V =
      ∑ j, extendedScore (Real.sqrt (b i)) (truncatedCovRow C i x y r j) e d j
        (fun q => negativeLogGradient (fun p => ambientJoint g b i F (p, ambientConfig V))
          q j (spinGenerator (e : Amb n) d (q j))) q :=
  (extendedScore_eq_chart g b β i C x y r e d hd hb q V
    (fun j => negativeLogGradient (fun p => ambientJoint g b i F (p, ambientConfig V)) q j)
    (jointDensityWord hF' q V hF hPos hTrans) hGood).trans
    (Finset.sum_congr rfl fun j _ => extendedScore_congr _ _ e d j q rfl)

private def testPole {X : TorusChain} {n : ℕ} (i : ℕ) (g : ℕ → StepGrid) (x : X.Grp i)
    (V : Config (X.Grp (i + 1)) n) : Sph n :=
  V ((X.per i).blockOf (g i) (X.per (i + 1)) x)

private def testResidual {X : TorusChain} {n : ℕ} (i : ℕ) (g : ℕ → StepGrid)
    (b : ℕ → ℝ) (C : Lattice → Lattice → ℝ) (x : X.Grp i) (y : Option (X.Grp i))
    (d : Sph n → Amb n) (p : Config (X.Grp (i + 1)) n × Config (X.Grp i) n) : ℝ :=
  inner ℝ (d (testPole i g x p.1)) (locFreeResidual (X := X) g b C i x y p.2 p.1)

private structure ResidualTests {X : TorusChain} {n : ℕ}
    (i : ℕ) (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (C : Lattice → Lattice → ℝ)
    (x : X.Grp i) (y : Option (X.Grp i)) (r : ℝ) (d : Sph n → Amb n) (M A : ℝ) where
  S : Config (X.Grp (i + 1)) n × Config (X.Grp i) n → ℝ
  T : Config (X.Grp (i + 1)) n × Config (X.Grp i) n → ℝ
  measurable_S : Measurable S
  measurable_T : Measurable T
  score_bound : ∀ p, |S p| ≤ M
  driver_bound : ∀ p, |T p| ≤ A
  ibp (k : ℕ) (V : Config (X.Grp (i + 1)) n) :
    (∫ q, testResidual i g b C x y d (V, q) ^ (k + 1) * S (V, q) ∂X.locBelow g b β i V) =
      ∫ q, (k + 1) * testResidual i g b C x y d (V, q) ^ k * T (V, q) ∂X.locBelow g b β i V
  score_eq (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
      (hchart : ∀ j, ((X.per i).graphDist x j : ℝ) ≤ r →
        3 / 4 < inner ℝ (testPole i g x V : Amb n) (q j : Amb n)) :
    locConditionalScore g b β i (testPole i g x V)
      (locScoreDirection C i x y r (d (testPole i g x V))) q V = S (V, q)

private abbrev TestPair (X : TorusChain) (n i : ℕ) :=
  Config (X.Grp (i + 1)) n × Config (X.Grp i) n

private def testSlope {X : TorusChain} {n i : ℕ} (g : ℕ → StepGrid) (x : X.Grp i)
    (d : Sph n → Amb n) (Φ : (X.Grp i → Amb n) × (X.Grp (i + 1) → Amb n) → ℝ)
    (p : TestPair X n i) (j : X.Grp i) : ℝ :=
  negativeLogGradient (fun v => Φ (v, ambientConfig p.1)) p.2 j
    (spinGenerator (testPole i g x p.1 : Amb n) (d (testPole i g x p.1)) (p.2 j))

private def testScore {X : TorusChain} {n i : ℕ} (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (x : X.Grp i) (d : Sph n → Amb n) (c : X.Grp i → ℝ)
    (Φ : (X.Grp i → Amb n) × (X.Grp (i + 1) → Amb n) → ℝ) (p : TestPair X n i) : ℝ :=
  ∑ j, extendedScore (Real.sqrt (b i)) (c j) (testPole i g x p.1) (d (testPole i g x p.1))
    j (fun q => testSlope g x d Φ (p.1, q) j) p.2

private def testDriver {X : TorusChain} {n i : ℕ} (g : ℕ → StepGrid)
    (x : X.Grp i) (d : Sph n → Amb n) (a c : X.Grp i → ℝ) (p : TestPair X n i) : ℝ :=
  ∑ j, extendedDriver (c j) (a j) (testPole i g x p.1) (d (testPole i g x p.1)) j p.2

private theorem residualTestsOfJoint {X : TorusChain} {n i : ℕ} {g : ℕ → StepGrid}
    {b : ℕ → ℝ} {β : ℝ} (C : Lattice → Lattice → ℝ) (x : X.Grp i)
    (y : Option (X.Grp i)) (r : ℝ) (d : Sph n → Amb n) (hd : Measurable d)
    (hd₀ : ∀ e : Sph n, inner ℝ (e : Amb n) (d e) = 0 ∧ ‖d e‖ ≤ 1)
    (B K M R : ℝ) (hK : 1 ≤ K) (hR : 0 ≤ R) (hb : 1 ≤ b i)
    (hSb : (2 * B) * (K * (R + 1)) ≤ M)
    (hC : ∑ j, |truncatedCovRow C i x y r j| ≤ 2 * B)
    (hChart : ∀ (e q : Sph n) (v : Amb n), ‖v‖ ≤ 1 →
      let ξ := inner ℝ (e : Amb n) (q : Amb n)
      |chartReciprocal ξ| ≤ K ∧ |deriv chartReciprocal ξ * inner ℝ v (q : Amb n)| ≤ K ∧
        |chartReciprocal ξ * ξ * ‖v‖ ^ 2| ≤ K)
    {F : (X.Grp i → Amb n) × (X.Grp (i + 1) → Amb n) → ℝ}
    (hF : ContDiff ℝ 1 F)
    (hF₀ : ∀ (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n),
      0 < F (ambientConfig q, ambientConfig V))
    (hFe : ∀ (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n),
      F (ambientConfig q, ambientConfig V) =
        X.locDensity g b β i q * X.locTransition g b i q V)
    (hpos' : ∀ V : Config (X.Grp (i + 1)) n, 0 < X.locDensity g b β (i + 1) V)
    (hD : ∀ p : TestPair X n i, ∀ j, |testSlope g x d F p j| ≤ R)
    (hscore : ∀ (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n),
      (∀ j, ((X.per i).graphDist x j : ℝ) ≤ r →
        3 / 4 < inner ℝ (testPole i g x V : Amb n) (q j : Amb n)) →
      locConditionalScore g b β i (testPole i g x V)
        (locScoreDirection C i x y r (d (testPole i g x V))) q V =
        testScore g b x d (truncatedCovRow C i x y r) F (V, q)) :
    Nonempty (ResidualTests i g b β C x y r d M ((2 * B) * K)) := by
  let pole := testPole (n := n) i g x
  let a := readoutWeights x y
  let c := truncatedCovRow C i x y r
  have hpole : Measurable pole := measurable_pi_apply _
  have hs₁ : 1 ≤ Real.sqrt (b i) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hb
  have hbds (p : TestPair X n i) :
      |testScore g b x d c F p| ≤ M ∧ |testDriver g x d a c p| ≤ (2 * B) * K := by
    have ht := extendedTestsBounds hs₁ a c (pole p.1) (d (pole p.1)) p.2
      (fun j q => testSlope g x d F (p.1, q) j) hK hR (hD p) hC (readoutWeights_abs x y)
      (fun j => hChart (pole p.1) (p.2 j) (d (pole p.1)) (hd₀ _).2)
    exact ⟨ht.1.trans hSb, ht.2⟩
  refine ⟨⟨testScore g b x d c F, testDriver g x d a c, ?_, ?_,
    (fun p => (hbds p).1), (fun p => (hbds p).2), ?_, hscore⟩⟩
  · exact scoreMeasurable (G := X.Grp i) (H := X.Grp (i + 1)) (n := n)
      (Real.sqrt (b i)) c (e := pole) (d := fun V => d (pole V)) hpole
      (hd.comp hpole) (F := F) hF hF₀
  · exact driverMeasurable (G := X.Grp i) (H := X.Grp (i + 1)) (n := n)
      a c (e := pole) (d := fun V => d (pole V)) hpole (hd.comp hpole)
  · intro k V
    exact sectionIdentity (X := X) g b β C x y a c rfl d (fun e => (hd₀ e).1) V k F
      (hF.comp (contDiff_id.prodMk contDiff_const)) (hFe · V) (hF₀ · V) (hpos' V)
      (zero_lt_one.trans_le hb)

private theorem prepareTests {X : TorusChain} {n i : ℕ} {g : ℕ → StepGrid}
    {b : ℕ → ℝ} {β : ℝ} {Areg : ℕ → ℝ}
    (hBlock : BlockKernel.Stmt) (hn : 2 ≤ n) (hreg : (g i).IsRegular Areg)
    (hT : (X.per i).IsCoarse (g i) (X.per (i + 1)))
    (hpos : ∀ q : Config (X.Grp i) n, 0 < X.locDensity g b β i q)
    (hpos' : ∀ V : Config (X.Grp (i + 1)) n, 0 < X.locDensity g b β (i + 1) V)
    {F : (X.Grp i → Amb n) → ℝ} (hF : ContDiff ℝ 1 F)
    (hF' : ∀ q, F (ambientConfig q) = X.locDensity g b β i q)
    (C : Lattice → Lattice → ℝ) (x : X.Grp i) (y : Option (X.Grp i)) (r : ℝ)
    (d : Sph n → Amb n) (hd : Measurable d)
    (hd₀ : ∀ e : Sph n, inner ℝ (e : Amb n) (d e) = 0 ∧ ‖d e‖ ≤ 1)
    (E : ℕ) (Ca Cb B K M : ℝ) (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb)
    (hK₁ : 1 ≤ K) (hb : 1 ≤ b i)
    (hSb : (2 * B) * (K * (2 * (Ca * b i + Cb * b i ^ E) + 1)) ≤ M)
    (hC : ∑ j, |truncatedCovRow C i x y r j| ≤ 2 * B)
    (hChart : ∀ (e q : Sph n) (v : Amb n), ‖v‖ ≤ 1 →
      let ξ := inner ℝ (e : Amb n) (q : Amb n)
      |chartReciprocal ξ| ≤ K ∧ |deriv chartReciprocal ξ * inner ℝ v (q : Amb n)| ≤ K ∧
        |chartReciprocal ξ * ξ * ‖v‖ ^ 2| ≤ K)
    (ha : ∀ j (R : Amb n →L[ℝ] Amb n), SpinSkew R → ‖R‖ ≤ 1 → ∀ q,
      |locWordDeriv [(j, R)] (X.locAction g b β i) q| ≤ Ca * b i)
    (hc : ∀ u : (g i).block, ∀ (R : Amb n →L[ℝ] Amb n), SpinSkew R → ‖R‖ ≤ 1 → ∀ q,
      |locWordDeriv [(.inl u, R)] (fun p => Real.log (ambientBlock (g i) (b i)
        (ambientConfig p))) q| ≤ Cb * b i ^ E) :
    Nonempty (ResidualTests i g b β C x y r d M ((2 * B) * K)) := by
  have hb₀ := zero_lt_one.trans_le hb
  let Φ := ambientJoint (X := X) g b i F
  have hTrans := locTransition_pos hBlock hn X g Areg b i hreg hb₀
  have hΦ : ContDiff ℝ 1 Φ :=
    (hF.comp contDiff_fst).mul (ambientTransition_smooth hBlock hn X g Areg b i hreg hb₀)
  have hΦ₀ (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) :
      0 < Φ (ambientConfig q, ambientConfig V) := by
    dsimp only [Φ]
    rw [ambientJoint_onSpins hF']
    exact mul_pos (hpos q) (hTrans q V)
  apply residualTestsOfJoint C x y r d hd hd₀ B K M (2 * (Ca * b i + Cb * b i ^ E))
    hK₁ (by positivity) hb hSb hC hChart hΦ hΦ₀ (ambientJoint_onSpins hF') hpos'
  · intro p j
    exact jointGradientBound hBlock hn g b β i Areg hreg hb₀ hT hF hF' hpos E Ca Cb ha hc
      p.2 p.1 (testPole i g x p.1) (d (testPole i g x p.1)) (hd₀ _).2 j
  · intro q V hGood
    have hΦf : ContDiff ℝ 1 (fun p => Φ (p, ambientConfig V)) :=
      hΦ.comp (contDiff_id.prodMk contDiff_const)
    exact chartTest_eq C x y r (testPole i g x V) (d (testPole i g x V)) (hd₀ _).1 hb₀
      q V (hΦf.differentiable (by simp)) hF' hpos (hTrans · V) hGood

theorem localEstimate {X : TorusChain} {n J : ℕ} {g : ℕ → StepGrid}
    {b : ℕ → ℝ} {β : ℝ} {Areg : ℕ → ℝ}
    (hBlock : BlockKernel.Stmt) (hn : 3 ≤ n) (i : Fin J)
    (hreg : ∀ l < J, (g l).IsRegular Areg ∧ 0 < b l)
    (hT : (X.per i.val).IsCoarse (g i) (X.per (i.val + 1)))
    (hcont : ∀ l ≤ J, Continuous (X.locDensity (n := n) g b β l))
    (hpos : ∀ l ≤ J, ∀ q, 0 < X.locDensity (n := n) g b β l q)
    (μ := X.locHistoryLaw (n := n) g b β J) [IsFiniteMeasure μ]
    (hK :
      let I := {l : Fin (J + 1) // i.succ ≤ l}
      let o : I := ⟨i.succ, le_rfl⟩
      let future : X.LocHistory J n → (∀ l : I, Config (X.Grp l.val.val) n) :=
        fun q l => q l.val
      ∃ reverse : Kernel (∀ l : I, Config (X.Grp l.val.val) n) (Config (X.Grp i) n),
        IsMarkovKernel reverse ∧ (∀ V, reverse V = X.locBelow g b β i (V o)) ∧
        (μ.map future) ⊗ₘ reverse = μ.map (fun q => (future q, q i.castSucc)))
    (C : Lattice → Lattice → ℝ) (x : X.Grp i) (y : Option (X.Grp i)) (r : ℝ)
    (p : ℕ) (hp : Even p) (hp₂ : 2 ≤ p)
    (d : Sph n → Amb n) (hd : Measurable d)
    (hd₀ : ∀ e : Sph n, inner ℝ (e : Amb n) (d e) = 0 ∧ ‖d e‖ ≤ 1)
    (W : X.LocHistory J n → ℝ) (hW : X.IsLocFuture (i.val + 1) W) (hW₂ : MemLp W 2 μ)
    (hW₀ : ∀ᵐ q ∂μ, 0 ≤ W q)
    (good : Set (X.LocHistory J n)) (hg : MeasurableSet good)
    (E : ℕ) (Ca Cb B K M : ℝ) (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb)
    (hB : 0 ≤ B) (hK₁ : 1 ≤ K) (hM : 1 ≤ M)
    (hb : 1 ≤ b i) (hb' : b (i.val + 1) ≤ 4 * b i)
    (hZb : (2 + 4 * B) * b i ≤ M)
    (hSb : (2 * B) * (K * (2 * (Ca * b i + Cb * b i ^ E) + 1)) ≤ M)
    (hC : ∑ j, |truncatedCovRow C i x y r j| ≤ 2 * B)
    (hP : ∀ j, Summable (fun k => ‖(g i).pred C j k‖) ∧ (∑' k, ‖(g i).pred C j k‖) ≤ B)
    (hChart : ∀ (e q : Sph n) (v : Amb n), ‖v‖ ≤ 1 →
      let ξ := inner ℝ (e : Amb n) (q : Amb n)
      |chartReciprocal ξ| ≤ K ∧ |deriv chartReciprocal ξ * inner ℝ v (q : Amb n)| ≤ K ∧
        |chartReciprocal ξ * ξ * ‖v‖ ^ 2| ≤ K)
    (ha : ∀ j (R : Amb n →L[ℝ] Amb n), SpinSkew R → ‖R‖ ≤ 1 → ∀ q,
      |locWordDeriv [(j, R)] (X.locAction g b β i) q| ≤ Ca * b i)
    (hc : ∀ u : (g i).block, ∀ (R : Amb n →L[ℝ] Amb n), SpinSkew R → ‖R‖ ≤ 1 → ∀ q,
      |locWordDeriv [(.inl u, R)] (fun p => Real.log (ambientBlock (g i) (b i)
        (ambientConfig p))) q| ≤ Cb * b i ^ E) :
    let pole := fun V : Config (X.Grp (i.val + 1)) n =>
      V ((X.per i.val).blockOf (g i) (X.per (i.val + 1)) x)
    (∀ q ∈ good, ∀ j, ((X.per i.val).graphDist x j : ℝ) ≤ r →
      3 / 4 < inner ℝ (pole (q i.succ) : Amb n) (q i.castSucc j : Amb n)) →
    (∀ q ∈ good,
      |locConditionalScore g b β i.val (pole (q i.succ))
        (locScoreDirection C i x y r (d (pole (q i.succ)))) (q i.castSucc) (q i.succ) -
        inner ℝ (d (pole (q i.succ)))
          (locFreeResidual (X := X) g b C i x y (q i.castSucc) (q i.succ))| ≤ 1) →
    let Z (q : X.LocHistory J n) := inner ℝ (d (pole (q i.succ)))
      (locFreeResidual (X := X) g b C i x y (q i.castSucc) (q i.succ))
    locMoment μ p W Z ≤
      ENNReal.ofReal (4 * (1 + Real.sqrt ((2 * B) * K)) * Real.sqrt p) *
        locMoment μ p W (fun _ => 1) +
      (ENNReal.ofReal (4 * M ^ p) * μ goodᶜ ^ (1 / 2 : ℝ)) ^ (p : ℝ)⁻¹ *
        eLpNorm W 2 μ ^ (p : ℝ)⁻¹ := by
  classical
  intro pole hgood hscore Z
  have hi : i.val ≤ J := i.isLt.le
  have hi' : i.val + 1 ≤ J := i.isLt
  have h₂ : 2 ≤ n := by omega
  obtain ⟨F, hF, hF'⟩ := densityExtension hBlock h₂ X g Areg b β i
    (fun k hk => hreg k (hk.trans i.isLt)) (fun k hk => hcont k (hk.le.trans hi))
  obtain ⟨τ⟩ := prepareTests hBlock h₂ (hreg i i.isLt).1 hT (hpos i hi) (hpos _ hi')
    hF hF' C x y r d hd hd₀ E Ca Cb B K M hCa hCb hK₁ hb hSb hC hChart ha hc
  have hmZ : Measurable (testResidual i g b C x y d) := residualPair_measurable g b C x y d hd
  have hZ' (p : Config (X.Grp (i.val + 1)) n × Config (X.Grp i) n) :
      |testResidual i g b C x y d p| ≤ M :=
    (residual_abs_bound g b C i x y p.2 p.1 _ (hd₀ _).2 hB hP hb hb').trans hZb
  have hg' (q : X.LocHistory J n) (hq : q ∈ good) :
      |testResidual i g b C x y d (q i.succ, q i.castSucc) - τ.S (q i.succ, q i.castSucc)| ≤ 1 := by
    rw [← τ.score_eq (q i.castSucc) (q i.succ) (hgood q hq), abs_sub_comm]
    exact hscore q hq
  exact momentFromTests i hn μ hK hmZ τ.measurable_S τ.measurable_T hM (by positivity) hZ'
    τ.score_bound τ.driver_bound W hW hW₂ hW₀ good hg hg' p hp hp₂ τ.ibp

end

end SigmaModel.LocFreeMoment





