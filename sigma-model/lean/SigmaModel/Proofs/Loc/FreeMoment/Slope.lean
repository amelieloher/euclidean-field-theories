module

public import SigmaModel.Proofs.Loc.FreeMoment.TransitionDerivative
public import SigmaModel.Proofs.Loc.FreeMoment.Readout
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Global score bounds and agreement with the chart score for `LocFreeMoment` (L3075, L3083). -/

@[expose] public section

namespace SigmaModel.LocFreeMoment

open Bg

noncomputable section

def ambientJoint {X : TorusChain} {n : ℕ} (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (i : ℕ) (F : (X.Grp i → Amb n) → ℝ)
    (p : (X.Grp i → Amb n) × (X.Grp (i + 1) → Amb n)) : ℝ :=
  F p.1 * ambientTransition X g b i p

theorem ambientJoint_onSpins {X : TorusChain} {n : ℕ} {g : ℕ → StepGrid} {b : ℕ → ℝ}
    {β : ℝ} {i : ℕ} {F : (X.Grp i → Amb n) → ℝ}
    (hF' : ∀ q, F (ambientConfig q) = X.locDensity g b β i q)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) :
    ambientJoint g b i F (ambientConfig q, ambientConfig V) =
      X.locDensity g b β i q * X.locTransition g b i q V := by
  unfold ambientJoint
  rw [hF', ambientTransition_onSpins]

theorem jointDensityWord {X : TorusChain} {n : ℕ} {g : ℕ → StepGrid} {b : ℕ → ℝ}
    {β : ℝ} {i : ℕ} {F : (X.Grp i → Amb n) → ℝ}
    (hF' : ∀ q, F (ambientConfig q) = X.locDensity g b β i q)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hF : Differentiable ℝ (fun p => ambientJoint g b i F (p, ambientConfig V)))
    (hp : ∀ q : Config (X.Grp i) n, 0 < X.locDensity g b β i q)
    (ht : ∀ q, 0 < X.locTransition g b i q V)
    (j : X.Grp i) (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) :
    locWordDeriv [(j, A)] (fun q' => X.locAction g b β i q' -
      Real.log (X.locTransition g b i q' V)) q =
      negativeLogGradient (fun p => ambientJoint g b i F (p, ambientConfig V)) q j (A (q j)) := by
  have hf (q' : Config (X.Grp i) n) :
      -Real.log (ambientJoint g b i F (ambientConfig q', ambientConfig V)) =
        X.locAction g b β i q' - Real.log (X.locTransition g b i q' V) := by
    rw [ambientJoint_onSpins hF', Real.log_mul (hp q').ne' (ht q').ne',
      TorusChain.locAction, neg_add_rev, sub_eq_add_neg, add_comm]
  have h := logDensityWord hF q
    (by rw [ambientJoint_onSpins hF']; exact mul_pos (hp q) (ht q)) j A hA
  have hg : (fun q' => -Real.log (ambientJoint g b i F (ambientConfig q', ambientConfig V))) =
      fun q' => X.locAction g b β i q' - Real.log (X.locTransition g b i q' V) :=
    funext hf
  exact hg ▸ h

theorem jointGradientBound {X : TorusChain} {n : ℕ}
    (hBlock : BlockKernel.Stmt) (hn : 2 ≤ n)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (i : ℕ) (Areg : ℕ → ℝ)
    (hg : (g i).IsRegular Areg) (hb : 0 < b i)
    (hT : (X.per i).IsCoarse (g i) (X.per (i + 1)))
    {F : (X.Grp i → Amb n) → ℝ} (hF : ContDiff ℝ 1 F)
    (hF' : ∀ q, F (ambientConfig q) = X.locDensity g b β i q)
    (hp : ∀ q : Config (X.Grp i) n, 0 < X.locDensity g b β i q)
    (E : ℕ) (Ca Cb : ℝ)
    (ha : ∀ j (A : Amb n →L[ℝ] Amb n), SpinSkew A → ‖A‖ ≤ 1 → ∀ q,
      |locWordDeriv [(j, A)] (X.locAction g b β i) q| ≤ Ca * b i)
    (hc : ∀ u : (g i).block, ∀ (A : Amb n →L[ℝ] Amb n), SpinSkew A → ‖A‖ ≤ 1 → ∀ q,
      |locWordDeriv [(.inl u, A)] (fun p => Real.log (ambientBlock (g i) (b i)
        (ambientConfig p))) q| ≤ Cb * b i ^ E)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (e : Sph n) (d : Amb n) (hd : ‖d‖ ≤ 1) (j : X.Grp i) :
    |negativeLogGradient (fun p => ambientJoint g b i F (p, ambientConfig V)) q j
      (spinGenerator (e : Amb n) d (q j))| ≤ 2 * (Ca * b i + Cb * b i ^ E) := by
  let A := spinGenerator (e : Amb n) d
  let R := (1 / 2 : ℝ) • A
  have hR : SpinSkew R := by
    intro u v
    simp only [R, smul_apply, real_inner_smul_left, real_inner_smul_right]
    rw [show inner ℝ (A u) v = -inner ℝ u (A v) from spinGenerator_skew (e : Amb n) d u v,
      mul_neg]
  have hRnorm : ‖R‖ ≤ 1 := by
    have hh := spinGenerator_norm (e : Amb n) d
    rw [spin_norm, mul_one] at hh
    rw [show ‖R‖ = (1 / 2 : ℝ) * ‖A‖ by
      simp [R, norm_smul]]
    change ‖A‖ ≤ 2 * ‖d‖ at hh
    linarith
  let Φ (p : X.Grp i → Amb n) := ambientJoint g b i F (p, ambientConfig V)
  have hΦ : Differentiable ℝ Φ := by
    apply ContDiff.differentiable _ (by simp : (1 : WithTop ℕ∞) ≠ 0)
    exact hF.mul ((ambientTransition_smooth hBlock hn X g Areg b i hg hb).comp
      (contDiff_id.prodMk contDiff_const))
  have hh := jointDensityWord hF' q V hΦ hp
    (fun q' => locTransition_pos hBlock hn X g Areg b i hg hb q' V) j R hR
  obtain ⟨u, Q, ht⟩ := transitionLogDerivative hBlock hn X g b i Areg hg hb hT R hR j q V
  have loga := ((curveDensityDerivative (hF.differentiable (by simp)) q j R hR).log
    (by rw [rotateSite_zero, hF']; exact (hp q).ne')).neg
  have hloga : HasDerivAt (fun t => X.locAction g b β i (rotateSite j R hR t q))
      (-(fderiv ℝ F (ambientConfig q) (siteVelocity j (R (q j))) / F (ambientConfig q))) 0 := by
    change HasDerivAt (fun t => -Real.log (F (ambientConfig (rotateSite j R hR t q)))) _ 0 at loga
    simpa only [hF', TorusChain.locAction, rotateSite_zero] using loga
  have he₁ := locWordDeriv_eq_of_hasDeriv j R hR (X.locAction g b β i) q _ hloga
  have he₂ := locWordDeriv_eq_of_hasDeriv j R hR
    (fun q' => X.locAction g b β i q' - Real.log (X.locTransition g b i q' V))
    q _ (hloga.sub ht)
  rw [he₂, ← he₁] at hh
  have hbound := (abs_sub _ _).trans (add_le_add (ha j R hR hRnorm q) (hc u R hR hRnorm Q))
  have hscale : A (q j) = (2 : ℝ) • R (q j) := by
    simp only [R, smul_apply, smul_smul]
    norm_num
  change |negativeLogGradient Φ q j (A (q j))| ≤ _
  rw [hscale, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left (hh ▸ hbound) (by norm_num)

theorem extendedScore_eq_chart {X : TorusChain} {n : ℕ}
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (i : ℕ) (C : Lattice → Lattice → ℝ)
    (x : X.Grp i) (y : Option (X.Grp i)) (r : ℝ) (e : Sph n) (d : Amb n)
    (hd : inner ℝ (e : Amb n) d = 0) (hb : 0 < b i)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (Λ : X.Grp i → Amb n →L[ℝ] ℝ)
    (hW : ∀ j A, SpinSkew A → locWordDeriv [(j, A)] (fun q' => X.locAction g b β i q' -
      Real.log (X.locTransition g b i q' V)) q = Λ j (A (q j)))
    (hξ : ∀ j, ((X.per i).graphDist x j : ℝ) ≤ r →
      3 / 4 < inner ℝ (e : Amb n) (q j : Amb n)) :
    locConditionalScore g b β i e (locScoreDirection C i x y r d) q V =
      ∑ j, extendedScore (Real.sqrt (b i)) (truncatedCovRow C i x y r j)
        e d j (fun _ => Λ j (spinGenerator (e : Amb n) d (q j))) q := by
  classical
  unfold locConditionalScore
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [scoreDirection_eq]
  rw [hW _ _ (spinGenerator_skew _ _)]
  by_cases hj : ((X.per i).graphDist x j : ℝ) ≤ r
  · exact chartScoreSite (b i) hb e (q j) d _ hd (hξ j hj) (Λ j)
  · simp [extendedScore, truncatedCovRow, hj, spinGenerator_apply]

end

end SigmaModel.LocFreeMoment
