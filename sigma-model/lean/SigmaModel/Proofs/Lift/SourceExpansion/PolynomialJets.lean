module

public import SigmaModel.Proofs.Lift.InverseSource.PolynomialJets
public import SigmaModel.Proofs.Tools.Jet.Conversions
import SigmaModel.Proofs.Bg.Gauss.Charts.Difference

/-!
# Composing the source polynomials with the common coordinates (L4032–L4035)

The composition error retains the small error in the coordinate arrays,
independently of their dimensions.
-/

public section

namespace SigmaModel.LiftSource

open LiftFlatScore Tools

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A polynomial of bounded degree evaluated on a bounded coordinate array. -/
theorem polynomial_comp_jet (r d : ℕ) (P : MvPolynomial I ℝ) (hP : P.totalDegree ≤ d)
    (f : E → I → ℝ) (x : E) {R : ℝ} (hR : 1 ≤ R) (hf : JetAt r f x R) :
    JetAt r (fun y => P.eval (f y)) x
      (r.factorial * (max 1 (d : ℝ)) ^ r * (2 ^ r) ^ d * R ^ (d + r) *
        liftPolyNorm (fun _ => 1) P) := by
  have hnorm : ‖f x‖ ≤ R := by
    simpa only [norm_iteratedFDeriv_zero] using hf.norm_le 0 (Nat.zero_le r)
  let L (i : I) : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have hL (i : I) : ‖L i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [one_mul]
    exact norm_le_pi_norm z i
  have hj := LiftInverseSource.polynomial_eval_jet P L hL r d hP (f x)
  have hj' : JetAt r (fun z : I → ℝ => P.eval z) (f x)
      ((max 1 (d : ℝ)) ^ r * (2 ^ r * R) ^ d * liftPolyNorm (fun _ => 1) P) := by
    refine hj.mono ?_
    have hnonneg : 0 ≤ liftPolyNorm (fun _ => 1) P := by
      unfold liftPolyNorm Finsupp.prod
      simp only [one_pow, Finset.prod_const_one, mul_one]
      positivity
    gcongr
    exact max_le hR hnorm
  have hh := hf.comp hj'
  rw [max_eq_right hR] at hh
  refine hh.mono ?_
  rw [mul_pow, pow_add]
  ring_nf
  exact le_rfl

/-- A polynomial test retains a small error in the coordinates through two
derivatives, at the price of a fixed higher logarithmic power. -/
theorem polynomial_comp_difference (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
        (P : MvPolynomial I ℝ) (_hP : P.totalDegree ≤ d)
        (f h : E → I → ℝ) (x : E) (R δ : ℝ), 1 ≤ R →
        JetAt 2 f x R → JetAt 2 h x R → JetAt 2 (fun t => f t - h t) x δ →
        JetAt 2 (fun t => P.eval (f t) - P.eval (h t)) x
          (C * R ^ (d + 2) * liftPolyNorm (fun _ => 1) P * δ) := by
  obtain ⟨C, hC, hcomp⟩ := Bg.JetNormCompDifference.proof 2
  let e := Real.exp 1
  let M := (max 1 (d : ℝ)) ^ 3 * (2 ^ (3 : ℕ) : ℝ) ^ d
  refine ⟨2 * C * e ^ 2 * M * (1 + 4 * e) ^ 2, by positivity, ?_⟩
  intro I E _ _ _ P hP f h x R δ hR hf hh hd
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hfval : ‖f x‖ ≤ R := by simpa only [norm_iteratedFDeriv_zero] using hf.norm_le 0 (by decide)
  have hhval : ‖h x‖ ≤ R := by simpa only [norm_iteratedFDeriv_zero] using hh.norm_le 0 (by decide)
  let L (i : I) : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have hL (i : I) : ‖L i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [one_mul]
    exact norm_le_pi_norm z i
  have hpoly : 0 ≤ liftPolyNorm (fun _ => 1) P := by
    unfold liftPolyNorm Finsupp.prod
    simp only [one_pow, Finset.prod_const_one, mul_one]
    positivity
  have outer (z : I → ℝ) (hz : ‖z‖ ≤ R) :
      JetAt 3 (fun u : I → ℝ => P.eval u) z (M * R ^ d * liftPolyNorm (fun _ => 1) P) := by
    refine (LiftInverseSource.polynomial_eval_jet P L hL 3 d hP z).mono ?_
    calc
      _ ≤ (max 1 (d : ℝ)) ^ 3 * (2 ^ (3 : ℕ) * R) ^ d *
          liftPolyNorm (fun _ => 1) P := by
        gcongr
        exact max_le hR hz
      _ = _ := by dsimp [M]; rw [mul_pow]; ring
  have hseg (z : I → ℝ) (hz : z ∈ segment ℝ (f x) (h x)) :
      ContDiffAt ℝ (2 + 1 : ℕ) (fun u : I → ℝ => P.eval u) z ∧
      Bg.jetNorm (2 + 1) (fun u : I → ℝ => P.eval u) z ≤
        e * (M * R ^ d * liftPolyNorm (fun _ => 1) P) := by
    have hmem : z ∈ Metric.closedBall (0 : I → ℝ) R :=
      (convex_closedBall _ _).segment_subset
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hfval)
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hhval) hz
    have hz' : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hmem
    exact ⟨(outer z hz').smooth, jetAt_jetNorm_le (outer z hz')⟩
  have hbound := hcomp (fun u : I → ℝ => P.eval u) f h x
    (e * (M * R ^ d * liftPolyNorm (fun _ => 1) P)) hf.smooth hh.smooth hseg
  have hA : 1 + Bg.jetNorm 2 (fun u => f u - f x) x +
        Bg.jetNorm 2 (fun u => h u - h x) x ≤ (1 + 4 * e) * R := by
    have h₁ := jetAt_jetNorm_le (hf.sub (JetAt.const 2 (f x) x))
    have h₂ := jetAt_jetNorm_le (hh.sub (JetAt.const 2 (h x) x))
    have h₁' : e * (R + ‖f x‖) ≤ 2 * e * R := by
      dsimp [e]
      nlinarith [Real.exp_pos 1, mul_le_mul_of_nonneg_left hfval (Real.exp_pos 1).le]
    have h₂' : e * (R + ‖h x‖) ≤ 2 * e * R := by
      dsimp [e]
      nlinarith [Real.exp_pos 1, mul_le_mul_of_nonneg_left hhval (Real.exp_pos 1).le]
    linarith [h₁.trans h₁', h₂.trans h₂']
  have hA₀ : 0 ≤ 1 + Bg.jetNorm 2 (fun u => f u - f x) x +
      Bg.jetNorm 2 (fun u => h u - h x) x := by
    unfold Bg.jetNorm Bg.jetNormOver
    positivity
  have hs := (polynomial_comp_jet 2 d P hP f x hR hf).smooth.sub
    (polynomial_comp_jet 2 d P hP h x hR hh).smooth
  refine (jetAt_of_jetNorm hs).mono ?_
  calc
    _ ≤ (Nat.factorial 2 : ℝ) *
        (C * (e * (M * R ^ d * liftPolyNorm (fun _ => 1) P)) *
          ((1 + 4 * e) * R) ^ 2 * (e * δ)) := by
      refine mul_le_mul_of_nonneg_left (hbound.trans ?_) (by positivity)
      refine mul_le_mul ?_ (jetAt_jetNorm_le hd) ?_ (by positivity)
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA₀ hA _) (by positivity)
      · unfold Bg.jetNorm Bg.jetNormOver
        positivity
    _ = _ := by norm_num; rw [pow_add, mul_pow]; ring

end SigmaModel.LiftSource
