module

public import SigmaModel.Proofs.Cost.AngleChord.PathSteps
public import SigmaModel.Proofs.Cost.AngleChord.ReverseSum

/-! The completed martingale telescope and its endpoint correction, L5012–L5018. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.CostAngleChord.PathData

variable {n J l h : ℕ} {X : TorusChain} {g : ℕ → StepGrid} {β : ℝ}
  {b : ℕ → ℝ} {Ag : ℕ → ℝ} {p : ℝ≥0} {x : Lattice}
  (R : PathData n J l h X g β b Ag p x)

theorem endpoint_bound :
    let i : Fin (J + 1) := ⟨l + h, Nat.lt_succ_of_le R.hk⟩
    lpNorm (fun v : X.LocHistory J n => R.test i (v i) - R.centre h (v i))
      (p : ℝ≥0∞) R.μ ≤ (1 + R.A) * R.C * R.r + |R.D.amplitude h x - 1| := by
  intro i
  let z := R.D.amplitude h x
  let f := fun v : X.LocHistory J n => R.D.eval (X.per (l + h)) h x (v i)
  let u := fun v : X.LocHistory J n => R.centre h (v i)
  have hf := R.eval_lp h le_rfl
  have hu := R.centre_lp h le_rfl
  have he : (fun v : X.LocHistory J n => R.test i (v i) - R.centre h (v i)) =
      z • (f - u) + (z - 1) • u := by
    funext v
    change R.test ⟨l + h, Nat.lt_succ_of_le R.hk⟩ (v i) - R.centre h (v i) = _
    rw [R.test_at h le_rfl]
    change z • f v - u v = z • (f v - u v) + (z - 1) • u v
    module
  rw [he]
  have hp : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast (show (1 : ℝ) ≤ p by linarith [R.hp])
  refine (lpNorm_add_le ((hf.1.sub hu.1).const_smul z) hp).trans ?_
  simp only [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs,
    show lpNorm u (p : ℝ≥0∞) R.μ = 1 from hu.2, mul_one]
  have h := mul_le_mul (R.zBound h le_rfl) hf.2 lpNorm_nonneg (by linarith [R.hA])
  nlinarith only [h]

theorem chord_bound :
    eLpNorm (fun v : X.LocHistory J n =>
      (v ⟨l, by have := R.hk; omega⟩ ((X.per l).proj x) : Amb n) -
      v ⟨l + h, Nat.lt_succ_of_le R.hk⟩ ((X.per (l + h)).proj (ancestor g l x h)))
      (p : ℝ≥0∞) R.μ ≤ ENNReal.ofReal
      (Real.sqrt (((p : ℝ) - 1) * h) *
        (((1 + R.A) * (2 * R.C + R.Cpar) + R.Cz) * R.r + (1 + R.A) * R.C * R.r ^ 2) +
        h * ((1 + R.A) * R.C * R.r ^ 2) +
        (1 + R.A) * R.C * R.r + |R.D.amplitude h x - 1|) := by
  let i : Fin (J + 1) := ⟨l, by have := R.hk; omega⟩
  let j : Fin (J + 1) := ⟨l + h, Nat.lt_succ_of_le R.hk⟩
  let f := fun v : X.LocHistory J n => R.test i (v i)
  let g' := fun v : X.LocHistory J n => R.test j (v j)
  let u := fun v : X.LocHistory J n => R.centre h (v j)
  let a := ((1 + R.A) * (2 * R.C + R.Cpar) + R.Cz) * R.r
  let c := (1 + R.A) * R.C * R.r ^ 2
  have hA := R.hA
  have hC := R.hC
  have hpar := R.hCpar
  have hz := R.hCz
  have hr := R.hr
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hp : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast (show (1 : ℝ) ≤ p by linarith [R.hp])
  have hrev := reverse_test_bound R.hn R.compat R.regular l h R.hk (p : ℝ) R.hp
    R.test R.mean R.test_measurable R.mean_measurable ((1 + R.A) * R.A) a c
    (by positivity) ha hc R.test_bound (fun i _ _ => R.mean_bound i)
    (fun _ _ _ _ => rfl)
    (by simpa only [ENNReal.ofReal_coe_nnreal, μ, a] using R.step_lp)
    (by simpa only [ENNReal.ofReal_coe_nnreal, μ, c] using R.mean_lp)
  have hrev' : lpNorm (f - g') (p : ℝ≥0∞) R.μ ≤
      Real.sqrt (((p : ℝ) - 1) * h) * (a + c) + h * c := by
    change lpNorm (fun v => f v - g' v) (p : ℝ≥0∞) R.μ ≤ _
    rw [ENNReal.ofReal_coe_nnreal] at hrev
    exact hrev
  have hmem (k : Fin (J + 1)) : MemLp (fun v : X.LocHistory J n => R.test k (v k))
      (p : ℝ≥0∞) R.μ :=
    MemLp.of_bound ((R.test_measurable k).comp (measurable_pi_apply k)).aestronglyMeasurable
      _ (.of_forall fun v => R.test_bound k (v k))
  have hfu := (lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub (hmem i) (hmem j) hp).trans
    (add_le_add hrev' R.endpoint_bound)
  have hmemu := (R.centre_lp h le_rfl).1
  have hmemdiff : MemLp (f - u) (p : ℝ≥0∞) R.μ := (hmem i).sub hmemu
  have hf (v : X.LocHistory J n) :
      f v = harmonic 1 (v i ((X.per l).proj x)) := by
    change R.test i (v i) = _
    have he := R.test_at 0 (Nat.zero_le h)
    simp only [Nat.add_zero] at he
    rw [he, SpinPredictionData.amplitude, Finset.range_zero, Finset.prod_empty, one_smul,
      R.initial]
  have he : eLpNorm (fun v : X.LocHistory J n =>
      (v i ((X.per l).proj x) : Amb n) -
      v j ((X.per (l + h)).proj (ancestor g l x h))) (p : ℝ≥0∞) R.μ =
      eLpNorm (f - u) (p : ℝ≥0∞) R.μ := by
    refine eLpNorm_congr_norm_ae (by
      apply Continuous.aestronglyMeasurable
      fun_prop) hmemdiff.aestronglyMeasurable (.of_forall fun v => ?_)

    rw [Pi.sub_apply, hf, show u v = R.centre h (v j) from rfl, centre,
      harmonic_one_eq, harmonic_one_eq, ← map_sub, LinearIsometryEquiv.norm_map]
  change eLpNorm (fun v : X.LocHistory J n =>
    (v i ((X.per l).proj x) : Amb n) -
      v j ((X.per (l + h)).proj (ancestor g l x h))) _ _ ≤ _
  rw [he, ← ofReal_lpNorm hmemdiff]
  apply ENNReal.ofReal_le_ofReal
  exact hfu.trans_eq (by dsimp [a, c]; ring)

end SigmaModel.CostAngleChord.PathData
