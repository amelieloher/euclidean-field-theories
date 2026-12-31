module

public import SigmaModel.Proofs.Cost.AngleChord.PathData

/-! Bounds on the weighted defects and their Bayes means (L5007–L5011). -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel.CostAngleChord.PathData

variable {n J l h : ℕ} {X : TorusChain} {g : ℕ → StepGrid} {β : ℝ}
  {b : ℕ → ℝ} {Ag : ℕ → ℝ} {p : ℝ≥0} {x : Lattice}
  (R : PathData n J l h X g β b Ag p x)

theorem mean_measurable (i : Fin J) (hi : l ≤ i.val) (hi' : i.val < l + h) :
    Measurable (R.mean i) := by
  rcases i with ⟨i, hiJ⟩
  change l ≤ i at hi
  change i < l + h at hi'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  have hm : m < h := by omega
  have he : R.mean ⟨l + m, hiJ⟩ = R.D.amplitude m x • fun v =>
      ∫ u, R.D.defect X m x u v ∂X.locBelow g b β (l + m) v := funext (R.mean_at m hm)
  rw [he]
  exact (R.bias m hm).1.measurable.const_smul (R.D.amplitude m x)

theorem mean_bound (i : Fin J) (v : Config (X.Grp (i + 1)) n) :
    ‖R.mean i v‖ ≤ 2 * ((1 + R.A) * R.A) := by
  let B := LocHistoryProof.bayesKernel (n := n) X g b β i
  have hB : B v = X.locBelow g b β i v :=
    LocHistoryProof.bayes_eq_below X g b β BlockKernel.proof Ag (by have := R.hn; omega)
      R.regular i i.isLt v
  let : IsMarkovKernel B := LocHistoryProof.bayes_markov X g b β BlockKernel.proof Ag
    (by have := R.hn; omega) R.regular i i.isLt
  unfold mean
  rw [← hB]
  have hb := norm_integral_le_of_norm_le_const (μ := B v)
    (C := 2 * ((1 + R.A) * R.A))
    (f := fun u => R.test i.castSucc u - R.test i.succ v)
    (.of_forall fun u => (norm_sub_le _ _).trans
      (by linarith [R.test_bound i.castSucc u, R.test_bound i.succ v]))
  simpa only [probReal_univ, mul_one] using hb

theorem mean_lp (i : Fin J) (hi : l ≤ i.val) (hi' : i.val < l + h) :
    lpNorm (fun v : X.LocHistory J n => R.mean i (v i.succ)) (p : ℝ≥0∞) R.μ ≤
      (1 + R.A) * R.C * R.r ^ 2 := by
  rcases i with ⟨i, hiJ⟩
  change l ≤ i at hi
  change i < l + h at hi'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  have hm : m < h := by omega
  let j : Fin J := ⟨l + m, hiJ⟩
  have h := lift_moment R.hn R.compat R.regular j.succ p _ _
    (mul_nonneg R.hC (sq_nonneg _)) (R.bias m hm)
  have he : (fun v : X.LocHistory J n => R.mean j (v j.succ)) =
      R.D.amplitude m x • fun v : X.LocHistory J n =>
        ∫ u, R.D.defect X m x u (v j.succ) ∂X.locBelow g b β (l + m) (v j.succ) := by
    funext v
    exact R.mean_at m hm _
  change lpNorm (fun v : X.LocHistory J n => R.mean j (v j.succ)) _ _ ≤ _
  rw [he, lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul (R.zBound m hm.le) h.2 lpNorm_nonneg (by linarith [R.hA])

theorem centre_lp (m : ℕ) (hm : m ≤ h) :
    let i : Fin (J + 1) := ⟨l + m, by have := R.hk; omega⟩
    let u := fun v : X.LocHistory J n => R.centre m (v i)
    MemLp u (p : ℝ≥0∞) R.μ ∧ lpNorm u (p : ℝ≥0∞) R.μ = 1 := by
  intro i u
  have hmeas : Measurable u :=
    (R.centre_measurable m).comp (measurable_pi_apply i)
  refine ⟨MemLp.of_bound hmeas.aestronglyMeasurable 1 (.of_forall fun v => by
    rw [show u v = R.centre m (v i) from rfl, R.centre_norm]), ?_⟩
  rw [← lpNorm_norm hmeas.aestronglyMeasurable]
  have h1 : (fun v => ‖u v‖) = fun _ => (1 : ℝ) := funext fun v => R.centre_norm m (v i)
  rw [h1]
  have hp0 : p ≠ 0 := by
    intro he
    have hh := R.hp
    rw [he] at hh
    norm_num at hh
  simpa using lpNorm_const (ENNReal.coe_ne_zero.mpr hp0)
    (IsProbabilityMeasure.ne_zero R.μ) (1 : ℝ)

theorem eval_lp (m : ℕ) (hm : m ≤ h) :
    let i : Fin (J + 1) := ⟨l + m, by have := R.hk; omega⟩
    let f := fun v : X.LocHistory J n => R.D.eval (X.per (l + m)) m x (v i)
    let u := fun v : X.LocHistory J n => R.centre m (v i)
    MemLp f (p : ℝ≥0∞) R.μ ∧ lpNorm (f - u) (p : ℝ≥0∞) R.μ ≤ R.C * R.r := by
  intro i f u
  have hm' := lift_moment R.hn R.compat R.regular i p _ _
    (mul_nonneg R.hC R.hr.le) (R.close m hm)
  have hu := R.centre_lp m hm
  refine ⟨?_, hm'.2⟩
  have he : f = (f - u) + u := by abel
  rw [he]
  exact hm'.1.add hu.1

theorem parent_lp (m : ℕ) (hm : m < h) :
    let i : Fin J := ⟨l + m, by have := R.hk; omega⟩
    let u := fun v : X.LocHistory J n => R.centre m (v i.castSucc)
    let u' := fun v : X.LocHistory J n => R.centre (m + 1) (v i.succ)
    lpNorm (u - u') (p : ℝ≥0∞) R.μ ≤ R.Cpar * R.r := by
  intro i u u'
  have hmu : StronglyMeasurable (u - u') :=
    ((R.centre_measurable m).comp (measurable_pi_apply i.castSucc)).stronglyMeasurable.sub
      (((R.centre_measurable (m + 1)).comp (measurable_pi_apply i.succ)).stronglyMeasurable)
  apply (lp_of_eLp_le hmu (mul_nonneg R.hCpar R.hr.le) ?_).2
  let f : X.LocHistory J n → Amb n := fun v =>
    (v i.castSucc ((X.per i).proj (ancestor g l x m)) : Amb n) -
      v i.succ ((X.per i).blockOf (g i) (X.per (i + 1))
        ((X.per i).proj (ancestor g l x m)))
  have hf : Continuous f := by dsimp [f]; fun_prop
  refine (eLpNorm_congr_norm_ae hmu.aestronglyMeasurable hf.aestronglyMeasurable
    (.of_forall fun v => ?_)).trans_le (R.parent m hm)
  change ‖R.centre m (v i.castSucc) - R.centre (m + 1) (v i.succ)‖ = _
  rw [centre, centre, harmonic_one_eq, harmonic_one_eq, ← map_sub,
    LinearIsometryEquiv.norm_map]
  change _ = ‖(v i.castSucc ((X.per i).proj (ancestor g l x m)) : Amb n) -
    v i.succ ((X.per i).blockOf (g i) (X.per (i + 1))
      ((X.per i).proj (ancestor g l x m)))‖
  rw [Tools.blockOf_proj (R.lawful i i.isLt) (R.compat i i.isLt)]
  rfl

theorem step_lp (i : Fin J) (hi : l ≤ i.val) (hi' : i.val < l + h) :
    lpNorm (fun v : X.LocHistory J n => R.test i.castSucc (v i.castSucc) -
      R.test i.succ (v i.succ)) (p : ℝ≥0∞) R.μ ≤
      ((1 + R.A) * (2 * R.C + R.Cpar) + R.Cz) * R.r := by
  rcases i with ⟨i, hiJ⟩
  change l ≤ i at hi
  change i < l + h at hi'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  have hm : m < h := by omega
  let j : Fin J := ⟨l + m, hiJ⟩
  let f := fun v : X.LocHistory J n => R.D.eval (X.per (l + m)) m x (v j.castSucc)
  let f' := fun v : X.LocHistory J n =>
    R.D.eval (X.per (l + (m + 1))) (m + 1) x (v j.succ)
  let u := fun v : X.LocHistory J n => R.centre m (v j.castSucc)
  let u' := fun v : X.LocHistory J n => R.centre (m + 1) (v j.succ)
  let z := R.D.amplitude m x
  let z' := R.D.amplitude (m + 1) x
  have hf := R.eval_lp m hm.le
  have hf' := R.eval_lp (m + 1) hm
  have hu := R.centre_lp m hm.le
  have hu' := R.centre_lp (m + 1) hm
  have hp : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast (show (1 : ℝ) ≤ p by linarith [R.hp])
  have he : (fun v : X.LocHistory J n =>
      R.test j.castSucc (v j.castSucc) - R.test j.succ (v j.succ)) = z • f - z' • f' := by
    funext v
    change R.test ⟨l + m, _⟩ _ - R.test ⟨l + (m + 1), _⟩ _ = _
    rw [R.test_at m hm.le, R.test_at (m + 1) hm]
    rfl
  change lpNorm (fun v : X.LocHistory J n =>
    R.test j.castSucc (v j.castSucc) - R.test j.succ (v j.succ)) _ _ ≤ _
  rw [he]
  refine (weighted_difference_bound hp f f' u u' z z' hf.1 hf'.1 hu.1 hu'.1).trans ?_
  rw [show lpNorm u' (p : ℝ≥0∞) R.μ = 1 from hu'.2, mul_one]
  have h₁ := mul_le_mul (R.zBound m hm.le) hf.2 lpNorm_nonneg (by linarith [R.hA])
  have h₂ := mul_le_mul (R.zBound m hm.le) (R.parent_lp m hm) lpNorm_nonneg
    (by linarith [R.hA])
  have h₃ := mul_le_mul (R.zBound (m + 1) hm) hf'.2 lpNorm_nonneg (by linarith [R.hA])
  exact (add_le_add (add_le_add (add_le_add h₁ h₂) (R.zDiff m hm)) h₃).trans_eq (by ring)

end SigmaModel.CostAngleChord.PathData

