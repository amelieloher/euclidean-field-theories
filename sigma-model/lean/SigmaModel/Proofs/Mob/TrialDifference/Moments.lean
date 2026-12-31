module

public import SigmaModel.Proofs.Mob.TrialDifference.Rotation
public import SigmaModel.Proofs.FormCalc.Cost.TraceRatio
public import SigmaModel.Statements.Mob.Trials
public import SigmaModel.Proofs.Cost.TraceLow.Conditional
public import SigmaModel.Proofs.Cost.TraceLow.Norms
public import SigmaModel.Proofs.Bg.Laws.Kernel.Locality

/-! Conditional trace envelopes for one level of the telescope, L5541–L5549. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.MobTrialDifference

open FormCalc CostTraceLow

variable {n R : ℕ} [NeZero R]

/-- The normalized trace bound follows from its positive excess moment. -/
theorem trace_ratio_moment (hn : 3 ≤ n) {v : ℕ} (hv : 0 < v)
    {β B h p δ : ℝ} (hβ : 0 < β) (hB : 0 < B) (hh : 0 < h)
    (hp : 1 ≤ p) (hδ : 0 ≤ δ) (a : Site R R)
    (ht : TraceBound (n := n) β B a v h p δ) :
    eLpNorm (traceRatio (n := n) β h a v) (ENNReal.ofReal p)
      (torusLaw β R R n) ≤ ENNReal.ofReal ((B / β) * (1 + δ)) := by
  obtain ⟨G, hGm, hG, hGa⟩ := ht
  let μ := torusLaw β R R n
  have : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  let t := B / β
  have ht0 : 0 < t := div_pos hB hβ
  obtain ⟨hm, hb, _⟩ :=
    (TraceRatioBounds.proof n R R (by omega) β hβ a v hv).1 h hh
  have hdom : ∀ᵐ η ∂μ, ‖traceRatio (n := n) β h a v η‖ ≤
      ‖t * (1 + G η)‖ := by
    filter_upwards [hGa] with η hη
    have he := hη.2
    rw [← div_div] at he
    change traceRatio β h a v η / t - 1 ≤ G η at he
    rw [Real.norm_of_nonneg (hb η).1,
      Real.norm_of_nonneg (mul_nonneg ht0.le (by linarith [hη.1]))]
    exact (div_le_iff₀ ht0).mp (by linarith) |>.trans_eq (mul_comm _ _)
  have hm1 : eLpNorm (fun η : Config (Site R R) n => 1 + G η)
      (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (1 + δ) := by
    change eLpNorm ((fun _ => (1 : ℝ)) + G) _ _ ≤ _
    refine (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)).trans ?_
    rw [eLpNorm_const _ (by positivity) (IsProbabilityMeasure.ne_zero μ),
      measure_univ, ENNReal.one_rpow, mul_one, enorm_one,
      ENNReal.ofReal_add zero_le_one hδ, ENNReal.ofReal_one]
    exact add_le_add_right hG _
  exact (eLpNorm_mono_ae hm.aestronglyMeasurable hdom).trans (scaled_moment ht0.le hm1)

/-- The conditional sum of child trace ratios, an exterior-dependent function. -/
@[expose] noncomputable def childTraceSum {I : Type} [Fintype I]
    (β h : ℝ) (Q : Finset (Site R R)) (v : ℕ) (c : I → Site R R)
    (η : Config (Site R R) n) : ℝ :=
  ∫ q, ∑ i, traceRatio β h (c i) v (glue Q q η) ∂condLaw β Q η

theorem childTraceSum_bounds (hn : 3 ≤ n) {β h p M : ℝ} (hβ : 0 < β)
    (hh : 0 < h) (hp : 1 ≤ p) (hM : 0 ≤ M)
    (Q : Finset (Site R R)) (v : ℕ) (hv : 0 < v)
    (I : Type) [Fintype I] (c : I → Site R R)
    (hmom : ∀ i, eLpNorm (traceRatio (n := n) β h (c i) v) (ENNReal.ofReal p)
      (torusLaw β R R n) ≤ ENNReal.ofReal M) :
    let F := childTraceSum (n := n) β h Q v c
    Measurable F ∧
      (∀ η η', Set.EqOn η η' (Q : Set (Site R R))ᶜ → F η = F η') ∧
      eLpNorm F (ENNReal.ofReal p) (torusLaw β R R n) ≤
        ENNReal.ofReal ((Fintype.card I : ℝ) * M) ∧ ∀ η, 0 ≤ F η := by
  let f (η : Config (Site R R) n) := ∑ i, traceRatio β h (c i) v η
  have hb (i : I) := (TraceRatioBounds.proof n R R (by omega) β hβ (c i) v hv).1 h hh
  have hf : Measurable f := Finset.measurable_sum _ fun i _ => (hb i).1
  have hf0 (η : Config (Site R R) n) : 0 ≤ f η :=
    Finset.sum_nonneg fun i _ => (hb i).2.1 η |>.1
  have hfB : ∃ C, ∀ η, ‖f η‖ ≤ C := by
    refine ⟨Fintype.card I, fun η => ?_⟩
    rw [Real.norm_of_nonneg (hf0 η)]
    calc
      _ ≤ ∑ _i : I, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hb i).2.1 η |>.2
      _ = _ := by simp
  have hj := conditional_moment (by omega : 0 < n) β Q p hp f hf hfB
  refine ⟨hj.1, ?_, hj.2.trans ?_, fun η => integral_nonneg fun q => hf0 _⟩
  · intro η η' he
    have hg (q : Config Q n) : glue Q q η = glue Q q η' := by
      funext x
      by_cases hx : x ∈ Q
      · simp [glue, hx]
      · simpa [glue, hx] using he (show x ∈ (Q : Set (Site R R))ᶜ from hx)
    simp only [childTraceSum, condLaw, hg]
  · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      finite_moment (ENNReal.one_le_ofReal.mpr hp) Finset.univ
        (fun i => traceRatio β h (c i) v) (fun _ => M) (fun _ _ => hM)
        (fun i _ => hmom i)

private theorem sum_rotation_cost_le (hn : 3 ≤ n)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) (Q : Finset (Site R R))
    (v : ℕ) (hv : 0 < v) (hR : v ≤ R) (I : Type) [Fintype I] (c : I → Site R R)
    (η : Config (Site R R) n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (hN : soNormSq A ≤ 1)
    (hint : ∀ i, Integrable (fun q => rotCost (condLaw β (square (c i) v)
        (glue Q q η)) (β / h ^ 2) A) (condLaw β Q η))
    (z : I → ℂ) (M : ℝ) (_hM : 0 ≤ M) (hz : ∀ i, ‖z i‖ ≤ M) :
    ∑ i, ‖z i‖ ^ 2 * ((square (c i) v).card *
      ∫ q, rotCost (condLaw β (square (c i) v) (glue Q q η))
        (β / h ^ 2) A ∂condLaw β Q η) ≤
    M ^ 2 * (v : ℝ) ^ 2 * ((n : ℝ) - 1) * childTraceSum β h Q v c η := by
  let ν := condLaw β Q η
  let := isProbabilityMeasure_condLaw (by omega : 0 < n) β Q η
  have hn' : 0 ≤ (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let F (i : I) (q : Config Q n) := traceRatio β h (c i) v (glue Q q η)
  have hF (i : I) := (TraceRatioBounds.proof n R R (by omega) β hβ (c i) v hv).1 h hh
  have hi (i : I) : Integrable (F i) ν :=
    Integrable.of_bound ((hF i).1.comp (continuous_glue Q η).measurable).aestronglyMeasurable
      1 (.of_forall fun q => by rw [Real.norm_of_nonneg ((hF i).2.1 _).1]
                                exact (hF i).2.1 _ |>.2)
  have hpoint (i : I) : (∫ q, rotCost (condLaw β (square (c i) v) (glue Q q η))
        (β / h ^ 2) A ∂ν) ≤ ((n : ℝ) - 1) * ∫ q, F i q ∂ν := by
    rw [← integral_const_mul]
    exact integral_mono (hint i) ((hi i).const_mul _) fun q =>
      rotation_cost_le_trace hn hβ hh (c i) v hv hR (glue Q q η) A hA hN
  have hnon (i : I) : 0 ≤ ∫ q, F i q ∂ν := integral_nonneg fun q => (hF i).2.1 _ |>.1
  calc
    _ ≤ ∑ i, ‖z i‖ ^ 2 * ((v : ℝ) ^ 2 * (((n : ℝ) - 1) * ∫ q, F i q ∂ν)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [(SquareGeometry.proof R v (c i) hR).1, Nat.cast_pow]
      gcongr
      exact hpoint i
    _ ≤ ∑ i, M ^ 2 * ((v : ℝ) ^ 2 * (((n : ℝ) - 1) * ∫ q, F i q ∂ν)) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hz i) 2)
        (mul_nonneg (sq_nonneg _) (mul_nonneg hn' (hnon i)))
    _ = _ := by
      unfold childTraceSum
      rw [integral_finsetSum _ (fun i _ => hi i), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- For bounded coefficients on equal-sized cells, the conditional trace gives
an exterior envelope for the scaled gradient projection. -/
theorem step_projection_bound (hComplex : Bg.FormComplexify.Stmt) (hn : 3 ≤ n)
    {β t h : ℝ} (hβ : 0 < β) (ht : 0 < t) (hh : 0 < h)
    (Q : Finset (Site R R)) (v : ℕ) (hv : 0 < v) (hR : v ≤ R)
    (I : Type) [Fintype I] (c : I → Site R R)
    (hdis : ∀ i j, i ≠ j → Disjoint (square (c i) v) (square (c j) v))
    (hsub : ∀ i, square (c i) v ⊆ Q ∧ (square (c i) v).Nonempty)
    (z : I → ℂ) (f : Site R R → ℂ) (hf : ∀ i x, x ∈ square (c i) v → f x = z i)
    (hz : ∀ x, (∀ i, x ∉ square (c i) v) → f x = 0)
    (M s : ℝ) (hM : 0 ≤ M) (hs : 0 < s) (hzm : ∀ i, ‖z i‖ ≤ M)
    (η : Config (Site R R) n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (hN : soNormSq A ≤ 1) :
    ‖mobTrialProjected β t Q η A f‖ ≤
      M * s * (1 + ((v : ℝ) ^ 2 * ((n : ℝ) - 1) / (s ^ 2 * t)) *
        childTraceSum β h Q v c η) := by
  let E (i : I) := square (c i) v
  have hcost := complex_subdivision hComplex (by omega : 0 < n) β h hβ hh Q η I E
    hdis hsub (fun _ => h) (fun _ => ⟨hh, le_rfl⟩) z f hf hz A hA
  have hint := (CostSub.proof n R R (by omega) β h hβ hh Q η I E
    hdis hsub (fun _ => h) (fun _ => 0) (fun _ => ⟨hh, le_rfl⟩)
    (fun _ => 0) (fun _ _ _ => rfl) (fun _ _ => rfl) A hA).1
  have hb := sum_rotation_cost_le hn hβ hh Q v hv hR I c η A hA hN hint z M hM hzm
  have hsq := hcost.trans hb
  let X := ((v : ℝ) ^ 2 * ((n : ℝ) - 1) / (s ^ 2 * t)) *
        childTraceSum (n := n) β h Q v c η
  have hX : 0 ≤ X := by
    have hn' : 0 ≤ (n : ℝ) - 1 := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) hn') (by positivity))
      (integral_nonneg fun q => Finset.sum_nonneg fun i _ =>
        ((TraceRatioBounds.proof n R R (by omega) β hβ (c i) v hv).1 h hh).2.1 _ |>.1)
  have hsq' : ‖mobTrialProjected β t Q η A f‖ ^ 2 ≤ (M * s) ^ 2 * X := by
    unfold mobTrialProjected
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, inv_pow, Real.sq_sqrt ht.le]
    have h := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr ht.le)
    refine h.trans_eq ?_
    dsimp [X]
    field_simp
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ M * s * (1+X))).mp
  refine hsq'.trans ?_
  calc
    _ ≤ (M * s) ^ 2 * (1 + X) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    _ = _ := by ring

/-- The envelope for a level uses the averaged trace, uniformly in every
unit skew rotation, including rotations depending on the exterior. -/
theorem level_envelope (hComplex : Bg.FormComplexify.Stmt) (hn : 3 ≤ n)
    {β t h p T : ℝ} (hβ : 0 < β) (ht : 0 < t) (hh : 0 < h)
    (hp : 1 ≤ p) (hT : 0 ≤ T)
    (Q : Finset (Site R R)) (v : ℕ) (hv : 0 < v) (hR : v ≤ R)
    (I : Type) [Fintype I] (c : I → Site R R)
    (hdis : ∀ i j, i ≠ j → Disjoint (square (c i) v) (square (c j) v))
    (hsub : ∀ i, square (c i) v ⊆ Q ∧ (square (c i) v).Nonempty)
    (z : I → ℂ) (f : Site R R → ℂ) (hf : ∀ i x, x ∈ square (c i) v → f x = z i)
    (hz : ∀ x, (∀ i, x ∉ square (c i) v) → f x = 0)
    (M s : ℝ) (hM : 0 ≤ M) (hs : 0 < s) (hzm : ∀ i, ‖z i‖ ≤ M)
    (hcard : (Fintype.card I : ℝ) * (v : ℝ) ^ 2 = s ^ 2)
    (hmom : ∀ i, eLpNorm (traceRatio (n := n) β h (c i) v) (ENNReal.ofReal p)
      (torusLaw β R R n) ≤ ENNReal.ofReal T) :
    MobExteriorBound (n := n) β Q p (M * s * (1 + ((n : ℝ) - 1) * T / t))
      (fun η E => ∀ A : Matrix (Fin n) (Fin n) ℝ, A.transpose = -A → soNormSq A ≤ 1 →
        ‖mobTrialProjected β t Q η A f‖ ≤ E) := by
  let μ := torusLaw β R R n
  have : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  let F := childTraceSum (n := n) β h Q v c
  let d := (v : ℝ) ^ 2 * ((n : ℝ) - 1) / (s ^ 2 * t)
  have hn' : 0 ≤ (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hd : 0 ≤ d := by dsimp [d]; positivity
  obtain ⟨hFm, hFe, hFn, hF₀⟩ := childTraceSum_bounds hn hβ hh hp hT Q v hv I c hmom
  have heq : d * ((Fintype.card I : ℝ) * T) = ((n : ℝ) - 1) * T / t := by
    dsimp [d]
    field_simp
    calc
      _ = ((n : ℝ) - 1) * T * ((Fintype.card I : ℝ) * (v : ℝ) ^ 2) := by ring
      _ = _ := by rw [hcard]; ring
  have hnorm : eLpNorm (fun η => 1 + d * F η) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (1 + ((n : ℝ) - 1) * T / t) := by
    change eLpNorm ((fun _ => (1 : ℝ)) + (fun η => d * F η)) _ _ ≤ _
    have hfn := scaled_moment hd hFn
    rw [heq] at hfn
    refine (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)).trans ?_
    rw [eLpNorm_const _ (by positivity) (IsProbabilityMeasure.ne_zero μ),
      measure_univ, ENNReal.one_rpow, mul_one, enorm_one,
      ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
    exact add_le_add_right hfn _
  refine ⟨fun η => M * s * (1 + d * F η),
    (hFm.const_mul d |>.const_add 1).const_mul _, ?_,
    scaled_moment (mul_nonneg hM hs.le) hnorm, Filter.Eventually.of_forall fun η => ?_⟩
  · intro η η' he
    dsimp [F]
    rw [hFe η η' he]
  · refine ⟨mul_nonneg (mul_nonneg hM hs.le)
      (add_nonneg zero_le_one (mul_nonneg hd (hF₀ η))), fun A hA hN => ?_⟩
    exact step_projection_bound hComplex hn hβ ht hh Q v hv hR I c hdis hsub z f hf hz
      M s hM hs hzm η A hA hN

end SigmaModel.MobTrialDifference
