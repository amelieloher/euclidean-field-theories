module

public import SigmaModel.Proofs.Cal.Trace.Starts
public import SigmaModel.Proofs.Cal.Trace.Tests
public import SigmaModel.Proofs.Cal.Trace.Controlled

/-!
# The final conditional product estimate in CalTrace, P2:L5156–5157
-/

public section

namespace SigmaModel.CalTrace

open MeasureTheory ProbabilityTheory Compact Stiff Cal
open scoped NNReal ENNReal

noncomputable section

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Rules} {E : Reference D true}
  {i w : Fin (s.J+1)}

/-- Products of monomials at the other sites depend only on their descendants. -/
@[expose] def otherMonomials {t : ℕ} (D : Chain s hs) (i : Fin (s.J+1))
    (xs : Fin (t+1) → s.LevelSite true i) (a : Fin (t+1) → Fin s.n →₀ ℕ) (q : Level s true 0) :
    ℝ := ∏ j ∈ Finset.univ.erase (0 : Fin (t+1)), monomialValue (a j) (readout D i (xs j) q)

theorem continuous_monomialValue {n : ℕ} (a : Fin n →₀ ℕ) : Continuous (monomialValue a) := by
  unfold monomialValue
  exact continuous_finsetProd _ fun j _ => (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.pow _

theorem continuous_otherMonomials {t : ℕ} (xs : Fin (t+1) → s.LevelSite true i)
    (a : Fin (t+1) → Fin s.n →₀ ℕ) : Continuous (otherMonomials D i xs a) :=
  continuous_finsetProd _ fun j _ =>
    (continuous_monomialValue (a j)).comp (continuous_readout i (xs j))

theorem localTest_otherMonomials {t : ℕ} (xs : Fin (t+1) → s.LevelSite true i)
    (a : Fin (t+1) → Fin s.n →₀ ℕ) (hiw : i ≤ w)
    (B : Finset (s.LevelSite true w))
    (hB : ∀ j ≠ 0, Cal.ancestor s true i w (xs j) ∈ B) :
    LocalTest hs true w B none (otherMonomials D i xs a) := by
  refine ⟨(continuous_otherMonomials xs a).measurable, fun q q' he => ?_⟩
  unfold otherMonomials
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [readout_agree hiw (hB j (Finset.ne_of_mem_erase hj)) he]

theorem otherMonomials_moment {t d : ℕ} (hd : 0 < d) (hE : E.Valid r)
    (xs : Fin (t+1) → s.LevelSite true i) (a : Fin (t+1) → Fin s.n →₀ ℕ)
    (ha : (∑ j, monomialDegree (a j)) ≤ d) {V : Level s true w}
    (p : ℝ≥0) (hp : 1 ≤ p) {K : ℝ}
    (hmom : ∀ j, MemLp (fun z => readout D i (xs j) z.q) (↑(p*d) : ℝ≥0∞) (E.givenV w V) ∧
      euclidLp (E.givenV w V) (p*d) (fun z => readout D i (xs j) z.q) ≤ K) :
    MemLp (fun z => otherMonomials D i xs a z.q) (p : ℝ≥0∞) (E.givenV w V) ∧
      euclidLp (E.givenV w V) p (fun z => otherMonomials D i xs a z.q) ≤ (t+1)*(1+K)^d := by
  obtain ⟨hm, hb⟩ := readout_envelope_sum Finset.univ xs hE hp hd (fun j _ => hmom j)
  have hbound (z : Run s true) : |otherMonomials D i xs a z.q| ≤
      ∑ j, (1+‖readout D i (xs j) z.q‖)^d := by
    let v j := 1+‖readout D i (xs j) z.q‖
    let S := Finset.univ.erase (0 : Fin (t+1))
    unfold otherMonomials
    rw [Finset.abs_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ =>
      abs_monomial_le (a j) _).trans ?_
    have hf : ∀ j : Fin (t+1), 1 ≤ v j := fun j => le_add_of_nonneg_right (norm_nonneg _)
    refine (Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ S)
      (fun j _ => pow_nonneg (zero_le_one.trans (hf j)) _)
      (fun j _ _ => one_le_pow₀ (hf j))).trans ?_
    exact prod_le_sum_pow Finset.univ Finset.univ_nonempty v
      (fun j _ => hf j) (fun j => monomialDegree (a j)) ha
  have hm' := moment_of_majorant
    ((continuous_otherMonomials xs a).measurable.comp measurable_fst.fst).aestronglyMeasurable
    hm (fun z => by rw [Real.norm_eq_abs]; exact hbound z)
  exact ⟨hm'.1, hm'.2.trans (by simpa using hb)⟩

/-- A continuous microscopic test has a bounded conditional mean at all starts. -/
theorem conditional_bounded {f : Level s true 0 → ℝ} (hf : Continuous f)
    (hE : E.Valid r) (w : Fin (s.J+1)) :
    ∃ B : ℝ, ∀ V, ‖∫ z : Run s true, f z.q ∂E.givenV w V‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_univ.image hf.norm).bddAbove
  refine ⟨B, fun V => ?_⟩
  have := CalScalarBump.givenV_prob hE w V
  simpa [Measure.real] using norm_integral_le_of_norm_le_const (μ := E.givenV w V)
    (ae_of_all _ fun z : Run s true => hB ⟨z.q, Set.mem_univ _, rfl⟩)

theorem conditional_mean_measurable {f : Level s true 0 → ℝ} (hf : Continuous f)
    (w : Fin (s.J+1)) : Measurable (fun V => ∫ z, f z.q ∂E.givenV w V) :=
  (StronglyMeasurable.integral_kernel
    (hf.stronglyMeasurable.comp_measurable measurable_fst.fst)).measurable

theorem integrate_conditional_product (hE : E.Valid r) (hsupp : CalScalarBump.StepSupport E r)
    {ν : Measure (Level s true (Fin.last s.J))}
    (hν : Supported ν (levelSupport D r.t true (Fin.last s.J)))
    {f g : Level s true 0 → ℝ} (hf : Continuous f) (hg : Continuous g)
    {B δ ε : ℝ} (hB : 0 ≤ B)
    (hG : ∀ V ∈ levelSupport D r.t true w, |∫ z, g z.q ∂E.givenV w V| ≤ B)
    (hF : (∫ V, |∫ z, f z.q ∂E.givenV w V| ∂(E.fromEnd ν).map (Run.v w)) ≤ δ)
    (hcov : ∀ V ∈ levelSupport D r.t true w,
      |(∫ z, f z.q * g z.q ∂E.givenV w V) -
        (∫ z, f z.q ∂E.givenV w V)*(∫ z, g z.q ∂E.givenV w V)| ≤ ε) :
    |∫ z, f z.q * g z.q ∂E.fromEnd ν| ≤ B*δ + ε := by
  let μ := (E.fromEnd ν).map (Run.v w)
  have hμ := CalScalarBump.end_supported hE ν hν w
  have := hμ.1
  have hae : ∀ᵐ V ∂μ, V ∈ levelSupport D r.t true w := hμ.2
  let F (V : Level s true w) := ∫ z, f z.q ∂E.givenV w V
  let G (V : Level s true w) := ∫ z, g z.q ∂E.givenV w V
  let J (V : Level s true w) := ∫ z, f z.q * g z.q ∂E.givenV w V
  obtain ⟨BF, hBF⟩ := conditional_bounded hf hE w
  obtain ⟨BJ, hBJ⟩ := conditional_bounded (hf.mul hg) hE w
  have hFi : Integrable F μ :=
    Integrable.of_bound (conditional_mean_measurable hf w).aestronglyMeasurable BF
      (ae_of_all _ hBF)
  have hJi : Integrable J μ :=
    Integrable.of_bound (conditional_mean_measurable (hf.mul hg) w).aestronglyMeasurable BJ
      (ae_of_all _ hBJ)
  have hpoint : ∀ᵐ V ∂μ, |J V| ≤ B*|F V| + ε := hae.mono fun V hV => by
    calc
      |J V| = |F V*G V + (J V-F V*G V)| := by ring_nf
      _ ≤ |F V*G V| + |J V-F V*G V| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, mul_comm B]
        exact add_le_add (mul_le_mul_of_nonneg_left (hG V hV) (abs_nonneg _)) (hcov V hV)
  have hcond := integral_fromEnd_condition hE hsupp hν w (hf.mul hg)
  change (∫ z, f z.q*g z.q ∂E.fromEnd ν) = ∫ V, J V ∂μ at hcond
  rw [hcond, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm J).trans ?_
  have hint : Integrable (fun V => B * |F V| + ε) μ :=
    (hFi.abs.const_mul B).add (integrable_const _)
  refine (integral_mono_ae hJi.norm hint (hpoint.mono fun V hv => by simpa using hv)).trans ?_
  rw [integral_add (hFi.abs.const_mul B) (integrable_const _), integral_const_mul]
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hF hB) _

end
end SigmaModel.CalTrace
