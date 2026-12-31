module

public import SigmaModel.Defs.Euclid.Basic
public import SigmaModel.Proofs.Bg.Lp.Tools.LpTools

/-!
# Finite Hölder and sum estimates for response moments
P2:L2627–2641. The positive integer budgets add at each vertex.
-/

public section

open MeasureTheory Finset
open scoped NNReal ENNReal

namespace SigmaModel.EuclidRecursion

noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Hölder with positive budgets relative to a common moment. -/
theorem budget_product [IsProbabilityMeasure μ] {I : Type} [Fintype I]
    (q p : ℝ≥0) (w : I → ℝ≥0) (f : I → Ω → ℝ) (A : I → ℝ)
    (hq : 0 < q) (hp : 0 < p) (hw : ∀ i, 0 < w i)
    (hs : ∑ i, w i ≤ q / p)
    (hf : ∀ i, MemLp (f i) ((q / w i : ℝ≥0) : ℝ≥0∞) μ)
    (hA : ∀ i, euclidLp μ (q / w i) (f i) ≤ A i) :
    MemLp (fun z => ∏ i, f i z) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => ∏ i, f i z) ≤ ∏ i, A i := by
  classical
  by_cases hI : IsEmpty I
  · let := hI
    simp only [Fintype.prod_empty]
    refine ⟨memLp_const 1, ?_⟩
    change (eLpNorm (fun _ : Ω => (1 : ℝ)) (p : ℝ≥0∞) μ).toReal ≤ 1
    rw [eLpNorm_const (1 : ℝ) (by exact_mod_cast hp.ne') (NeZero.ne μ)]
    simp
  let : Nonempty I := not_isEmpty_iff.mp hI
  let S := ∑ i, w i
  have hS : 0 < S := sum_pos (fun i _ => hw i) univ_nonempty
  have hr : 0 < q / S := div_pos hq hS
  have hpr : p ≤ q / S := by
    rw [le_div_iff₀ hS]
    have := (le_div_iff₀ hp).mp hs
    simpa [mul_comm] using this
  have hrec : ∑ i : I, ((q / w i : ℝ≥0) : ℝ)⁻¹ = ((q / S : ℝ≥0) : ℝ)⁻¹ := by
    simp_rw [NNReal.coe_div, inv_div]
    simp [S, div_eq_mul_inv, sum_mul]
  have hcoe (x : ℝ≥0) : ENNReal.ofReal (x : ℝ) = (x : ℝ≥0∞) := by simp
  have h := Bg.LpTools.proof.2.2.2.2.2 Ω I μ univ
    (fun i => ((q / w i : ℝ≥0) : ℝ)) ((q / S : ℝ≥0) : ℝ) f
    (by exact_mod_cast hr) (fun i _ => by exact_mod_cast div_pos hq (hw i))
    hrec (fun i _ => by simpa only [hcoe] using hf i)
  simp only [hcoe, ← toReal_eLpNorm] at h
  have hle : (p : ℝ≥0∞) ≤ (↑(q / S) : ℝ≥0∞) := by exact_mod_cast hpr
  refine ⟨h.1.mono_exponent hle, ?_⟩
  unfold euclidLp
  refine (ENNReal.toReal_mono h.1.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le hle)).trans (h.2.trans ?_)
  exact Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) fun i _ => hA i

/-- Hölder with a distinguished factor of budget one and a finite family
of further factors. -/
theorem budget_vertex [IsProbabilityMeasure μ] {I : Type} [Fintype I]
    (q p : ℝ≥0) (w : I → ℝ≥0) (f₀ : Ω → ℝ) (f : I → Ω → ℝ)
    (A₀ : ℝ) (A : I → ℝ)
    (hq : 0 < q) (hp : 0 < p) (hw : ∀ i, 0 < w i)
    (hs : 1 + ∑ i, w i ≤ q / p)
    (h₀ : MemLp f₀ (q : ℝ≥0∞) μ ∧ euclidLp μ q f₀ ≤ A₀)
    (hf : ∀ i, MemLp (f i) ((q / w i : ℝ≥0) : ℝ≥0∞) μ ∧
      euclidLp μ (q / w i) (f i) ≤ A i) :
    MemLp (fun z => f₀ z * ∏ i, f i z) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => f₀ z * ∏ i, f i z) ≤ A₀ * ∏ i, A i := by
  classical
  have h := budget_product (μ := μ) q p (fun i : Option I => i.elim 1 w)
    (fun i => i.elim f₀ f) (fun i => i.elim A₀ A) hq hp
    (fun i => by cases i <;> simp [hw])
    (by simpa [Fintype.sum_option] using hs)
    (fun i => by cases i <;> simp [h₀.1, (hf _).1])
    (fun i => by cases i <;> simp [h₀.2, (hf _).2])
  simpa [Fintype.prod_option] using h

/-- Triangle inequality with prescribed bounds for the summands. -/
theorem moment_sum {I : Type} (s : Finset I) (p : ℝ≥0) (f : I → Ω → ℝ)
    (A : I → ℝ) (hp : 1 ≤ p)
    (h : ∀ i ∈ s, MemLp (f i) (p : ℝ≥0∞) μ ∧ euclidLp μ p (f i) ≤ A i) :
    MemLp (fun z => ∑ i ∈ s, f i z) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => ∑ i ∈ s, f i z) ≤ ∑ i ∈ s, A i := by
  refine ⟨memLp_finsetSum s (fun i hi => (h i hi).1), ?_⟩
  simp only [euclidLp, toReal_eLpNorm]
  have he : (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, f i := by
    funext z
    exact (Finset.sum_apply z s f).symm
  rw [he]
  exact (lpNorm_sum_le (fun i hi => (h i hi).1) (by exact_mod_cast hp)).trans
      (sum_le_sum fun i hi => (h i hi).2)

/-- A pointwise majorant transfers a moment estimate. -/
theorem moment_dominate {p : ℝ≥0} {f g : Ω → ℝ} {C : ℝ}
    (hf : AEStronglyMeasurable f μ)
    (hfg : ∀ᵐ z ∂μ, |f z| ≤ |g z|)
    (hg : MemLp g (p : ℝ≥0∞) μ ∧ euclidLp μ p g ≤ C) :
    MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤ C := by
  have hn : ∀ᵐ z ∂μ, ‖f z‖ ≤ ‖g z‖ := by simpa only [Real.norm_eq_abs] using hfg
  exact ⟨hg.1.of_le hf hn, (ENNReal.toReal_mono hg.1.eLpNorm_ne_top
    (eLpNorm_mono_ae hf hn)).trans hg.2⟩

/-- Integrate section moment bounds against a finite time measure. The target
already has a finite moment, as is the case for a smooth finite-time response. -/
theorem integral_moment_bound {T : Type} [MeasurableSpace T]
    [IsFiniteMeasure μ] {ρ : Measure T} [IsFiniteMeasure ρ]
    (p : ℝ≥0) (hp : 1 < p) (F : Ω → ℝ) (H : T → Ω → ℝ) (C : T → ℝ)
    (hF : Measurable F) (hH : Measurable (Function.uncurry H))
    (hFp : MemLp F (p : ℝ≥0∞) μ) (hC : Integrable C ρ)
    (hsec : ∀ᵐ s ∂ρ, MemLp (H s) (p : ℝ≥0∞) μ ∧ euclidLp μ p (H s) ≤ C s)
    (hdom : ∀ᵐ z ∂μ, |F z| ≤ ∫ s, |H s z| ∂ρ) :
    euclidLp μ p F ≤ ∫ s, C s ∂ρ := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp
  let q : ℝ := (p : ℝ) / ((p : ℝ) - 1)
  have hq : 0 < q := div_pos (by linarith) (by linarith)
  have hrec : q⁻¹ + (p : ℝ)⁻¹ = 1 := by
    dsimp [q]
    rw [inv_div, ← one_div (p : ℝ), ← add_div, sub_add_cancel, div_self (by linarith)]
  have hcast : ENNReal.ofReal (p : ℝ) = (p : ℝ≥0∞) := by simp
  obtain ⟨_, w, hw, hw0, hwLp, hwn, hEq⟩ :=
    Bg.LpTools.proof.2.2.1 Ω μ (p : ℝ) (fun z => |F z|) hp'
      (by simpa only [Real.norm_eq_abs] using hF.norm)
      (Filter.Eventually.of_forall fun _ => abs_nonneg _) (by
        simpa only [hcast, Real.norm_eq_abs] using hFp.norm)
  let g : T × Ω → ℝ := fun z => w z.2 * |H z.1 z.2|
  have hg : Measurable g := (hw.comp measurable_snd).mul
    (by simpa only [Function.uncurry, Real.norm_eq_abs] using hH.norm)
  have hholder : ∀ᵐ s ∂ρ, Integrable (fun z => g (s,z)) μ ∧
      (∫ z, g (s,z) ∂μ) ≤ C s := by
    filter_upwards [hsec] with s hs
    have h := Bg.LpTools.memLp_mul_and_lpNorm_le zero_lt_one hq
      (show 0 < (p : ℝ) by linarith) (by simpa using hrec) hwLp (by
        simpa only [hcast, Real.norm_eq_abs] using hs.1.norm)
    rw [ENNReal.ofReal_one] at h
    have hi := h.1.integrable le_rfl
    have he : lpNorm (fun z => |H s z|) (ENNReal.ofReal (p : ℝ)) μ =
        euclidLp μ p (H s) := by
      rw [hcast]
      simp only [← Real.norm_eq_abs, lpNorm_norm hs.1.aestronglyMeasurable]
      rfl
    refine ⟨hi, ?_⟩
    have hnorm : (fun z => ‖w z * |H s z|‖) = fun z => g (s,z) := by
      funext z
      exact abs_of_nonneg (mul_nonneg (hw0 z) (abs_nonneg _))
    rw [lpNorm_one_eq_integral_norm h.1.aestronglyMeasurable, hnorm, he] at h
    exact h.2.trans ((mul_le_mul_of_nonneg_right hwn ENNReal.toReal_nonneg).trans
      (by rw [one_mul]; exact hs.2))
  have hgn (z : T × Ω) : 0 ≤ g z := mul_nonneg (hw0 _) (abs_nonneg _)
  have hgi : Integrable g (ρ.prod μ) := by
    apply (integrable_prod_iff hg.aestronglyMeasurable).2
    refine ⟨hholder.mono fun s hs => hs.1, hC.mono
      hg.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable ?_⟩
    filter_upwards [hholder] with s hs
    simp only [Real.norm_eq_abs, abs_of_nonneg (hgn _)]
    rw [abs_of_nonneg (integral_nonneg fun z => hgn (s,z))]
    exact hs.2.trans (le_abs_self _)
  have hwi : Integrable (fun z => w z * |F z|) μ := by
    have h := Bg.LpTools.memLp_mul_and_lpNorm_le zero_lt_one hq
      (show 0 < (p : ℝ) by linarith) (by simpa using hrec) hwLp (by
        simpa only [hcast, Real.norm_eq_abs] using hFp.norm)
    exact h.1.integrable (by simp)
  have hbound : (∫ z, w z * |F z| ∂μ) ≤ ∫ z, (∫ s, g (s,z) ∂ρ) ∂μ := by
    apply integral_mono_ae hwi hgi.integral_prod_right
    filter_upwards [hdom] with z hz
    rw [show (fun s => g (s,z)) = fun s => w z * |H s z| by rfl, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hz (hw0 z)
  rw [← integral_prod_symm g hgi, integral_prod g hgi] at hbound
  have he : lpNorm (fun z => |F z|) (ENNReal.ofReal (p : ℝ)) μ = euclidLp μ p F := by
    rw [hcast]
    simp only [← Real.norm_eq_abs, lpNorm_norm hFp.aestronglyMeasurable]
    rfl
  rw [he] at hEq
  rw [← hEq]
  exact hbound.trans (integral_mono_ae hgi.integral_prod_left hC
    (hholder.mono fun _ hs => hs.2))

end

end SigmaModel.EuclidRecursion

