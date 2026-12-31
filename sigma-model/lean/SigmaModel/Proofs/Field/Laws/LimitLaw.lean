module

public import SigmaModel.Statements.Field.LimitLaws
public import SigmaModel.Proofs.Bg.Paths.Noise.NoiseOfCharFun

/-!
# `FieldLimitLaw` (L496–L504, L8208, L8236)



-/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace SigmaModel

private theorem norm_dir {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Ω → Amb n} {W : (ℝ × E2 → ℝ) → Ω → Amb n} (hd : IsLimitData P E W) :
    ∀ᵐ o ∂P, ‖E o‖ = 1 := by
  have hs : MeasurableSet {z : Amb n | ‖z‖ = 1} :=
    measurableSet_eq_fun measurable_norm measurable_const
  have h : ∀ᵐ z ∂(P.map E), ‖z‖ = 1 := by
    rw [hd.uniform, ae_map_iff measurable_subtype_coe.aemeasurable hs]
    exact ae_of_all _ fun x => by simp
  exact (ae_map_iff hd.measurable_dir.aemeasurable hs).mp h

theorem FieldLimitLaw.proof : FieldLimitLaw.Stmt := by
  intro n Ω _ P _ E W hd m a ξ φ ha hφ hb
  obtain ⟨C, hC⟩ := hb
  obtain ⟨-, hind, -⟩ :=
    Bg.NoiseOfCharFun.proof P n E W hd.measurable_dir hd.measurable_noise hd.charFun
  let V : Ω → Fin m → Amb n := fun o j => W (a j) o
  have hV : Measurable V := measurable_pi_iff.mpr fun j => hd.measurable_noise _ (ha j)
  have hEV : IndepFun E V P := by
    have := hind.comp measurable_id
      (show Measurable (fun (w : {a : ℝ × Amb 2 → ℝ // MemLp a 2 (volume : Measure (ℝ × Amb 2))} →
        Amb n) (j : Fin m) => w ⟨a j, ha j⟩) from
        measurable_pi_iff.mpr fun j => measurable_pi_apply _)
    exact this
  let H : Amb n × (Fin m → Amb n) → ℂ := fun z =>
    φ z.1 * Complex.exp (Complex.I * ((∑ j, inner ℝ (ξ j)
      (√2 • (z.2 j - inner ℝ z.1 (z.2 j) • z.1)) : ℝ) : ℂ))
  have hHm : Measurable H := by
    refine (hφ.comp measurable_fst).mul (Complex.measurable_exp.comp ?_)
    refine measurable_const.mul (Complex.measurable_ofReal.comp ?_)
    refine Continuous.measurable ?_
    fun_prop
  have hHb : ∀ z, ‖H z‖ ≤ C := by
    intro z
    have : ‖Complex.exp (Complex.I * ((∑ j, inner ℝ (ξ j)
      (√2 • (z.2 j - inner ℝ z.1 (z.2 j) • z.1)) : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
    simp only [H, norm_mul, this, mul_one]
    exact hC _
  have hmap : P.map (fun o => (E o, V o)) = (P.map E).prod (P.map V) :=
    (indepFun_iff_map_prod_eq_prod_map_map hd.measurable_dir.aemeasurable hV.aemeasurable).mp hEV
  have : IsProbabilityMeasure (P.map E) := inferInstance
  have : IsProbabilityMeasure (P.map V) := inferInstance
  have hint : Integrable H ((P.map E).prod (P.map V)) :=
    Integrable.of_bound hHm.aestronglyMeasurable C (ae_of_all _ hHb)
  have hadj : ∀ (e : Amb n) (o : Ω), (∑ j, inner ℝ (ξ j)
      (√2 • (V o j - inner ℝ e (V o j) • e))) =
      ∑ j, inner ℝ (√2 • (ξ j - inner ℝ e (ξ j) • e)) (W (a j) o) := by
    intro e o
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [V, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right]
    simp only [conj_trivial, real_inner_comm e (ξ j)]
    ring
  calc ∫ o, φ (E o) * Complex.exp (Complex.I * ((∑ j, inner ℝ (ξ j)
          (√2 • (W (a j) o - inner ℝ (E o) (W (a j) o) • E o)) : ℝ) : ℂ)) ∂P
      = ∫ z, H z ∂P.map (fun o => (E o, V o)) := by
        rw [integral_map (hd.measurable_dir.prodMk hV).aemeasurable hHm.aestronglyMeasurable]
    _ = ∫ e, ∫ v, H (e, v) ∂P.map V ∂P.map E := by rw [hmap, integral_prod _ hint]
    _ = ∫ e, φ e * Complex.exp ((-(1 / 2) * ∑ j, ∑ k,
          inner ℝ (√2 • (ξ j - inner ℝ e (ξ j) • e)) (√2 • (ξ k - inner ℝ e (ξ k) • e)) *
            ∫ z, a j z * a k z : ℝ) : ℂ) ∂P.map E := by
        refine integral_congr_ae (ae_of_all _ fun e => ?_)
        change ∫ v, H (e, v) ∂P.map V = _
        rw [integral_map (f := fun v => H (e, v)) hV.aemeasurable
          (hHm.comp measurable_prodMk_left).aestronglyMeasurable]
        simp only [H, hadj]
        rw [integral_const_mul]
        congr 1
        have := hd.charFun m a (fun j => √2 • (ξ j - inner ℝ e (ξ j) • e)) (fun _ => 1) ha
          measurable_const ⟨1, fun _ => by simp⟩
        simpa using this
    _ = ∫ o, φ (E o) * Complex.exp ((-(1 / 2) * ∑ j, ∑ k,
          inner ℝ (√2 • (ξ j - inner ℝ (E o) (ξ j) • E o))
            (√2 • (ξ k - inner ℝ (E o) (ξ k) • E o)) * ∫ z, a j z * a k z : ℝ) : ℂ) ∂P := by
        refine integral_map hd.measurable_dir.aemeasurable (Measurable.aestronglyMeasurable ?_)
        refine hφ.mul (Complex.measurable_exp.comp (Complex.measurable_ofReal.comp ?_))
        refine Continuous.measurable ?_
        fun_prop
    _ = _ := by
        refine integral_congr_ae ?_
        filter_upwards [norm_dir hd] with o ho
        congr 4
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
        have h1 : inner ℝ (E o) (E o) = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, ho]; norm_num
        simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
          conj_trivial, h1, real_inner_comm (E o) (ξ j)]
        linear_combination (-(1 / 2) *
          (inner ℝ (ξ j) (ξ k) - inner ℝ (E o) (ξ j) * inner ℝ (E o) (ξ k)) *
          ∫ z, a j z * a k z) * h2

end SigmaModel
