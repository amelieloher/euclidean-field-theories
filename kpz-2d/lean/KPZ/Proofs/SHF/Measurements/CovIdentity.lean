module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Covariances read from two conditionally independent futures (Step 2 of Proposition 5.3)

Source: `paper-shf/sections/05-coupling.tex:91` (Step 2 of the proof of Proposition 5.3, `p.meas`):
"given `ν_0` the pairs `(F_T(ν^i_T,0), F_T(ν^i_T,y))`, `i = 1,2`, are independent with the same law,
and they are square integrable. So `½E[U(0)U(y) | ν_0]` is the conditional covariance", and
(e.kappa.k) (`05-coupling.tex:30-43`) for the mollified equation.

* `half_integral_prod_diff_mul`: for `f, g ∈ L²(λ)`, `λ` a probability measure,
  `½ ∫∫ (f b - f c)(g b - g c) λ(db) λ(dc) = ∫ (f - ∫f)(g - ∫g) dλ`.
* `condExp_comp_of_map_eq_prod`: if `(V, W)` has the law `m ⊗ λ`, then
  `E[Φ(V, W) | V] = (∫ Φ(·, b) λ(db))(V)`.
* `twoFutures_cov`: if `(V, W¹, W²)` has the law `m ⊗ λ ⊗ λ` and `X^i = Φ(V, W^i)`,
  `Y^i = Φ'(V, W^i)` with `X¹, Y¹ ∈ L²`, then `X², Y² ∈ L²` and
  `½ E[(X¹ - X²)(Y¹ - Y²)] = E[(X¹ - E[X¹|V])(Y¹ - E[Y¹|V])]`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.SHF.MeasurementsProof

section PerFiber

variable {B : Type*} [MeasurableSpace B] {lam : Measure B} [IsProbabilityMeasure lam]

theorem integral_prod_diff_mul_eq {f g : B → ℝ} (hf : MemLp f 2 lam) (hg : MemLp g 2 lam) :
    ∫ p, (1 / 2 : ℝ) * ((f p.1 - f p.2) * (g p.1 - g p.2)) ∂(lam.prod lam) =
      ∫ b, f b * g b ∂lam - (∫ b, f b ∂lam) * ∫ b, g b ∂lam := by
  have hfg : Integrable (fun b => f b * g b) lam := hf.integrable_mul hg
  have hf1 : Integrable f lam := hf.integrable (by norm_num)
  have hg1 : Integrable g lam := hg.integrable (by norm_num)
  have i1 : Integrable (fun p : B × B => f p.1 * g p.1) (lam.prod lam) := hfg.comp_fst lam
  have i2 : Integrable (fun p : B × B => f p.2 * g p.2) (lam.prod lam) := hfg.comp_snd lam
  have i3 : Integrable (fun p : B × B => f p.1 * g p.2) (lam.prod lam) := hf1.mul_prod hg1
  have i4 : Integrable (fun p : B × B => g p.1 * f p.2) (lam.prod lam) := hg1.mul_prod hf1
  have e : ∀ p : B × B, (1 / 2 : ℝ) * ((f p.1 - f p.2) * (g p.1 - g p.2)) =
      (1 / 2 : ℝ) * ((f p.1 * g p.1 + f p.2 * g p.2) - (f p.1 * g p.2 + g p.1 * f p.2)) :=
    fun p => by ring
  simp_rw [e]
  have i12 : Integrable (fun p : B × B => f p.1 * g p.1 + f p.2 * g p.2) (lam.prod lam) :=
    i1.add i2
  have i34 : Integrable (fun p : B × B => f p.1 * g p.2 + g p.1 * f p.2) (lam.prod lam) :=
    i3.add i4
  rw [integral_const_mul, integral_sub i12 i34, integral_add i1 i2,
    integral_add i3 i4, integral_fun_fst (fun b => f b * g b),
    integral_fun_snd (fun b => f b * g b), integral_prod_mul f g, integral_prod_mul g f]
  simp only [probReal_univ, one_smul]
  ring

theorem integral_centred_mul_eq {f g : B → ℝ} (hf : MemLp f 2 lam) (hg : MemLp g 2 lam) :
    ∫ b, (f b - ∫ c, f c ∂lam) * (g b - ∫ c, g c ∂lam) ∂lam =
      ∫ b, f b * g b ∂lam - (∫ b, f b ∂lam) * ∫ b, g b ∂lam := by
  have hfg : Integrable (fun b => f b * g b) lam := hf.integrable_mul hg
  have hf1 : Integrable f lam := hf.integrable (by norm_num)
  have hg1 : Integrable g lam := hg.integrable (by norm_num)
  set F := ∫ c, f c ∂lam
  set G := ∫ c, g c ∂lam
  have e : ∀ b, (f b - F) * (g b - G) = (f b * g b - (G * f b + F * g b)) + F * G :=
    fun b => by ring
  simp_rw [e]
  have j1 : Integrable (fun b => G * f b + F * g b) lam :=
    (hf1.const_mul G).add (hg1.const_mul F)
  have j2 : Integrable (fun b => f b * g b - (G * f b + F * g b)) lam := hfg.sub j1
  rw [integral_add j2 (integrable_const _), integral_sub hfg j1,
    integral_add (hf1.const_mul G) (hg1.const_mul F), integral_const_mul, integral_const_mul,
    integral_const]
  simp only [probReal_univ, one_smul]
  ring

/-- **Per fibre**: `½ ∫∫ (f b - f c)(g b - g c) = ∫ (f - ∫f)(g - ∫g)` for `f, g ∈ L²(λ)`. -/
theorem half_integral_prod_diff_mul {f g : B → ℝ} (hf : MemLp f 2 lam) (hg : MemLp g 2 lam) :
    ∫ p, (1 / 2 : ℝ) * ((f p.1 - f p.2) * (g p.1 - g p.2)) ∂(lam.prod lam) =
      ∫ b, (f b - ∫ c, f c ∂lam) * (g b - ∫ c, g c ∂lam) ∂lam := by
  rw [integral_prod_diff_mul_eq hf hg, integral_centred_mul_eq hf hg]

end PerFiber

section Futures

variable {Ω A B : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- The sections of an `L²` function on a product of probability measures are `L²` for almost
every first coordinate. -/
theorem ae_memLp_section {m : Measure A} {lam : Measure B} [IsProbabilityMeasure m]
    [IsProbabilityMeasure lam] {Φ : A × B → ℝ} (hΦ : Measurable Φ) (h : MemLp Φ 2 (m.prod lam)) :
    ∀ᵐ a ∂m, MemLp (fun b => Φ (a, b)) 2 lam := by
  rw [memLp_two_iff_integrable_sq hΦ.aestronglyMeasurable] at h
  filter_upwards [h.prod_right_ae] with a ha
  exact (memLp_two_iff_integrable_sq
    (hΦ.comp (measurable_prodMk_left (β := B) (x := a))).aestronglyMeasurable).2 ha

/-- **Conditioning on an independent coordinate.** If `(V, W)` has the law `m ⊗ λ` and
`Φ(V, W)` is integrable, then `E[Φ(V, W) | V] = (∫ Φ(·, b) λ(db))(V)` almost surely. -/
theorem condExp_comp_of_map_eq_prod {V : Ω → A} {W : Ω → B} (hV : Measurable V)
    (hW : Measurable W)
    (hlaw : P.map (fun ω => (V ω, W ω)) = (P.map V).prod (P.map W))
    {Φ : A × B → ℝ} (hΦ : Measurable Φ) (hX : Integrable (fun ω => Φ (V ω, W ω)) P) :
    (fun ω => ∫ b, Φ (V ω, b) ∂(P.map W)) =ᵐ[P]
      P[fun ω => Φ (V ω, W ω) | MeasurableSpace.comap V inferInstance] := by
  set m := P.map V
  set lam := P.map W
  have hVW : Measurable fun ω => (V ω, W ω) := hV.prodMk hW
  have hΦi : Integrable Φ (m.prod lam) := by
    rw [← hlaw]; exact (integrable_map_measure hΦ.aestronglyMeasurable hVW.aemeasurable).2 hX
  have hφsm : StronglyMeasurable fun a => ∫ b, Φ (a, b) ∂lam :=
    hΦ.stronglyMeasurable.integral_prod_right'
  have hφi : Integrable (fun a => ∫ b, Φ (a, b) ∂lam) m := hΦi.integral_prod_left
  have hφVi : Integrable (fun ω => ∫ b, Φ (V ω, b) ∂lam) P :=
    (integrable_map_measure hφsm.aestronglyMeasurable hV.aemeasurable).1 hφi
  refine ae_eq_condExp_of_forall_setIntegral_eq hV.comap_le hX
    (fun s _ _ => hφVi.integrableOn) ?_
    (hφsm.comp_measurable (comap_measurable V)).aestronglyMeasurable
  rintro _ ⟨t, ht, rfl⟩ _
  have h1 : ∫ x in V ⁻¹' t, ∫ b, Φ (V x, b) ∂lam ∂P = ∫ a in t, ∫ b, Φ (a, b) ∂lam ∂m :=
    (setIntegral_map ht hφsm.aestronglyMeasurable hV.aemeasurable).symm
  have h2 : ∫ x in V ⁻¹' t, Φ (V x, W x) ∂P = ∫ z in t ×ˢ Set.univ, Φ z ∂(m.prod lam) := by
    rw [← hlaw, setIntegral_map (ht.prod MeasurableSet.univ) (hlaw ▸ hΦ.aestronglyMeasurable)
      hVW.aemeasurable]
    congr 2
    ext x; simp
  rw [h1, h2, setIntegral_prod _ hΦi.integrableOn]
  simp only [Measure.restrict_univ]

/-- **Two conditionally independent futures.** If `(V, W¹, W²)` has the law `m ⊗ λ ⊗ λ`
(`λ` the law of `W¹`), `X^i = Φ(V, W^i)`, `Y^i = Φ'(V, W^i)` with `X¹, Y¹ ∈ L²`, then
`X², Y² ∈ L²` and `½ E[(X¹ - X²)(Y¹ - Y²)] = E[(X¹ - E[X¹|V])(Y¹ - E[Y¹|V])]`. -/
theorem twoFutures_cov {V : Ω → A} {W₁ W₂ : Ω → B} (hV : Measurable V) (hW₁ : Measurable W₁)
    (hW₂ : Measurable W₂)
    (hlaw : P.map (fun ω => (V ω, (W₁ ω, W₂ ω))) =
      (P.map V).prod ((P.map W₁).prod (P.map W₁)))
    {Φ Φ' : A × B → ℝ} (hΦ : Measurable Φ) (hΦ' : Measurable Φ')
    (hX : MemLp (fun ω => Φ (V ω, W₁ ω)) 2 P) (hY : MemLp (fun ω => Φ' (V ω, W₁ ω)) 2 P) :
    MemLp (fun ω => Φ (V ω, W₂ ω)) 2 P ∧ MemLp (fun ω => Φ' (V ω, W₂ ω)) 2 P ∧
    (1 / 2 : ℝ) * ∫ ω, (Φ (V ω, W₁ ω) - Φ (V ω, W₂ ω)) * (Φ' (V ω, W₁ ω) - Φ' (V ω, W₂ ω)) ∂P =
      ∫ ω, (Φ (V ω, W₁ ω) -
          P[fun ω => Φ (V ω, W₁ ω) | MeasurableSpace.comap V inferInstance] ω) *
        (Φ' (V ω, W₁ ω) -
          P[fun ω => Φ' (V ω, W₁ ω) | MeasurableSpace.comap V inferInstance] ω) ∂P := by
  set m := P.map V
  set lam := P.map W₁
  have : IsProbabilityMeasure m := (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure lam :=
    (Measure.isProbabilityMeasure_map_iff hW₁.aemeasurable).2 inferInstance
  have hVWW : Measurable fun ω => (V ω, (W₁ ω, W₂ ω)) := hV.prodMk (hW₁.prodMk hW₂)
  -- the laws of `(V, W¹)` and `(V, W²)`
  have hfst : (lam.prod lam).map Prod.fst = lam := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : (lam.prod lam).map Prod.snd = lam := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hlaw₁ : P.map (fun ω => (V ω, W₁ ω)) = m.prod lam := by
    have h := congrArg (Measure.map (Prod.map id Prod.fst)) hlaw
    rw [Measure.map_map (measurable_id.prodMap measurable_fst) hVWW,
      ← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id, hfst] at h
    exact h
  have hlaw₂ : P.map (fun ω => (V ω, W₂ ω)) = m.prod lam := by
    have h := congrArg (Measure.map (Prod.map id Prod.snd)) hlaw
    rw [Measure.map_map (measurable_id.prodMap measurable_snd) hVWW,
      ← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id, hsnd] at h
    exact h
  have hVW₁ : Measurable fun ω => (V ω, W₁ ω) := hV.prodMk hW₁
  have hVW₂ : Measurable fun ω => (V ω, W₂ ω) := hV.prodMk hW₂
  have hΦL : MemLp Φ 2 (m.prod lam) := by
    rw [← hlaw₁]; exact (memLp_map_measure_iff hΦ.aestronglyMeasurable hVW₁.aemeasurable).2 hX
  have hΦL' : MemLp Φ' 2 (m.prod lam) := by
    rw [← hlaw₁]; exact (memLp_map_measure_iff hΦ'.aestronglyMeasurable hVW₁.aemeasurable).2 hY
  have hX₂ : MemLp (fun ω => Φ (V ω, W₂ ω)) 2 P := by
    rw [← hlaw₂] at hΦL
    exact (memLp_map_measure_iff hΦ.aestronglyMeasurable hVW₂.aemeasurable).1 hΦL
  have hY₂ : MemLp (fun ω => Φ' (V ω, W₂ ω)) 2 P := by
    rw [← hlaw₂] at hΦL'
    exact (memLp_map_measure_iff hΦ'.aestronglyMeasurable hVW₂.aemeasurable).1 hΦL'
  refine ⟨hX₂, hY₂, ?_⟩
  -- the fibre means
  set φ : A → ℝ := fun a => ∫ b, Φ (a, b) ∂lam with hφ
  set φ' : A → ℝ := fun a => ∫ b, Φ' (a, b) ∂lam with hφ'
  have hφm : Measurable φ := hΦ.stronglyMeasurable.integral_prod_right'.measurable
  have hφm' : Measurable φ' := hΦ'.stronglyMeasurable.integral_prod_right'.measurable
  have hcX := condExp_comp_of_map_eq_prod hV hW₁ (hlaw₁.trans rfl) hΦ
    (hX.integrable (by norm_num))
  have hcY := condExp_comp_of_map_eq_prod hV hW₁ (hlaw₁.trans rfl) hΦ'
    (hY.integrable (by norm_num))
  -- the right side as an integral against `m ⊗ λ`
  set K : A × B → ℝ := fun p => (Φ p - φ p.1) * (Φ' p - φ' p.1) with hK
  have hKm : Measurable K :=
    (hΦ.sub (hφm.comp measurable_fst)).mul (hΦ'.sub (hφm'.comp measurable_fst))
  have hφVL : MemLp (fun ω => φ (V ω)) 2 P :=
    (hX.condExp (m := MeasurableSpace.comap V inferInstance) (by norm_num)).ae_eq hcX.symm
  have hφVL' : MemLp (fun ω => φ' (V ω)) 2 P :=
    (hY.condExp (m := MeasurableSpace.comap V inferInstance) (by norm_num)).ae_eq hcY.symm
  have hKi : Integrable (fun ω => K (V ω, W₁ ω)) P :=
    (hX.sub hφVL).integrable_mul (hY.sub hφVL')
  have hRHS : ∫ ω, (Φ (V ω, W₁ ω) -
          P[fun ω => Φ (V ω, W₁ ω) | MeasurableSpace.comap V inferInstance] ω) *
        (Φ' (V ω, W₁ ω) -
          P[fun ω => Φ' (V ω, W₁ ω) | MeasurableSpace.comap V inferInstance] ω) ∂P =
      ∫ a, ∫ b, (Φ (a, b) - φ a) * (Φ' (a, b) - φ' a) ∂lam ∂m := by
    rw [integral_congr_ae (g := fun ω => K (V ω, W₁ ω)) (by
      filter_upwards [hcX, hcY] with ω h1 h2
      simp only [hK, hφ, hφ', ← h1, ← h2, lam])]
    have hKl : Integrable K (m.prod lam) := by
      rw [← hlaw₁]; exact (integrable_map_measure hKm.aestronglyMeasurable hVW₁.aemeasurable).2 hKi
    rw [← integral_map hVW₁.aemeasurable hKm.aestronglyMeasurable, hlaw₁, integral_prod _ hKl]
  -- the left side as an integral against `m ⊗ λ ⊗ λ`
  set H : A × (B × B) → ℝ := fun p =>
    (1 / 2 : ℝ) * ((Φ (p.1, p.2.1) - Φ (p.1, p.2.2)) * (Φ' (p.1, p.2.1) - Φ' (p.1, p.2.2)))
    with hH
  have hHm : Measurable H := by
    refine measurable_const.mul ((?_ : Measurable _).mul (?_ : Measurable _))
    · exact (hΦ.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
        (hΦ.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
    · exact (hΦ'.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
        (hΦ'.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hHi : Integrable (fun ω => H (V ω, (W₁ ω, W₂ ω))) P :=
    ((hX.sub hX₂).integrable_mul (hY.sub hY₂)).const_mul _
  have hHl : Integrable H (m.prod (lam.prod lam)) := by
    rw [← hlaw]; exact (integrable_map_measure hHm.aestronglyMeasurable hVWW.aemeasurable).2 hHi
  have hLHS : (1 / 2 : ℝ) * ∫ ω, (Φ (V ω, W₁ ω) - Φ (V ω, W₂ ω)) *
      (Φ' (V ω, W₁ ω) - Φ' (V ω, W₂ ω)) ∂P =
      ∫ a, ∫ bc, (1 / 2 : ℝ) * ((Φ (a, bc.1) - Φ (a, bc.2)) * (Φ' (a, bc.1) - Φ' (a, bc.2)))
        ∂(lam.prod lam) ∂m := by
    rw [← integral_const_mul]
    change ∫ ω, H (V ω, (W₁ ω, W₂ ω)) ∂P = _
    rw [← integral_map hVWW.aemeasurable hHm.aestronglyMeasurable, hlaw, integral_prod _ hHl]
  rw [hLHS, hRHS]
  refine integral_congr_ae ?_
  filter_upwards [ae_memLp_section hΦ hΦL, ae_memLp_section hΦ' hΦL'] with a ha ha'
  exact half_integral_prod_diff_mul ha ha'

end Futures

end KPZ.SHF.MeasurementsProof
