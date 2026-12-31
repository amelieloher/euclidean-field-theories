module

public import KPZ.Statements.Window
public import KPZ.Defs.Sec08
public import KPZ.Proofs.SHF.Junction.MultiBochner
import KPZ.Proofs.SHF.Junction.TorusPairing
import KPZ.Proofs.Sec09a.LocalTest.MixedMoments
import KPZ.Proofs.Sec09a.LocalTest.ReplicaBridges
import KPZ.Proofs.Sec09a.LocalTest.EndpointDensities
import KPZ.Proofs.Sec09a.LocalTest.ThirdMoment
import KPZ.Proofs.Foundations.FeynmanKac.Shift
import KPZ.Proofs.Sec08.MomentKernels.Potential
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Foundations.Measurability.Weight

/-!
# Corollary 3.5 of the SHF paper on a torus: the third moment of the mass

`paper-shf/sections/03-junction.tex:239–243` on a torus `𝕋_l`: for a law of ends
`A(x) p_T(y-x) B(y) dx dy` (`multiEnds`) with `A` vanishing off the cell and `B` periodic (the
unfolded form of the torus law of ends `f(x) p^l_T(y-x) g(y)` on `cell²`) and any active set `I`,
`E[(∬ A(x) B(y) p_T(y-x) E^{x,y}[𝒲_{I∩[s,t]}] dx dy)³] ≤ e^{CT} (‖A‖²_{L²} ‖B‖²_{L²(cell)})^{3/2}`
(`torus_mass_cube`). The proof is that of `multi_mass_cube` (replica formula, comparison with
`I ⊇ [s,t]`, pairing `⟨A^{⊗3}, k_T B^{⊗3}⟩` with the three-particle Feynman–Kac kernel) with the
plane semigroup bound replaced by its torus form `torus_semigroup_pairing`. The private helpers
of `MultiMoment.lean` are copied.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF

private theorem torus_interaction_le (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞} (hd : 0 < d)
    (hv : 0 ≤ v) (hl : 0 < l) (hdl : ENNReal.ofReal d ≤ l) {J : Set ℝ} {s t : ℝ}
    (hst : s ≤ t) (hJs : J ⊆ Icc s t) {n : ℕ} (X : Fin n → Path) :
    (∑ i, ∑ j ∈ Finset.Ioi i, ∫ r in J ∩ J, periodize l (pairPotential η d v) (X i r - X j r)) ≤
      ∫ r in s..t, pairSumPotential η d v l (fun i => X i r) := by
  have hc (i j : Fin n) : Continuous fun r => periodize l (pairPotential η d v) (X i r - X j r) :=
    (moments_continuous_periodized_pairPotential η hd hl).comp
      ((X i).continuous.sub (X j).continuous)
  have hnn (i j : Fin n) (r : ℝ) : 0 ≤ periodize l (pairPotential η d v) (X i r - X j r) :=
    (moments_periodized_pairPotential_bounds η hd hv hl hdl _).1
  have hR : (∫ r in s..t, pairSumPotential η d v l (fun i => X i r)) =
      ∑ i, ∑ j ∈ Finset.Ioi i, ∫ r in Icc s t,
        periodize l (pairPotential η d v) (X i r - X j r) := by
    unfold pairSumPotential
    rw [intervalIntegral.integral_finsetSum (fun i _ =>
      (continuous_finsetSum _ fun j _ => hc i j).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun j _ => (hc i j).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_of_le hst, integral_Icc_eq_integral_Ioc]
  rw [hR]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact setIntegral_mono_set (hc i j).integrableOn_Icc
    (Eventually.of_forall fun r => hnn i j r)
    ((inter_subset_left.trans hJs).eventuallyLE)

private theorem torus_measurable_fk {n : ℕ} {V : (Fin n → Plane) → ℝ} (hV : Measurable V)
    (T : ℝ) :
    Measurable (fun p : (Fin n → Plane) × (Fin n → Plane) =>
      feynmanKacKernel V (0 : Fin n → Plane) T p.1 p.2) := by
  let E := (Fin n → Plane) × (Fin n → Plane)
  let e (p : E) (i : Fin n) := (p.1 i, p.2 i)
  have he : Measurable e := by
    refine Measurable.of_eval fun i => ?_
    exact ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have hheat : Measurable (fun p : E =>
      ∏ i : Fin n, ENNReal.ofReal (heatKernel T (p.2 i - p.1 i - T • (0 : Fin n → Plane) i))) := by
    refine Finset.measurable_prod _ fun i _ => ENNReal.measurable_ofReal.comp ?_
    have hx : Measurable (fun p : E => p.1 i) := (measurable_pi_apply i).comp measurable_fst
    have hy : Measurable (fun p : E => p.2 i) := (measurable_pi_apply i).comp measurable_snd
    exact resolvent_measurable_heatKernel.comp
      (measurable_const.prodMk ((hy.sub hx).sub measurable_const))
  have hexp := (LocalTest.measurable_bridgeExp 0 T hV).comp he
  exact hheat.mul hexp

private theorem torus_lintegral_pair_data {n : ℕ} (f g : (Fin n → Plane) → ℝ≥0∞)
    (K : (Fin n → Plane) → (Fin n → Plane) → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (hK : Measurable (Function.uncurry K)) :
    (∫⁻ z : Fin n → Plane × Plane,
        f (fun i => (z i).1) * (K (fun i => (z i).1) (fun i => (z i).2) * g (fun i => (z i).2))) =
      ∫⁻ a, f a * ∫⁻ b, K a b * g b := by
  let F := fun p : (Fin n → Plane) × (Fin n → Plane) => f p.1 * (K p.1 p.2 * g p.2)
  have he : (∫⁻ z : Fin n → Plane × Plane, F (fun i => (z i).1, fun i => (z i).2)) =
      ∫⁻ p, F p ∂(volume.prod volume) :=
    (volume_measurePreserving_arrowProdEquivProdArrow Plane Plane (Fin n)).lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _) F
  have hKG : Measurable (Function.uncurry (fun a b => K a b * g b)) :=
    hK.mul (hg.comp measurable_snd)
  have hF : Measurable F := (hf.comp measurable_fst).mul hKG
  change (∫⁻ z : Fin n → Plane × Plane, F (fun i => (z i).1, fun i => (z i).2)) = _
  rw [he, lintegral_prod _ hF.aemeasurable]
  refine lintegral_congr fun a => ?_
  have hsection : Measurable (fun b => K a b * g b) := hKG.comp measurable_prodMk_left
  exact lintegral_const_mul (f a) hsection

private theorem torus_lintegral_prod_sq {A : Plane → ℝ≥0∞} (hA : Measurable A) :
    (∫⁻ a : Fin 3 → Plane, (∏ i, A (a i)) ^ 2) = (∫⁻ x, A x ^ 2) ^ 3 := by
  have h := LocalTest.lintegral_fin_prod (fun _ : Fin 3 => (volume : Measure Plane))
    (fun _ => fun x => A x ^ 2) (fun _ => hA.pow_const 2)
  rw [← volume_pi] at h
  simp only [← Finset.prod_pow] at h ⊢
  rw [h, Fin.prod_const]

/-- `∫_{cell³} ∏_i B(b_i)² = (∫_cell B²)³`. -/
private theorem torus_cell_prod_sq {B : Plane → ℝ≥0∞} (hB : Measurable B) (l : ℝ≥0∞) :
    (∫⁻ b in univ.pi (fun _ : Fin 3 => cell l), (∏ i, B (b i)) ^ 2) =
      (∫⁻ y in cell l, B y ^ 2) ^ 3 := by
  have h := LocalTest.lintegral_fin_prod
    (fun _ : Fin 3 => (volume : Measure Plane).restrict (cell l))
    (fun _ => fun x => B x ^ 2) (fun _ => hB.pow_const 2)
  rw [← Measure.restrict_pi_pi] at h
  simp only [← Finset.prod_pow] at h ⊢
  rw [volume_pi, h, Fin.prod_const]

/-- **The third moment of the mass on a torus** for the law of ends `A(x) p_T(y-x) B(y) dx dy`
with `A` vanishing off the cell and `B` periodic (`paper-shf/sections/03-junction.tex:239–243`). -/
public theorem torus_mass_cube (η : Mollifier) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) : ∃ C : ℝ, 0 < C ∧
    ∀ (d v : ℝ), Window C₀ d v → ∀ l : ℝ≥0∞, 8 ≤ l → l < ⊤ → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ (I : Set ℝ), MeasurableSet I → ∀ (s t : ℝ), s < t →
    ∀ (A B : Plane → ℝ≥0∞), Measurable A → Measurable B → (∀ x, x ∉ cell l → A x = 0) →
      (∀ y a, a ∈ lattice l → B (y + a) = B y) → multiEnds A B (t - s) univ ≠ ⊤ →
      ∫⁻ ω, (∫⁻ z, ∫⁻ X, ENNReal.ofReal (weight η d v ξ (I ∩ Icc s t) X ω)
          ∂bridge s t z.1 z.2 ∂multiEnds A B (t - s)) ^ 3 ∂P ≤
        ENNReal.ofReal (Real.exp (C * (t - s))) *
          ((∫⁻ x, A x ^ 2) * ∫⁻ y in cell l, B y ^ 2) ^ (3 / 2 : ℝ) := by
  obtain ⟨C, hC, hsg⟩ := torus_semigroup_pairing η C₀ hC₀
  refine ⟨C, hC, ?_⟩
  intro d v hw l hl8 hlt hdl Ω _ P _ ξ hξ I hI s t hst A B hA hB hA0 hBper hfin
  have hd := hw.d_pos
  have hv := hw.v_pos.le
  have hl : 0 < l := (by norm_num : (0 : ℝ≥0∞) < 8).trans_le hl8
  set T := t - s with hT
  have hT0 : 0 < T := sub_pos.2 hst
  let dens : Plane × Plane → ℝ≥0∞ := fun z =>
    A z.1 * B z.2 * ENNReal.ofReal (heatKernel T (z.2 - z.1))
  have hdens : Measurable dens := by
    refine (hA.comp measurable_fst).mul (hB.comp measurable_snd) |>.mul ?_
    refine ENNReal.measurable_ofReal.comp ?_
    unfold heatKernel
    fun_prop
  set ν := multiEnds A B T with hν
  have : IsFiniteMeasure ν := ⟨hfin.lt_top⟩
  set μ := LocalTest.bridgeMixture s t ν
  set I' := I ∩ Icc s t
  have hI' : MeasurableSet I' := hI.inter measurableSet_Icc
  have hIb : Bornology.IsBounded I' := (Metric.isBounded_Icc s t).subset inter_subset_right
  have hW (ω : Ω) : Measurable fun X => ENNReal.ofReal (weight η d v ξ I' X ω) :=
    ENNReal.measurable_ofReal.comp (Foundations.Measurability.measurable_weight_path η hd hv hl
      hξ.measurable_uncurry hI' hIb ω)
  have h1 : ∀ ω, (∫⁻ z, ∫⁻ X, ENNReal.ofReal (weight η d v ξ I' X ω)
      ∂bridge s t z.1 z.2 ∂ν) ^ 3 =
      ∏ _i : Fin 3, ∫⁻ X, ENNReal.ofReal (weight η d v ξ I' X ω) ∂μ := by
    intro ω
    rw [Fin.prod_const, LocalTest.lintegral_bridgeMixture s t ν (hW ω)]
  rw [lintegral_congr h1, LocalTest.mixed_mass_lintegral hξ η hd hv hdl (fun _ : Fin 3 => I')
    (fun _ => hI') (fun _ => hIb) (fun _ => μ)]
  have hV := (moments_continuous_pairSumPotential η (v := v) hd hl 3).measurable
  -- the pairing with the Feynman–Kac kernel
  let F : (Fin 3 → Plane) → ℝ≥0∞ := fun a => ∏ i, A (a i)
  let G : (Fin 3 → Plane) → ℝ≥0∞ := fun b => ∏ i, B (b i)
  let K := feynmanKacKernel (pairSumPotential η d v l) (0 : Fin 3 → Plane) T
  have hF : Measurable F := Finset.measurable_prod _ fun i _ => hA.comp (measurable_pi_apply i)
  have hG : Measurable G := Finset.measurable_prod _ fun i _ => hB.comp (measurable_pi_apply i)
  have hK : Measurable (Function.uncurry K) := torus_measurable_fk hV T
  have hF0 : ∀ a, a ∉ (univ.pi fun _ : Fin 3 => cell l) → F a = 0 := by
    intro a ha
    simp only [Set.mem_pi, mem_univ, true_implies, not_forall] at ha
    obtain ⟨i, hi⟩ := ha
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hA0 _ hi)
  have hGper : ∀ b β, (∀ i, β i ∈ lattice l) → G (b + β) = G b := by
    intro b β hβ
    exact Finset.prod_congr rfl fun i _ => hBper (b i) (β i) (hβ i)
  have hνd : (volume : Measure (Plane × Plane)).withDensity dens = ν := rfl
  have : IsFiniteMeasure ((volume : Measure (Plane × Plane)).withDensity dens) := hνd ▸ this
  have hpi : Measure.pi (fun _ : Fin 3 => ν) =
      (volume : Measure (Fin 3 → Plane × Plane)).withDensity (fun z => ∏ i, dens (z i)) := by
    rw [hν, volume_pi]
    exact LocalTest.pi_withDensity (fun _ : Fin 3 => (volume : Measure (Plane × Plane)))
      (fun _ => dens) (fun _ => hdens)
  have hE : Measurable fun z : Fin 3 → Plane × Plane => ∫⁻ X : Fin 3 → Path,
      ENNReal.ofReal (Real.exp (∫ r in (0 : ℝ)..T, pairSumPotential η d v l fun i => X i r))
        ∂Measure.pi (fun i => bridge 0 T (z i).1 (z i).2) :=
    LocalTest.measurable_bridgeExp (n := 3) 0 T hV
  have hpair : (∫⁻ z : Fin 3 → Plane × Plane, ∫⁻ X : Fin 3 → Path,
      ENNReal.ofReal (Real.exp (∫ r in (0 : ℝ)..T, pairSumPotential η d v l fun i => X i r))
        ∂Measure.pi (fun i => bridge 0 T (z i).1 (z i).2) ∂Measure.pi (fun _ => ν)) =
      ∫⁻ a, F a * ∫⁻ b, K a b * G b := by
    have hD : Measurable fun z : Fin 3 → Plane × Plane => ∏ i, dens (z i) :=
      Finset.measurable_prod _ fun i _ => (hdens.comp (measurable_pi_apply i) : _)
    rw [hpi, lintegral_withDensity_eq_lintegral_mul _ hD hE]
    rw [← torus_lintegral_pair_data F G K hF hG hK]
    refine lintegral_congr fun z => ?_
    simp only [Pi.mul_apply, F, G, K, dens, feynmanKacKernel, Pi.zero_apply, smul_zero,
      sub_zero, Finset.prod_mul_distrib]
    ring
  calc _ ≤ ∫⁻ X : Fin 3 → Path, ENNReal.ofReal (Real.exp
          (∫ r in s..t, pairSumPotential η d v l fun i => X i r)) ∂Measure.pi (fun _ => μ) := by
        refine lintegral_mono fun X => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        exact torus_interaction_le η hd hv hl hdl hst.le inter_subset_right X
    _ = ∫⁻ z : Fin 3 → Plane × Plane, ∫⁻ X : Fin 3 → Path,
          ENNReal.ofReal (Real.exp (∫ r in (0 : ℝ)..T, pairSumPotential η d v l fun i => X i r))
            ∂Measure.pi (fun i => bridge 0 T (z i).1 (z i).2) ∂Measure.pi (fun _ => ν) := by
        rw [LocalTest.lintegral_pi_bridgeMixture s t (fun _ => ν)
          (Foundations.FeynmanKac.measurable_expIntegral hV s t)]
        refine lintegral_congr fun z => ?_
        exact Foundations.FeynmanKac.lintegral_exp_shift hV s t _ _
    _ = ∫⁻ a, F a * ∫⁻ b, K a b * G b := hpair
    _ ≤ (ENNReal.ofReal (Real.exp (C * T) ^ 2) * (∫⁻ a, F a ^ 2) *
          ∫⁻ b in univ.pi (fun _ : Fin 3 => cell l), G b ^ 2) ^ (1 / 2 : ℝ) := by
        have h := hsg d v hw l hl8 hlt hdl T hT0 F G hF hG hF0 hGper
        calc (∫⁻ a, F a * ∫⁻ b, K a b * G b)
            = ((∫⁻ a, F a * ∫⁻ b, K a b * G b) ^ 2) ^ (1 / 2 : ℝ) := by
              rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
              norm_num
          _ ≤ _ := ENNReal.rpow_le_rpow h (by norm_num)
    _ = _ := by
        rw [torus_lintegral_prod_sq hA, torus_cell_prod_sq hB l,
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 2)]
        have h3 : ∀ x : ℝ≥0∞, (x ^ 3) ^ (1 / 2 : ℝ) = x ^ (3 / 2 : ℝ) := fun x => by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          norm_num
        have he : (ENNReal.ofReal (Real.exp (C * T) ^ 2)) ^ (1 / 2 : ℝ) =
            ENNReal.ofReal (Real.exp (C * T)) := by
          rw [ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.rpow_natCast,
            ← ENNReal.rpow_mul]
          norm_num
        rw [h3, h3, he]
        ring

end KPZ.SHF
