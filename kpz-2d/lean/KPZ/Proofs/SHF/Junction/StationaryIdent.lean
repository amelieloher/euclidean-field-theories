module

public import KPZ.Defs.Products
public import KPZ.Defs.Heights
import KPZ.Proofs.SHF.Junction.MultiActive
import KPZ.Proofs.SHF.Junction.MultiSplit
import KPZ.Proofs.Foundations.Additivity
import KPZ.Proofs.Foundations.Flow.Basic.Versions

/-!
# Corollary 3.3(ii) of the SHF paper: numerator and denominator as integrals of kernels

`paper-shf/sections/03-junction.tex:172–175`, with `u = s - ς/2`, `I = [u, t]`,
`J₀ = [s, s+ς]`, `I' = I ∖ J₀`. At a sample point where the flow representation holds
(`stat_ae_flow_exp`) and Chapman–Kolmogorov holds for almost every pair of ends
(`stat_ae_chapman`):

* the numerator `∫ e^{H_t(y)} g(y) dy` is `∬ e^{H_u(x)} g(y) K^I_{u,t}(x, y) dx dy`
  (`stat_num_eq`);
* the denominator `∫ ∬ e^{H_s(x)} p_ς(x' - x) 𝒵_{s+ς,t}(x', y) dx dx' g(y) dy` is
  `∬ e^{H_u(x)} g(y) K^{I'}_{u,t}(x, y) dx dy` (`stat_den_eq`): the split with no weight on
  `[s, s+ς]` (`multi_kernel_split`), the flow representation of `e^{H_s}`, Tonelli, the traces of
  `I'` on `[u, s]` and `[s, t]` (up to the points `s`, `s+ς`) and Chapman–Kolmogorov at `s`.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {l : ℝ≥0∞}
  {ξ : NoiseSpace l → Ω → ℝ} (η : Mollifier) {d v : ℝ}

/-- **Chapman–Kolmogorov for almost every pair of ends**, almost surely. -/
public theorem stat_ae_chapman [IsProbabilityMeasure P] (hξ : IsWhiteNoise l ξ P) (hd : 0 < d)
    (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) {I : Set ℝ} (hI : MeasurableSet I) {u s t : ℝ}
    (hus : u < s) (hst : s < t) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂(volume : Measure (Plane × Plane)),
      transitionKernel η d v ξ I u t z.1 z.2 ω =
        ∫⁻ x, transitionKernel η d v ξ I u s z.1 x ω * transitionKernel η d v ξ I s t x z.2 ω := by
  have hl : 0 < l := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hm := hξ.measurable_uncurry
  have hK := multi_measurable_transitionKernel η hd hv hl hm hI
  have h1 : Measurable fun q : ((Plane × Plane) × Ω) × Plane =>
      transitionKernel η d v ξ I u s q.1.1.1 q.2 q.1.2 :=
    (hK u s).comp (f := fun q : ((Plane × Plane) × Ω) × Plane => ((q.1.1.1, q.2), q.1.2))
      ((measurable_fst.fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
  have h2 : Measurable fun q : ((Plane × Plane) × Ω) × Plane =>
      transitionKernel η d v ξ I s t q.2 q.1.1.2 q.1.2 :=
    (hK s t).comp (f := fun q : ((Plane × Plane) × Ω) × Plane => ((q.2, q.1.1.2), q.1.2))
      ((measurable_snd.prodMk measurable_fst.fst.snd).prodMk measurable_fst.snd)
  have hG : Measurable fun p : (Plane × Plane) × Ω => ∫⁻ x,
      transitionKernel η d v ξ I u s p.1.1 x p.2 * transitionKernel η d v ξ I s t x p.1.2 p.2 :=
    (h1.mul h2).lintegral_prod_right'
  have hpt : ∀ z : Plane × Plane, ∀ᵐ ω ∂P, transitionKernel η d v ξ I u t z.1 z.2 ω =
      ∫⁻ x, transitionKernel η d v ξ I u s z.1 x ω * transitionKernel η d v ξ I s t x z.2 ω :=
    fun z => Foundations.chapmanKolmogorov η d v l hd hv hdl Ω P ξ hξ I hI u s t hus hst z.1 z.2
  exact Foundations.FlowProof.ae_section (μ := (volume : Measure (Plane × Plane)))
    (F := fun p : (Plane × Plane) × Ω => transitionKernel η d v ξ I u t p.1.1 p.1.2 p.2)
    (G := fun p : (Plane × Plane) × Ω => ∫⁻ x, transitionKernel η d v ξ I u s p.1.1 x p.2 *
      transitionKernel η d v ξ I s t x p.1.2 p.2) (hK u t) hG hpt

/-- The kernel at a fixed sample point is measurable in the pair of ends. -/
public theorem stat_measurable_kernel (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hm : Measurable (Function.uncurry ξ)) {J : Set ℝ} (hJ : MeasurableSet J) (a b : ℝ) (ω : Ω) :
    Measurable fun p : Plane × Plane => transitionKernel η d v ξ J a b p.1 p.2 ω :=
  Measurable.of_uncurry_right
    (f := fun (p : Plane × Plane) (w : Ω) => transitionKernel η d v ξ J a b p.1 p.2 w)
    (multi_measurable_transitionKernel η hd hv hl hm hJ a b)

/-- Fubini for the kernel integrals: `∫ (∫ e(x) k(x,y) dx) g(y) dy = ∬ e(x) g(y) k(x,y)`. -/
public theorem stat_iter {e g : Plane → ℝ≥0∞} (he : Measurable e) (hg : Measurable g)
    {k : Plane × Plane → ℝ≥0∞} (hk : Measurable k) :
    ∫⁻ y, (∫⁻ x, e x * k (x, y)) * g y = ∫⁻ z : Plane × Plane, e z.1 * g z.2 * k z := by
  have hF : Measurable fun z : Plane × Plane => e z.1 * g z.2 * k z :=
    ((he.comp measurable_fst).mul (hg.comp measurable_snd)).mul hk
  rw [show (volume : Measure (Plane × Plane)) = volume.prod volume from rfl,
    lintegral_prod_symm' _ hF]
  refine lintegral_congr fun y => ?_
  have hx : Measurable fun x => e x * k (x, y) :=
    he.mul (Measurable.of_uncurry_right (f := fun x y => k (x, y)) hk)
  rw [← lintegral_mul_const _ hx]
  refine lintegral_congr fun x => ?_
  dsimp only
  ring

/-- A set squeezed up to two points. -/
private theorem stat_ae_eq_of {A B : Set ℝ} {a b : ℝ} (h₁ : ∀ r ∈ A, r ∉ B → r = a ∨ r = b)
    (h₂ : ∀ r ∈ B, r ∉ A → r = a ∨ r = b) : A =ᵐ[volume] B := by
  have hN : volume ({a, b} : Set ℝ) = 0 := (Set.toFinite _).measure_zero _
  rw [ae_eq_set]
  exact ⟨measure_mono_null (fun r hr => h₁ r hr.1 hr.2) hN,
    measure_mono_null (fun r hr => h₂ r hr.1 hr.2) hN⟩

/-- The trace of `I' = [u, t] ∖ [s, s+ς]` on `[u, s]`. -/
public theorem stat_trace_left {u s t ς : ℝ} (hst : s < t) :
    (Icc u t \ Icc s (s + ς)) ∩ Icc u s =ᵐ[volume] Icc u s ∩ Icc u s := by
  refine stat_ae_eq_of (a := s) (b := s + ς) (fun r hr hn => ?_) (fun r hr hn => ?_)
  · exact absurd (by rw [inter_self]; exact hr.2) hn
  · rw [inter_self] at hr
    left
    by_contra hne
    exact hn ⟨⟨⟨hr.1, hr.2.trans hst.le⟩, fun h => hne (le_antisymm hr.2 h.1)⟩, hr⟩

/-- The trace of `I' = [u, t] ∖ [s, s+ς]` on `[s, t]`. -/
public theorem stat_trace_right {u s t ς : ℝ} (hus : u < s) :
    (Icc u t \ Icc s (s + ς)) ∩ Icc s t =ᵐ[volume] Icc (s + ς) t ∩ Icc s t := by
  refine stat_ae_eq_of (a := s) (b := s + ς) (fun r hr hn => ?_) (fun r hr hn => ?_)
  · exfalso
    refine hn ⟨⟨?_, hr.2.2⟩, hr.2⟩
    by_contra h
    exact hr.1.2 ⟨hr.2.1, (not_le.1 h).le⟩
  · right
    by_contra hne
    refine hn ⟨⟨⟨hus.le.trans hr.2.1, hr.2.2⟩, fun h => hne (le_antisymm h.2 hr.1.1)⟩, hr.2⟩

variable [IsProbabilityMeasure P]

/-- **The numerator** as an integral of the kernel, at a sample point where the flow
representation `e^{F(y)} = ∫ K^{[u,t]}_{u,t}(x, y) e^{h₀(x)} dx` holds for almost every `y`. -/
public theorem stat_num_eq (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hm : Measurable (Function.uncurry ξ)) {u t : ℝ} {g : Plane → ℝ≥0∞} (hg : Measurable g)
    {h₀ : Height} {F : Plane → ℝ} {ω : Ω}
    (hF : ∀ᵐ y ∂(volume : Measure Plane), ENNReal.ofReal (Real.exp (F y)) =
      ∫⁻ x, transitionKernel η d v ξ (Icc u t) u t x y ω * ENNReal.ofReal (Real.exp (h₀ x))) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (F y)) * g y =
      ∫⁻ z : Plane × Plane, ENNReal.ofReal (Real.exp (h₀ z.1)) * g z.2 *
        transitionKernel η d v ξ (Icc u t) u t z.1 z.2 ω := by
  have hk := stat_measurable_kernel η hd hv hl hm (measurableSet_Icc (a := u) (b := t)) u t ω
  rw [← stat_iter h₀.continuous.measurable.exp.ennreal_ofReal hg hk]
  refine lintegral_congr_ae (hF.mono fun y hy => ?_)
  dsimp only
  rw [hy]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [mul_comm]

/-- **The denominator** as an integral of the kernel of `I' = [u, t] ∖ [s, s+ς]`, at a sample
point where the flow representation of `e^{H_s}` holds for almost every `x` and
Chapman–Kolmogorov at `s` holds for almost every pair of ends. -/
public theorem stat_den_eq (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hm : Measurable (Function.uncurry ξ)) {u s t ς : ℝ} (hus : u < s) (hς : 0 < ς)
    (hst : s + ς < t) {g : Plane → ℝ≥0∞} (hg : Measurable g) {h₀ h₁ : Height} {ω : Ω}
    (hF : ∀ᵐ x ∂(volume : Measure Plane), ENNReal.ofReal (Real.exp (h₁ x)) =
      ∫⁻ x₀, transitionKernel η d v ξ (Icc u s) u s x₀ x ω * ENNReal.ofReal (Real.exp (h₀ x₀)))
    (hCK : ∀ᵐ z ∂(volume : Measure (Plane × Plane)),
      transitionKernel η d v ξ (Icc u t \ Icc s (s + ς)) u t z.1 z.2 ω =
        ∫⁻ x, transitionKernel η d v ξ (Icc u t \ Icc s (s + ς)) u s z.1 x ω *
          transitionKernel η d v ξ (Icc u t \ Icc s (s + ς)) s t x z.2 ω) :
    ∫⁻ y, (∫⁻ x, ∫⁻ x', ENNReal.ofReal (Real.exp (h₁ x)) *
        ENNReal.ofReal (heatKernel ς (x' - x)) *
        transitionKernel η d v ξ (Icc (s + ς) t) (s + ς) t x' y ω) * g y =
      ∫⁻ z : Plane × Plane, ENNReal.ofReal (Real.exp (h₀ z.1)) * g z.2 *
        transitionKernel η d v ξ (Icc u t \ Icc s (s + ς)) u t z.1 z.2 ω := by
  set I' := Icc u t \ Icc s (s + ς) with hI'
  have hI'm : MeasurableSet I' := measurableSet_Icc.diff measurableSet_Icc
  have hsς : s < s + ς := by linarith
  have hst' : s < t := hsς.trans hst
  have hK (J : Set ℝ) (hJ : MeasurableSet J) (a b : ℝ) :
      Measurable fun z : Plane × Plane => transitionKernel η d v ξ J a b z.1 z.2 ω :=
    stat_measurable_kernel η hd hv hl hm hJ a b ω
  have hKl (J : Set ℝ) (hJ : MeasurableSet J) (a b : ℝ) (y : Plane) :
      Measurable fun x => transitionKernel η d v ξ J a b x y ω :=
    Measurable.of_uncurry_right (f := fun x y => transitionKernel η d v ξ J a b x y ω) (hK J hJ a b)
  have hKr (J : Set ℝ) (hJ : MeasurableSet J) (a b : ℝ) (x : Plane) :
      Measurable fun y => transitionKernel η d v ξ J a b x y ω :=
    Measurable.of_uncurry_left (f := fun x y => transitionKernel η d v ξ J a b x y ω) (hK J hJ a b)
  have he₀ : Measurable fun x => ENNReal.ofReal (Real.exp (h₀ x)) :=
    h₀.continuous.measurable.exp.ennreal_ofReal
  have he₁ : Measurable fun x => ENNReal.ofReal (Real.exp (h₁ x)) :=
    h₁.continuous.measurable.exp.ennreal_ofReal
  have hheat : Measurable fun p : Plane × Plane => ENNReal.ofReal (heatKernel ς (p.2 - p.1)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    unfold heatKernel
    fun_prop
  -- the kernels of `I'` on the two pieces
  have hK₁ (x₀ x : Plane) : transitionKernel η d v ξ I' u s x₀ x ω =
      transitionKernel η d v ξ (Icc u s) u s x₀ x ω :=
    multi_kernel_congr_ae η hd hv hl hI'm measurableSet_Icc (stat_trace_left hst') x₀ x ω
  have hK₂ (x y : Plane) : transitionKernel η d v ξ I' s t x y ω =
      ∫⁻ x', ENNReal.ofReal (heatKernel ς (x' - x)) *
        transitionKernel η d v ξ (Icc (s + ς) t) (s + ς) t x' y ω := by
    rw [multi_kernel_congr_ae η hd hv hl hI'm measurableSet_Icc (stat_trace_right hus) x y ω,
      multi_kernel_split η hd hv hl hm hsς hst x y ω, add_sub_cancel_left]
  -- the inner integral over `x, x'` for fixed `y`
  have hinner (y : Plane) : (∫⁻ x, ∫⁻ x', ENNReal.ofReal (Real.exp (h₁ x)) *
      ENNReal.ofReal (heatKernel ς (x' - x)) *
      transitionKernel η d v ξ (Icc (s + ς) t) (s + ς) t x' y ω) =
      ∫⁻ x₀, ENNReal.ofReal (Real.exp (h₀ x₀)) *
        ∫⁻ x, transitionKernel η d v ξ I' u s x₀ x ω * transitionKernel η d v ξ I' s t x y ω := by
    have hZ : Measurable fun x' => transitionKernel η d v ξ (Icc (s + ς) t) (s + ς) t x' y ω :=
      hKl _ measurableSet_Icc _ _ y
    have hK₁m : Measurable fun p : Plane × Plane =>
        transitionKernel η d v ξ (Icc u s) u s p.1 p.2 ω := hK _ measurableSet_Icc _ _
    have hK₂m : Measurable fun x => transitionKernel η d v ξ I' s t x y ω := hKl _ hI'm _ _ y
    calc (∫⁻ x, ∫⁻ x', ENNReal.ofReal (Real.exp (h₁ x)) *
          ENNReal.ofReal (heatKernel ς (x' - x)) *
          transitionKernel η d v ξ (Icc (s + ς) t) (s + ς) t x' y ω)
        = ∫⁻ x, ENNReal.ofReal (Real.exp (h₁ x)) * transitionKernel η d v ξ I' s t x y ω := by
          refine lintegral_congr fun x => ?_
          rw [hK₂, ← lintegral_const_mul]
          · refine lintegral_congr fun x' => ?_
            rw [mul_assoc]
          · exact (Measurable.of_uncurry_left
              (f := fun x x' => ENNReal.ofReal (heatKernel ς (x' - x))) hheat).mul hZ
      _ = ∫⁻ x, (∫⁻ x₀, transitionKernel η d v ξ (Icc u s) u s x₀ x ω *
            ENNReal.ofReal (Real.exp (h₀ x₀))) * transitionKernel η d v ξ I' s t x y ω := by
          refine lintegral_congr_ae (hF.mono fun x hx => ?_)
          dsimp only
          rw [hx]
      _ = ∫⁻ x, ∫⁻ x₀, ENNReal.ofReal (Real.exp (h₀ x₀)) *
            (transitionKernel η d v ξ I' u s x₀ x ω * transitionKernel η d v ξ I' s t x y ω) := by
          refine lintegral_congr fun x => ?_
          have hm1 : Measurable fun x₀ => transitionKernel η d v ξ (Icc u s) u s x₀ x ω *
              ENNReal.ofReal (Real.exp (h₀ x₀)) := (hKl _ measurableSet_Icc u s x).mul he₀
          rw [← lintegral_mul_const _ hm1]
          refine lintegral_congr fun x₀ => ?_
          rw [hK₁]
          ring
      _ = ∫⁻ x₀, ∫⁻ x, ENNReal.ofReal (Real.exp (h₀ x₀)) *
            (transitionKernel η d v ξ I' u s x₀ x ω * transitionKernel η d v ξ I' s t x y ω) := by
          refine lintegral_lintegral_swap ?_
          refine ((he₀.comp measurable_snd).mul (((hK _ hI'm _ _).comp
            (f := fun p : Plane × Plane => (p.2, p.1)) measurable_swap).mul
            (hK₂m.comp (f := fun p : Plane × Plane => p.1) measurable_fst))).aemeasurable
      _ = _ := by
          refine lintegral_congr fun x₀ => ?_
          rw [lintegral_const_mul]
          exact (hKr _ hI'm _ _ x₀).mul hK₂m
  simp_rw [hinner]
  have hCKm : Measurable fun z : Plane × Plane => ∫⁻ x, transitionKernel η d v ξ I' u s z.1 x ω *
      transitionKernel η d v ξ I' s t x z.2 ω := by
    refine Measurable.lintegral_prod_right' (f := fun q : (Plane × Plane) × Plane =>
      transitionKernel η d v ξ I' u s q.1.1 q.2 ω * transitionKernel η d v ξ I' s t q.2 q.1.2 ω) ?_
    exact ((hK _ hI'm _ _).comp (f := fun q : (Plane × Plane) × Plane => (q.1.1, q.2))
      (measurable_fst.fst.prodMk measurable_snd)).mul
      ((hK _ hI'm _ _).comp (f := fun q : (Plane × Plane) × Plane => (q.2, q.1.2))
        (measurable_snd.prodMk measurable_fst.snd))
  rw [stat_iter he₀ hg (k := fun z => ∫⁻ x, transitionKernel η d v ξ I' u s z.1 x ω *
    transitionKernel η d v ξ I' s t x z.2 ω) hCKm]
  refine lintegral_congr_ae (hCK.mono fun z hz => ?_)
  dsimp only
  rw [hz]

end KPZ.SHF
