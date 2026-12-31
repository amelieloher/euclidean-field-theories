module

public import KPZ.Proofs.SHF.Stationary.Proposition.DelayedNoise
public import KPZ.Proofs.SHF.Junction.StationaryEnds
public import KPZ.Defs.StationaryLaw
import KPZ.Proofs.SHF.Stationary.Proposition.DelayedKernel
import KPZ.Proofs.SHF.Junction.StationaryIdent
import KPZ.Proofs.SHF.Junction.StationaryFlow
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Common.GaussianKernels

/-!
# Proposition 4.1 of the SHF paper, Step 6: the two expressions as masses for `W'`

`paper-shf/sections/04-stationary.tex:180-182`. Let `u = s - σ/2`, `T = t + ς`,
`I = [u, T] ∖ [s, s+ς]` (the paper's `[s - σ/2, s] ∪ [s+ς, t+ς]` up to the points `s`, `s+ς`) and
`J₀ = [s+ς, s+ς+σ]`, so that `I ∖ J₀ = [u, T] ∖ [s, s+ς+σ]`. With the law of ends
`ν ∝ e^{H_u(x) - ⟨H_u⟩} p_{T-u}(y - x) g(y) dx dy` (`statKernel`), at almost every sample point
(`delay_ae_ratio`):

* `e^{F_{R²}(H_0,0)} Γ_{0,ς} = e^{⟨H_u⟩} β M^I_ν` for the delayed noise `W'`, and
* `e^{F_{R²}(H_0,0)} Γ_{σ,ς+σ} = e^{⟨H_u⟩} β M^{I∖J₀}_ν`,

with the same `β ∈ (0, ∞)`; here `e^{F} Γ_{a,b}` is `delayDen`, the integral
`∫ (∬ e^{H_s(x)} p_b(x' - x) 𝒵_{s+a,t}(x', y) dx dx') g(y) dy`. The paper: "by (e.HC) from the time
`s - σ/2` and by composition, since the noise is off during `(s, s+ς)`". In Lean: the kernels of
`W'` after `s + ς` are those of `W` delayed by `ς` (`kernel_delay_right`), those before `s` are
those of `W` (`kernel_delay_left`), and the identity of Corollary 3.3(ii) for the denominator
(`stat_den_eq`, with Chapman–Kolmogorov at `s` for `W'`) gives both. Moreover `Γ_{0,ς} < ∞`
almost surely (`delay_den_ne_top`, from the flow representation of `H_t` and the boundedness of
the periodic heights), which is (R2).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF.StationaryProof

/-- `e^{F_{R²}(H_0,0)} Γ_{a,b}` with `Γ_{a,b} = (ν_s •_b 𝒵_{s+a,t})(g)`, written with the start
`c = s + a` of the kernel: `∫ (∬ e^{H_s(x)} p_b(x' - x) 𝒵_{c,t}(x', y) dx dx') g(y) dy`. -/
@[expose] public noncomputable def delayDen (η : Mollifier) (d v : ℝ) {l : ℝ≥0∞} {Ω : Type*}
    (ξ : NoiseSpace l → Ω → ℝ) (H : ℝ → Ω → Height) (s b c t : ℝ) (g : Plane → ℝ≥0∞)
    (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ y, (∫⁻ x, ∫⁻ x', ENNReal.ofReal (Real.exp (H s ω x)) *
    ENNReal.ofReal (heatKernel b (x' - x)) * transitionKernel η d v ξ (Icc c t) c t x' y ω) * g y

/-- The centring of the initial height comes out of the kernel integral as `e^{⟨h⟩}` (a copy
of the private `KPZ.SHF.stat_lintegral_center`). -/
public theorem delay_lintegral_center (l : ℝ≥0∞) (h₀ : Height) (g : Plane → ℝ≥0∞)
    (K : Plane × Plane → ℝ≥0∞) :
    ∫⁻ z : Plane × Plane, ENNReal.ofReal (Real.exp (h₀ z.1)) * g z.2 * K z =
      ENNReal.ofReal (Real.exp (cellMean l h₀)) *
        ∫⁻ z : Plane × Plane, ENNReal.ofReal (Real.exp (center l h₀ z.1)) * g z.2 * K z := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  have h : h₀ z.1 = cellMean l h₀ + center l h₀ z.1 := by
    simp only [center, ContinuousMap.sub_apply, ContinuousMap.const_apply]
    ring
  rw [h, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  ring

/-- **(R2): the expression is finite**, if the start `h₁` is bounded, the end `F` is bounded
above, and `e^{F} = ∫ K(x, ·) e^{h₁(x)} dx` almost everywhere. -/
public theorem delay_den_ne_top {h₁ F : Height} {K : Plane → Plane → ℝ≥0∞}
    (hK : Measurable fun p : Plane × Plane => K p.1 p.2) {g : Plane → ℝ≥0∞}
    (hgi : ∫⁻ y, g y ≠ ⊤) {γ M₁ M₂ : ℝ} (hγ : 0 < γ) (hM₁ : ∀ x, |h₁ x| ≤ M₁)
    (hM₂ : ∀ y, F y ≤ M₂)
    (hF : ∀ᵐ y ∂(volume : Measure Plane), ENNReal.ofReal (Real.exp (F y)) =
      ∫⁻ x, K x y * ENNReal.ofReal (Real.exp (h₁ x))) :
    ∫⁻ y, (∫⁻ x, ∫⁻ x', ENNReal.ofReal (Real.exp (h₁ x)) *
      ENNReal.ofReal (heatKernel γ (x' - x)) * K x' y) * g y ≠ ⊤ := by
  set E := ENNReal.ofReal (Real.exp (2 * M₁))
  set c := ENNReal.ofReal (Real.exp (2 * M₁ + M₂))
  have hp : Measurable fun p : Plane × Plane => ENNReal.ofReal (heatKernel γ (p.2 - p.1)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    unfold heatKernel
    fun_prop
  have he : Measurable fun x' => ENNReal.ofReal (Real.exp (h₁ x')) :=
    h₁.continuous.measurable.exp.ennreal_ofReal
  have hin : ∀ᵐ y ∂(volume : Measure Plane), (∫⁻ x, ∫⁻ x', ENNReal.ofReal (Real.exp (h₁ x)) *
      ENNReal.ofReal (heatKernel γ (x' - x)) * K x' y) ≤ c := by
    filter_upwards [hF] with y hy
    have hKy : Measurable fun x' => K x' y := hK.comp (measurable_id.prodMk measurable_const)
    have hpx (x' : Plane) : Measurable fun x => ENNReal.ofReal (heatKernel γ (x' - x)) := by
      refine ENNReal.measurable_ofReal.comp ?_
      unfold heatKernel
      fun_prop
    calc (∫⁻ x, ∫⁻ x', ENNReal.ofReal (Real.exp (h₁ x)) *
          ENNReal.ofReal (heatKernel γ (x' - x)) * K x' y)
        ≤ ∫⁻ x, ∫⁻ x', (E * ENNReal.ofReal (Real.exp (h₁ x')) * K x' y) *
            ENNReal.ofReal (heatKernel γ (x' - x)) := by
          refine lintegral_mono fun x => lintegral_mono fun x' => ?_
          have key : ENNReal.ofReal (Real.exp (h₁ x)) ≤ E * ENNReal.ofReal (Real.exp (h₁ x')) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
            linarith [(abs_le.1 (hM₁ x)).2, (abs_le.1 (hM₁ x')).1]
          calc ENNReal.ofReal (Real.exp (h₁ x)) * ENNReal.ofReal (heatKernel γ (x' - x)) * K x' y
              = ENNReal.ofReal (Real.exp (h₁ x)) * K x' y *
                  ENNReal.ofReal (heatKernel γ (x' - x)) := by ring
            _ ≤ _ := by gcongr
      _ = ∫⁻ x', ∫⁻ x, (E * ENNReal.ofReal (Real.exp (h₁ x')) * K x' y) *
            ENNReal.ofReal (heatKernel γ (x' - x)) := by
          refine lintegral_lintegral_swap ?_
          refine Measurable.aemeasurable ?_
          change Measurable fun p : Plane × Plane => (E * ENNReal.ofReal (Real.exp (h₁ p.2)) *
            K p.2 y) * ENNReal.ofReal (heatKernel γ (p.2 - p.1))
          exact ((measurable_const.mul (he.comp measurable_snd)).mul (hKy.comp measurable_snd)).mul hp
      _ = ∫⁻ x', E * (K x' y * ENNReal.ofReal (Real.exp (h₁ x'))) := by
          refine lintegral_congr fun x' => ?_
          rw [lintegral_const_mul _ (hpx x'), lintegral_heatKernel_sub_left hγ, mul_one]
          ring
      _ = E * ENNReal.ofReal (Real.exp (F y)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hy]
      _ ≤ c := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          linarith [hM₂ y]
  have hle : (∫⁻ y, (∫⁻ x, ∫⁻ x', ENNReal.ofReal (Real.exp (h₁ x)) *
      ENNReal.ofReal (heatKernel γ (x' - x)) * K x' y) * g y) ≤ ∫⁻ y, c * g y :=
    lintegral_mono_ae (hin.mono fun y hy => by gcongr)
  refine ne_top_of_le_ne_top ?_ hle
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgi

variable {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞} (η : Mollifier) {d v : ℝ}

/-- **The expression as a kernel integral for `W'`**, at a sample point where the flow
representation of `e^{h₁}` from `h₀` on `[u, s]` holds (for `W`) and Chapman–Kolmogorov at `s`
holds for `W'`: for `s ≤ b < t` and `s + γ = b + ς`,
`∫ (∬ e^{h₁(x)} p_γ(x' - x) 𝒵_{b,t}(x', y)) g(y) = ∬ e^{h₀(x)} g(y) K'^{[u,T]∖[s,s+γ]}_{u,T}(x,y)`,
`T = t + ς`, with `K'` the kernels of `W'`. -/
public theorem delay_den_eq {ξ : NoiseSpace l → Ω → ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {u s t ς b γ : ℝ} (hm' : Measurable (Function.uncurry (delayNoise s t ς ξ))) (hus : u < s)
    (hς : 0 < ς) (hsb : s ≤ b) (hbt : b < t) (hγ : s + γ = b + ς) {g : Plane → ℝ≥0∞}
    (hg : Measurable g) {h₀ h₁ : Height} {ω : Ω}
    (hF : ∀ᵐ x ∂(volume : Measure Plane), ENNReal.ofReal (Real.exp (h₁ x)) =
      ∫⁻ x₀, transitionKernel η d v ξ (Icc u s) u s x₀ x ω * ENNReal.ofReal (Real.exp (h₀ x₀)))
    (hCK : ∀ᵐ z ∂(volume : Measure (Plane × Plane)),
      transitionKernel η d v (delayNoise s t ς ξ) (Icc u (t + ς) \ Icc s (s + γ)) u (t + ς)
          z.1 z.2 ω =
        ∫⁻ x, transitionKernel η d v (delayNoise s t ς ξ) (Icc u (t + ς) \ Icc s (s + γ)) u s
            z.1 x ω *
          transitionKernel η d v (delayNoise s t ς ξ) (Icc u (t + ς) \ Icc s (s + γ)) s (t + ς)
            x z.2 ω) :
    ∫⁻ y, (∫⁻ x, ∫⁻ x', ENNReal.ofReal (Real.exp (h₁ x)) *
        ENNReal.ofReal (heatKernel γ (x' - x)) *
        transitionKernel η d v ξ (Icc b t) b t x' y ω) * g y =
      ∫⁻ z : Plane × Plane, ENNReal.ofReal (Real.exp (h₀ z.1)) * g z.2 *
        transitionKernel η d v (delayNoise s t ς ξ) (Icc u (t + ς) \ Icc s (s + γ)) u (t + ς)
          z.1 z.2 ω := by
  have hγ0 : 0 < γ := by linarith
  have hK : ∀ x' y, transitionKernel η d v ξ (Icc b t) b t x' y ω =
      transitionKernel η d v (delayNoise s t ς ξ) (Icc (s + γ) (t + ς)) (s + γ) (t + ς) x' y ω :=
    fun x' y => (kernel_delay_right η ξ hd hv hl hς hsb hbt hγ x' y ω).symm
  have hF' : ∀ᵐ x ∂(volume : Measure Plane), ENNReal.ofReal (Real.exp (h₁ x)) =
      ∫⁻ x₀, transitionKernel η d v (delayNoise s t ς ξ) (Icc u s) u s x₀ x ω *
        ENNReal.ofReal (Real.exp (h₀ x₀)) := by
    simp_rw [kernel_delay_left η ξ hd hv hl (hsb.trans_lt hbt) hς (a := u) (b := s) le_rfl]
    exact hF
  simp_rw [hK]
  exact stat_den_eq η hd hv hl hm' hus hγ0 (by linarith) hg hF' hCK

/-- `x = β (β⁻¹ x)` for `β ∈ (0, ∞)` (a copy of the private `KPZ.SHF.stat_mul_inv_mul`). -/
theorem delay_mul_inv_mul {β x : ℝ≥0∞} (h0 : β ≠ 0) (ht : β ≠ ⊤) : x = β * (β⁻¹ * x) := by
  rw [← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul]

/-- **The ratio of the two expressions is the ratio of a removal for `W'`**, and (R2), almost
surely. See the module docstring. -/
public theorem delay_ae_ratio {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} {H : ℝ → Ω → Height} (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    (hH : IsStationarySolution η d v ξ P H) {s t ς σ : ℝ} (hς : 0 < ς) (hσ : 0 < σ)
    (hσt : σ < t - s) {g : Plane → ℝ≥0∞} (hg : Measurable g)
    (hgi : 0 < ∫⁻ y, g y ∧ ∫⁻ y, g y < ⊤)
    (hν : Measurable (statEnds (fun ω => center l (H (s - σ / 2) ω)) (fun _ => g)
      (t + ς - (s - σ / 2)))) :
    ∀ᵐ ω ∂P, delayDen η d v ξ H s ς s t g ω / delayDen η d v ξ H s (σ + ς) (s + σ) t g ω =
        mass η d v (delayNoise s t ς ξ) (Icc (s - σ / 2) (t + ς) \ Icc s (s + ς)) (s - σ / 2)
            (t + ς) (statKernel _ _ _ hν) ω /
          mass η d v (delayNoise s t ς ξ) (Icc (s - σ / 2) (t + ς) \ Icc s (s + (σ + ς)))
            (s - σ / 2) (t + ς) (statKernel _ _ _ hν) ω ∧
      mass η d v (delayNoise s t ς ξ) (Icc (s - σ / 2) (t + ς) \ Icc s (s + ς)) (s - σ / 2)
        (t + ς) (statKernel _ _ _ hν) ω ≠ ⊤ := by
  set u := s - σ / 2 with hu
  set T := t + ς with hT
  have hl : 0 < l := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hus : u < s := by linarith
  have hst : s < t := by linarith
  have hsT : s < T := by linarith
  have hTu : 0 < T - u := by linarith
  obtain ⟨hξ', -⟩ := delayNoise_spec hξ hst.le hς.le
  have hm := hξ.measurable_uncurry
  have hm' := hξ'.measurable_uncurry
  set φ : Ω → Height := fun ω => center l (H u ω) with hφ
  have hI0 : MeasurableSet (Icc u T \ Icc s (s + ς)) := measurableSet_Icc.diff measurableSet_Icc
  have hI1 : MeasurableSet (Icc u T \ Icc s (s + (σ + ς))) :=
    measurableSet_Icc.diff measurableSet_Icc
  filter_upwards [stat_ae_periodic hH u, hH.flow u s hus, hH.flow s t hst,
    stat_ae_flow_exp (η := η) Foundations.flowBasic hd hv hdl hlt hξ hus,
    stat_ae_flow_exp (η := η) Foundations.flowBasic hd hv hdl hlt hξ hst,
    stat_ae_chapman η hξ'.toIsWhiteNoise hd hv hdl hI0 hus hsT,
    stat_ae_chapman η hξ'.toIsWhiteNoise hd hv hdl hI1 hus hsT]
    with ω hper hfs hft hexps hexpt hCK0 hCK1
  set h₀ := H u ω with hh₀
  have hp₀ : IsPeriodic l h₀ := hper _ le_rfl
  have hps : IsPeriodic l (H s ω) := hper _ hus.le
  have hpt : IsPeriodic l (H t ω) := hper _ (hus.trans hst).le
  have hpc : IsPeriodic l (center l h₀) := by
    intro a ha x
    change h₀ (x + a) - cellMean l h₀ = h₀ x - cellMean l h₀
    rw [hp₀ a ha]
  obtain ⟨M, hM⟩ := Foundations.Tools.bounded_of_periodic hl hlt hpc
  have hβ0 : statMass φ (fun _ => g) (T - u) ω ≠ 0 := by
    refine (lt_of_lt_of_le ?_ (stat_ends_univ_ge (fun _ => hg) hTu (M := M) (ω := ω)
      fun x => (abs_le.1 (hM x)).1)).ne'
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' hgi.1.ne'
  have hβt : statMass φ (fun _ => g) (T - u) ω ≠ ⊤ :=
    (lt_of_le_of_lt (stat_ends_univ_le (fun _ => hg) hTu (M := M) (ω := ω)
      fun x => (abs_le.1 (hM x)).2) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgi.2)).ne
  have hβ : statMass φ (fun _ => g) (T - u) ω ≠ 0 ∧ statMass φ (fun _ => g) (T - u) ω ≠ ⊤ :=
    ⟨hβ0, hβt⟩
  -- the flow representation of `H_s` from `H_u`
  have hF₀ : ∀ᵐ x ∂(volume : Measure Plane), ENNReal.ofReal (Real.exp (H s ω x)) =
      ∫⁻ x₀, transitionKernel η d v ξ (Icc u s) u s x₀ x ω * ENNReal.ofReal (Real.exp (h₀ x₀)) := by
    rw [hfs]
    exact hexps h₀ hp₀
  have hden0 := delay_den_eq η hd hv hl hm' hus hς le_rfl hst rfl hg hF₀ hCK0
  have hden1 := delay_den_eq η hd hv hl hm' hus hς (by linarith : s ≤ s + σ)
    (by linarith : s + σ < t) (by ring : s + (σ + ς) = s + σ + ς) hg hF₀ hCK1
  rw [delay_lintegral_center l] at hden0 hden1
  have hm0 := stat_mass_ends η hd hv hl hm' hI0 (s := u) (t := T) (fun _ => hg) hν hβ
  have hm1 := stat_mass_ends η hd hv hl hm' hI1 (s := u) (t := T) (fun _ => hg) hν hβ
  set k := ENNReal.ofReal (Real.exp (cellMean l h₀)) * statMass φ (fun _ => g) (T - u) ω with hk
  have hk0 : k ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' hβ0
  have hkt : k ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hβt
  have e0 : delayDen η d v ξ H s ς s t g ω =
      k * mass η d v (delayNoise s t ς ξ) (Icc u T \ Icc s (s + ς)) u T
        (statKernel φ (fun _ => g) (T - u) hν) ω := by
    rw [delayDen, hden0, hm0, hk, mul_assoc, ← delay_mul_inv_mul hβ0 hβt]
  have e1 : delayDen η d v ξ H s (σ + ς) (s + σ) t g ω =
      k * mass η d v (delayNoise s t ς ξ) (Icc u T \ Icc s (s + (σ + ς))) u T
        (statKernel φ (fun _ => g) (T - u) hν) ω := by
    rw [delayDen, hden1, hm1, hk, mul_assoc, ← delay_mul_inv_mul hβ0 hβt]
  -- (R2)
  obtain ⟨Ms, hMs⟩ := Foundations.Tools.bounded_of_periodic hl hlt hps
  obtain ⟨Mt, hMt⟩ := Foundations.Tools.bounded_of_periodic hl hlt hpt
  have hFt : ∀ᵐ y ∂(volume : Measure Plane), ENNReal.ofReal (Real.exp (H t ω y)) =
      ∫⁻ x, transitionKernel η d v ξ (Icc s t) s t x y ω * ENNReal.ofReal (Real.exp (H s ω x)) := by
    rw [hft]
    exact hexpt (H s ω) hps
  have hfin : delayDen η d v ξ H s ς s t g ω ≠ ⊤ :=
    delay_den_ne_top (K := fun x y => transitionKernel η d v ξ (Icc s t) s t x y ω)
      (stat_measurable_kernel η hd hv hl hm measurableSet_Icc s t ω) hgi.2.ne hς hMs
      (fun y => (abs_le.1 (hMt y)).2) hFt
  refine ⟨?_, fun htop => hfin ?_⟩
  · rw [e0, e1, ENNReal.mul_div_mul_left _ _ hk0 hkt]
  · rw [e0, htop, ENNReal.mul_top hk0]

end KPZ.SHF.StationaryProof
