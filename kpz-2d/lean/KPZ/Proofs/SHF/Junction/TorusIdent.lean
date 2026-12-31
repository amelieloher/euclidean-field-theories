module

public import KPZ.Proofs.SHF.Junction.MultiTelescope
import KPZ.Proofs.SHF.Junction.TorusCell
import KPZ.Proofs.SHF.Junction.TorusInvariance
import KPZ.Proofs.SHF.Junction.MultiIdent
import KPZ.Proofs.SHF.Junction.MultiSplit
import KPZ.Proofs.SHF.JunctionStarts
import KPZ.Proofs.Common.Lattice
import KPZ.Proofs.Foundations.Maps.Torus
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-!
# Corollary 3.5 of the SHF paper on a torus: `𝒵(Φ)` and `𝒵^ς(Φ)` as plane quantities

`paper-shf/sections/03-junction.tex:226–236` on a torus `𝕋_l`. With periodic `A₀, B ≥ 0`, a
periodic bounded `ψ` and the unfolded law of ends `multiEnds (1_cell A₀) B T` (`0 < β < ∞`),
almost surely the torus quantities of `Multi.partTorus.Stmt`, with `Φ(x) = (A₀(x₀) B(x_m)).toReal
ψ(x)` on `cell^{m+1}`, are the plane quantities `G_j = multiG … j` of the proof on the plane:
`𝒵(Φ) = G_0` (`torus_Z_eq`) and `𝒵^ς(Φ) = G_k` (`torus_Zς_eq`), `m = k + 1`. The kernels of the
statement are the plane kernels summed over the periods; the lattice invariance of the kernels
(`torus_kernel_add_diag`) and the unfolding `torus_cell_integral` reduce to the plane, and the
replaced factors of `𝒵^ς` are the kernels of `I_k` summed over the periods wherever these are
finite (`torus_factor_toReal`).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {l : ℝ≥0∞}
  {ξ : NoiseSpace l → Ω → ℝ} (η : Mollifier) {d v : ℝ}

omit [IsProbabilityMeasure P] in
/-- **The replaced factor on a torus**: where `∑_β K^{[u,t]}_{s,t}(x, y + β)` is finite,
`∫ p_{u-s}(z - x) ∑_β K^{[u,t]}_{u,t}(z, y + β) dz = ∑_β K^{[u,t]}_{s,t}(x, y + β)`. -/
public theorem torus_factor_toReal (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hm : Measurable (Function.uncurry ξ)) {s u t : ℝ} (hsu : s < u) (hut : u < t)
    (x y : Plane) (ω : Ω)
    (hK : ∑' β : lattice l, transitionKernel η d v ξ (Icc u t) s t x (y + β) ω ≠ ⊤) :
    ∫ z, heatKernel (u - s) (z - x) * ∑' β : lattice l,
        (transitionKernel η d v ξ (Icc u t) u t z (y + β) ω).toReal =
      (∑' β : lattice l, transitionKernel η d v ξ (Icc u t) s t x (y + β) ω).toReal := by
  have : Countable (lattice l) := KPZ.countable_lattice l
  have hKm (β : lattice l) : Measurable fun z =>
      transitionKernel η d v ξ (Icc u t) u t z (y + β) ω :=
    ((multi_measurable_transitionKernel η hd hv hl hm measurableSet_Icc u t).comp
      ((measurable_id.prodMk measurable_const).prodMk measurable_const) : _)
  have hp : Measurable fun z => ENNReal.ofReal (heatKernel (u - s) (z - x)) := by
    unfold heatKernel
    fun_prop
  have hHm : Measurable fun z => ENNReal.ofReal (heatKernel (u - s) (z - x)) *
      ∑' β : lattice l, transitionKernel η d v ξ (Icc u t) u t z (y + β) ω :=
    hp.mul (Measurable.tsum hKm)
  have hsum : ∑' β : lattice l, transitionKernel η d v ξ (Icc u t) s t x (y + β) ω =
      ∫⁻ z, ENNReal.ofReal (heatKernel (u - s) (z - x)) *
        ∑' β : lattice l, transitionKernel η d v ξ (Icc u t) u t z (y + β) ω := by
    simp_rw [multi_kernel_split η hd hv hl hm hsu hut x _ ω]
    have hPm (β : lattice l) : Measurable fun z => ENNReal.ofReal (heatKernel (u - s) (z - x)) *
        transitionKernel η d v ξ (Icc u t) u t z (y + β) ω := hp.mul (hKm β)
    rw [← lintegral_tsum fun β : lattice l => (hPm β).aemeasurable]
    exact lintegral_congr fun z => ENNReal.tsum_mul_left
  rw [hsum] at hK ⊢
  rw [← integral_toReal hHm.aemeasurable (ae_lt_top hHm hK)]
  refine integral_congr_ae ?_
  filter_upwards [ae_lt_top hHm hK] with z hz
  have hpz := Foundations.HeightHeat.kernel_pos (sub_pos.2 hsu) (z - x)
  have hfin : ∑' β : lattice l, transitionKernel η d v ξ (Icc u t) u t z (y + β) ω ≠ ⊤ := by
    intro h
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hpz).ne'] at hz
    exact lt_irrefl _ hz
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpz.le]
  rw [ENNReal.tsum_toReal_eq fun β => ENNReal.ne_top_of_tsum_ne_top hfin β]

omit [MeasurableSpace Ω] in
private theorem torus_tsum_toReal_congr {f g : lattice l → ℝ≥0∞} (hfg : ∀ β, f β = g β)
    (h : ∑' β, g β ≠ ⊤) : ∑' β, (f β).toReal = (∑' β, g β).toReal := by
  rw [ENNReal.tsum_toReal_eq fun β => ENNReal.ne_top_of_tsum_ne_top h β]
  exact tsum_congr fun β => by rw [hfg]

/-- The data of the cell integral for the kernels of an active set `I`, at one sample point. -/
private theorem torus_kernel_data (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hm : Measurable (Function.uncurry ξ)) {I : Set ℝ} (hI : MeasurableSet I) {k : ℕ}
    (τ : Fin (k + 2) → ℝ) (hτ : StrictMono τ) (ω : Ω) :
    (∀ i : Fin (k + 1), Measurable (Function.uncurry fun x y =>
      transitionKernel η d v ξ I (τ i.castSucc) (τ i.succ) x y ω)) ∧
    (∀ (i : Fin (k + 1)) x y a, a ∈ lattice l →
      transitionKernel η d v ξ I (τ i.castSucc) (τ i.succ) (x + a) (y + a) ω =
        transitionKernel η d v ξ I (τ i.castSucc) (τ i.succ) x y ω) ∧
    (∀ (i : Fin (k + 1)) x y, transitionKernel η d v ξ I (τ i.castSucc) (τ i.succ) x y ω ≠ 0) :=
  ⟨fun _ => ((multi_measurable_transitionKernel η hd hv hl hm hI _ _).comp
      (measurable_id.prodMk measurable_const) : _),
    fun _ x y _ ha => torus_kernel_add_diag η hd hv hl hm hI _ _ x y ha ω,
    fun i x y => multi_kernel_ne_zero η hd hv hl hm hI (hτ (Fin.castSucc_lt_succ (i := i))) x y ω⟩

/-- Almost surely, the plane integral with the kernels of `I_j` is finite. -/
private theorem torus_fin (hξ : IsWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) {k : ℕ} (τ : Fin (k + 2) → ℝ) (hτ : StrictMono τ) (ς : ℝ)
    (j : ℕ) {A B : Plane → ℝ≥0∞} (hA : Measurable A) (hB : Measurable B)
    (hβ0 : multiEnds A B (τ (Fin.last (k + 1)) - τ 0) univ ≠ 0)
    (hβt : multiEnds A B (τ (Fin.last (k + 1)) - τ 0) univ ≠ ⊤) :
    ∀ᵐ ω ∂P, ∫⁻ y : Fin (k + 2) → Plane, A (y 0) * B (y (Fin.last (k + 1))) *
      ∏ i : Fin (k + 1), transitionKernel η d v ξ (multiActive τ ς j) (τ i.castSucc) (τ i.succ)
        (y i.castSucc) (y i.succ) ω ≠ ⊤ := by
  have hl : 0 < l := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hI := multiActive_measurableSet τ ς j
  set β := multiEnds A B (τ (Fin.last (k + 1)) - τ 0) univ with hβ
  set ω₀ := β⁻¹ • multiEnds A B (τ (Fin.last (k + 1)) - τ 0) with hω₀
  have hprob : IsProbabilityMeasure ω₀ := by
    constructor
    rw [hω₀, Measure.smul_apply, smul_eq_mul, ← hβ, ENNReal.inv_mul_cancel hβ0 hβt]
  filter_upwards [multi_lintegral_mass η hξ hd hv hl hI τ hτ hA hB hβ0 hβt,
    junction_mass_const_ne_top hξ η hd hv hdl hI (τ 0) (τ (Fin.last (k + 1))) ω₀] with ω h₃ h₄
  rw [h₃]
  exact ENNReal.mul_ne_top hβt h₄

/-- **`𝒵(Φ) = G_0` on a torus**, almost surely. -/
public theorem torus_Z_eq (hξ : IsWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) {k : ℕ} (τ : Fin (k + 2) → ℝ) (hτ : StrictMono τ) (ς : ℝ)
    {A₀ B : Plane → ℝ≥0∞} (hA : Measurable A₀) (hB : Measurable B)
    (hAper : ∀ y a, a ∈ lattice l → A₀ (y + a) = A₀ y)
    (hBper : ∀ y a, a ∈ lattice l → B (y + a) = B y)
    (hβ0 : multiEnds ((cell l).indicator A₀) B (τ (Fin.last (k + 1)) - τ 0) univ ≠ 0)
    (hβt : multiEnds ((cell l).indicator A₀) B (τ (Fin.last (k + 1)) - τ 0) univ ≠ ⊤)
    {ψ : (Fin (k + 2) → Plane) → ℝ} (hψ : Measurable ψ) {M : ℝ} (hM : ∀ x, |ψ x| ≤ M)
    (hψper : ∀ x β, (∀ i, β i ∈ lattice l) → ψ (x + β) = ψ x) :
    ∀ᵐ ω ∂P, ∫ x in univ.pi (fun _ : Fin (k + 2) => cell l),
        (∏ i : Fin (k + 1), ∑' β : lattice l,
          (transitionKernel η d v ξ (Icc (τ i.castSucc) (τ i.succ)) (τ i.castSucc) (τ i.succ)
            (x i.castSucc) (x i.succ + β) ω).toReal) *
          ((A₀ (x 0) * B (x (Fin.last (k + 1)))).toReal * ψ x) =
      multiG η d v ξ τ ς ((cell l).indicator A₀) B ψ 0 ω := by
  have hl : 0 < l := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hm := hξ.measurable_uncurry
  have hI := multiActive_measurableSet τ ς 0
  filter_upwards [torus_fin η hξ hd hv hdl τ hτ ς 0 (hA.indicator (Maps.measurableSet_cell l)) hB
    hβ0 hβt] with ω hfin
  obtain ⟨hQ, hQinv, hQ0⟩ := torus_kernel_data η hd hv hl hm hI τ hτ ω
  have hq : ∀ (i : Fin (k + 1)) x y, ∑' β : lattice l,
      transitionKernel η d v ξ (multiActive τ ς 0) (τ i.castSucc) (τ i.succ) x (y + β) ω ≠ ⊤ →
      ∑' β : lattice l, (transitionKernel η d v ξ (Icc (τ i.castSucc) (τ i.succ)) (τ i.castSucc)
        (τ i.succ) x (y + β) ω).toReal = (∑' β : lattice l, transitionKernel η d v ξ
          (multiActive τ ς 0) (τ i.castSucc) (τ i.succ) x (y + β) ω).toReal :=
    fun i x y h => torus_tsum_toReal_congr (fun β =>
      (multi_kernel_congr η (multiActive_zero_inter hτ.monotone ς i) _ _ ω).symm) h
  exact torus_cell_integral hl _ _ hQ hQinv hQ0 hq hA hB hAper hBper hψ hM hψper hfin

/-- **`𝒵^ς(Φ) = G_k` on a torus**, almost surely. -/
public theorem torus_Zς_eq (hξ : IsWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) {k : ℕ} (τ : Fin (k + 2) → ℝ) (hτ : StrictMono τ) {ς : ℝ}
    (hς : 0 < ς) (hgap : ∀ i : Fin (k + 1), τ i.castSucc + ς < τ i.succ)
    {A₀ B : Plane → ℝ≥0∞} (hA : Measurable A₀) (hB : Measurable B)
    (hAper : ∀ y a, a ∈ lattice l → A₀ (y + a) = A₀ y)
    (hBper : ∀ y a, a ∈ lattice l → B (y + a) = B y)
    (hβ0 : multiEnds ((cell l).indicator A₀) B (τ (Fin.last (k + 1)) - τ 0) univ ≠ 0)
    (hβt : multiEnds ((cell l).indicator A₀) B (τ (Fin.last (k + 1)) - τ 0) univ ≠ ⊤)
    {ψ : (Fin (k + 2) → Plane) → ℝ} (hψ : Measurable ψ) {M : ℝ} (hM : ∀ x, |ψ x| ≤ M)
    (hψper : ∀ x β, (∀ i, β i ∈ lattice l) → ψ (x + β) = ψ x) :
    ∀ᵐ ω ∂P, ∫ x in univ.pi (fun _ : Fin (k + 2) => cell l),
        (∏ i : Fin (k + 1), if i.val = 0 then
            ∑' β : lattice l,
              (transitionKernel η d v ξ (Icc (τ i.castSucc) (τ i.succ))
                  (τ i.castSucc) (τ i.succ)
                (x i.castSucc) (x i.succ + β) ω).toReal
          else ∫ x' : Plane, heatKernel ς (x' - x i.castSucc) * ∑' β : lattice l,
            (transitionKernel η d v ξ (Icc (τ i.castSucc + ς) (τ i.succ))
                (τ i.castSucc + ς) (τ i.succ)
              (x') (x i.succ + β) ω).toReal) *
          ((A₀ (x 0) * B (x (Fin.last (k + 1)))).toReal * ψ x) =
      multiG η d v ξ τ ς ((cell l).indicator A₀) B ψ k ω := by
  have hl : 0 < l := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hm := hξ.measurable_uncurry
  have hI := multiActive_measurableSet τ ς k
  filter_upwards [torus_fin η hξ hd hv hdl τ hτ ς k (hA.indicator (Maps.measurableSet_cell l)) hB
    hβ0 hβt] with ω hfin
  obtain ⟨hQ, hQinv, hQ0⟩ := torus_kernel_data η hd hv hl hm hI τ hτ ω
  have hq : ∀ (i : Fin (k + 1)) x y, ∑' β : lattice l,
      transitionKernel η d v ξ (multiActive τ ς k) (τ i.castSucc) (τ i.succ) x (y + β) ω ≠ ⊤ →
      (if i.val = 0 then ∑' β : lattice l, (transitionKernel η d v ξ (Icc (τ i.castSucc)
          (τ i.succ)) (τ i.castSucc) (τ i.succ) x (y + β) ω).toReal
        else ∫ x' : Plane, heatKernel ς (x' - x) * ∑' β : lattice l,
          (transitionKernel η d v ξ (Icc (τ i.castSucc + ς) (τ i.succ)) (τ i.castSucc + ς)
            (τ i.succ) x' (y + β) ω).toReal) =
      (∑' β : lattice l, transitionKernel η d v ξ (multiActive τ ς k) (τ i.castSucc) (τ i.succ)
        x (y + β) ω).toReal := by
    intro i x y h
    split_ifs with hi
    · exact torus_tsum_toReal_congr (fun β => (multi_kernel_congr_ae η hd hv hl hI
        measurableSet_Icc (multiActive_last_inter_first hτ ς i hi) _ _ ω).symm) h
    · have hc (z : Plane) := multi_kernel_congr_ae η (ξ := ξ) hd hv hl hI measurableSet_Icc
        (multiActive_last_inter_pos hτ hς i hi) x z ω
      have hsu : τ i.castSucc < τ i.castSucc + ς := by linarith
      simp only [hc] at h ⊢
      have h' := torus_factor_toReal η hd hv hl hm hsu (hgap i) x y ω h
      rw [add_sub_cancel_left] at h'
      exact h'
  exact torus_cell_integral hl _ _ hQ hQinv hQ0 hq hA hB hAper hBper hψ hM hψper hfin

end KPZ.SHF
