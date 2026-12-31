module

public import KPZ.Proofs.Sec05.HelfferSjostrand.Energy.Semigroup
public import KPZ.Proofs.Sec05.HelfferSjostrand.Energy.Markov
public import KPZ.Proofs.Sec05.HelfferSjostrand.Energy.Centering
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Locality.Series

/-!
# The conditional means along the height flow

With `𝓕_r` the noise on `[0, r]`, the conditional mean `M_r = E[Φ(H_t) | 𝓕_r] = U_{t-r}(H_r)`
is a martingale. Its normalized increment minus the noise term is the conditional centering of
the linearization error of `U_{t-u}` between `H_r` and `H_u`.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal KPZ.Foundations.SemigroupDerivative

namespace KPZ.HelfferSjostrand.Energy

variable {l : ℝ≥0∞} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
variable [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} {η : Mollifier} {d v : ℝ}

/-- If `H` is square integrable in `C(𝕋_l)` and `f` is Lipschitz, then `f(H)` is square
integrable. -/
public theorem memLp_lipschitz_height {H : Ω → PeriodicHeight l}
    (hH : MemLp H 2 P) {f : PeriodicHeight l → ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K f) : MemLp (fun ω => f (H ω)) 2 P := by
  refine ((hH.norm.const_mul (K : ℝ)).add (memLp_const ‖f 0‖)).of_le
    (hK.continuous.comp_aestronglyMeasurable hH.aestronglyMeasurable) ?_
  refine ae_of_all _ fun ω => ?_
  change ‖f (H ω)‖ ≤ ‖(K : ℝ) * ‖H ω‖ + ‖f 0‖‖
  rw [Real.norm_eq_abs ((K : ℝ) * ‖H ω‖ + ‖f 0‖), abs_of_nonneg (by positivity)]
  have heq : f (H ω) = (f (H ω) - f 0) + f 0 := by ring
  calc
    ‖f (H ω)‖ ≤ ‖f (H ω) - f 0‖ + ‖f 0‖ := by
      conv_lhs => rw [heq]
      exact norm_add_le _ _
    _ ≤ _ := add_le_add (by simpa only [sub_zero] using hK.norm_sub_le (H ω) 0) le_rfl

/-- The observation in (2.5) has a second moment at every nonnegative time. -/
public theorem memLp_observation (h1 : Foundations.SmoothStart.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {h : Height} (hp : IsPeriodic l h)
    {Φ : Height → ℝ} {K : ℝ≥0} (hK : LipschitzWith K (onTorus l Φ))
    {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun ω => Φ (flow η d v ξ 0 t h ω)) 2 P := by
  let H := periodicFlow η d v ξ t h
  let f := onTorus l Φ
  have hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hH : MemLp H 2 P := memLp_periodicFlow h1 hd hv hdl hlt hξ hp ht
  have hper := (Foundations.flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht).2.2.1
  have he : (fun ω => f (H ω)) =ᵐ[P] fun ω => Φ (flow η d v ξ 0 t h ω) :=
    hper.mono fun ω hω => PeriodicHeight.onTorus_toPeriodic hl hlt Φ (hω _ hp).1
  exact MemLp.ae_eq he (memLp_lipschitz_height hH hK)

/-- The conditional mean at time r agrees almost surely with the semigroup average of the
observation, evaluated at the current height. -/
private theorem condExp_eq_average
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {h : Height} (hp : IsPeriodic l h)
    {Φ : Height → ℝ} (hΦ : Continuous (onTorus l Φ)) {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t)
    (hI : Integrable (fun ω => Φ (flow η d v ξ 0 t h ω)) P) :
    condExp (Foundations.flowTimeSigma ξ 0 r) P (fun ω => Φ (flow η d v ξ 0 t h ω)) =ᵐ[P]
      fun ω => average η d v P ξ Φ (t - r) (periodicFlow η d v ξ r h ω) := by
  have hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let Ψ (g : Height) := onTorus l Φ (toPeriodic l g)
  have hΨ : Measurable Ψ :=
    hΦ.measurable.comp (Foundations.SemigroupDerivative.measurable_toPeriodic hl hlt)
  have hΨeq {g : Height} (hg : IsPeriodic l g) : Ψ g = Φ g :=
    PeriodicHeight.onTorus_toPeriodic hl hlt _ hg
  have hper (s : ℝ) (hs : 0 ≤ s) :=
    (Foundations.flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 s hs).2.2.1
  have he : (fun ω => Φ (flow η d v ξ 0 t h ω)) =ᵐ[P]
      fun ω => Ψ (flow η d v ξ 0 t h ω) :=
    (hper t (hr.trans hrt)).mono fun _ hω => (hΨeq (hω _ hp).1).symm
  refine (condExp_congr_ae he).trans ((condExp_terminal_height hd hv hdl hlt hξ hp hr hrt
    hΨ (hI.congr he)).trans ?_)
  filter_upwards [hper r hr] with ω hω
  have hpr : IsPeriodic l (flow η d v ξ 0 r h ω) := (hω _ hp).1
  rw [average, periodicFlow, onTorus, PeriodicHeight.toContinuousMap_toPeriodic hl hlt hpr]
  exact integral_congr_ae ((hper (t - r) (sub_nonneg.2 hrt)).mono
    fun _ hz => hΨeq (hz _ hpr).1)

/-- For `0 ≤ r ≤ u ≤ t`, `E[M_u | 𝓕_r] = M_r`, where `M_q = U_{t-q}(H_q)`. -/
public theorem average_martingale
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {h : Height} (hp : IsPeriodic l h)
    {Φ : Height → ℝ} (hΦ : Continuous (onTorus l Φ)) {r u t : ℝ}
    (hr : 0 ≤ r) (hru : r ≤ u) (hut : u ≤ t)
    (hI : Integrable (fun ω => Φ (flow η d v ξ 0 t h ω)) P) :
    let M (q : ℝ) (ω : Ω) := average η d v P ξ Φ (t - q) (periodicFlow η d v ξ q h ω)
    condExp (Foundations.flowTimeSigma ξ 0 r) P (M u) =ᵐ[P] M r := by
  have hle : Foundations.flowTimeSigma ξ 0 r ≤ Foundations.flowTimeSigma ξ 0 u :=
    Foundations.Regional.noiseSigma_mono (Set.prod_mono (Icc_subset_Icc_right hru) Subset.rfl)
  have hm : Foundations.flowTimeSigma ξ 0 u ≤ mΩ :=
    Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise
  exact (condExp_congr_ae (condExp_eq_average hd hv hdl hlt hξ hp hΦ (hr.trans hru) hut hI).symm)
    |>.trans ((condExp_condExp_of_le hle hm).trans
      (condExp_eq_average hd hv hdl hlt hξ hp hΦ hr (hru.trans hut) hI))

/-- The normalized error of the martingale increment in (2.5) is the conditional centering
of the error of the spatial Taylor approximation. -/
public theorem centered_normalized_error {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {M M' B L : Ω → ℝ} (hM' : MemLp M' 2 P) (hB : MemLp B 2 P)
    (hBm : AEStronglyMeasurable[m] B P) (hL : MemLp L 2 P)
    (hce : P[M' | m] =ᵐ[P] M) (hLc : P[L | m] =ᵐ[P] 0) (c : ℝ) :
    let R := c • (M' - B) - L
    c • (M' - M) - L =ᵐ[P] R - P[R | m] := by
  have hBce := condExp_of_aestronglyMeasurable' hm hBm (hB.integrable one_le_two)
  have hA := (hM'.sub hB).const_smul c
  have hAc := condExp_smul (μ := P) c (M' - B) m
  have hSc := condExp_sub (hM'.integrable one_le_two) (hB.integrable one_le_two) m
  have hRc := condExp_sub (hA.integrable one_le_two) (hL.integrable one_le_two) m
  filter_upwards [hBce, hce, hLc, hAc, hSc, hRc] with ω hb hq hl ha hs hrc
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hb, hq, hl, Pi.zero_apply, ha, hs,
    hrc, sub_zero]
  ring

end KPZ.HelfferSjostrand.Energy
