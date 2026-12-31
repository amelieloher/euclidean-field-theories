module

public import KPZ.Defs.SHF.Stationary
public import KPZ.Statements.Sec10.Defs.Covariance
import KPZ.Proofs.SHF.Measurements.PrelimitMoments
import KPZ.Proofs.SHF.Measurements.TwoFutureLaw
import KPZ.Proofs.SHF.Stationary.UniformBounds.Measure
import KPZ.Proofs.SHF.Stationary.UniformBounds.Moments
import KPZ.Proofs.Sec10.MeasurementReduction.StationaryCellVariance
import KPZ.Proofs.Foundations.MeasurementIntegrals.Moments
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Common.Covariance

/-!
# The two futures of the `k`-th equation give its mean covariance

Source: `paper-shf/sections/05-coupling.tex:30-43` ((e.kappa.k): "`κ^{(k)}_T(y) =
½E[U^{(k)}(0)U^{(k)}(y)]`") and `05-coupling.tex:91` (Step 2 of the proof of Proposition 5.3).

For the data of Corollary 4.2 at any length `R₀`, `T, b > 0` and `k` with `L_k ≥ 8`, `ε_k ≤ 1`:
with `U(y) = F_b(ν^{(k),1}_T, y) - F_b(ν^{(k),2}_T, y)`, `½E[U(0)U(y)]` is the mean covariance
`κ(T, b; 0, y) = ∫ μ₀(dh) Cov[F_b(flow_{0,T} h, 0), F_b(flow_{0,T} h, y)]` of the stationary law
`μ₀` of `(ε_k, v_k, L_k)` (`half_U_eq`). The normalising constant `F_{R₀²}(H₀, 0)` is common to
both futures and cancels in `U`; the law of the two futures is `futures_law`; the polarisation is
`frozen_covariance_pair`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace KPZ.SHF.MeasurementsProof

open Foundations UniformBoundsProof

variable {η : Mollifier} {R₀ : ℝ}

/-- `F_b(e^{h - c} dx, x) = F_b(h, x) - c` for an almost surely bounded height process. -/
private theorem measureHeight_heightMeasure {Ω : Type*} {H : ℝ → Ω → Height} {ω : Ω} {t : ℝ}
    {K : ℝ} (hK : ∀ x, |H t ω x| ≤ K) {b : ℝ} (hb : 0 < b) (x : Plane) :
    measureHeight b (heightMeasure H R₀ t ω) x =
      smoothedHeight b (H t ω) x - smoothedHeight (R₀ ^ 2) (H 0 ω) 0 :=
  measureHeight_withDensity hb (H t ω).continuous.measurable
    (fun z => (le_abs_self _).trans (hK z)) _ x

/-- **The prelimit covariance from the two futures** ((e.kappa.k)). -/
theorem half_U_eq (S : TwoFutureSequence η R₀) {k : ℕ} (hside : 8 ≤ S.side k)
    (heps : S.eps k ≤ 1) {T : ℝ} (hT : 0 < T) {b : ℝ} (hb : 0 < b) (y : Plane) :
    ∫ ω, (1 / 2 : ℝ) * ((measureHeight b (S.measure k T ω) 0 -
        measureHeight b (heightMeasure (S.H2 k) R₀ T ω) 0) *
      (measureHeight b (S.measure k T ω) y -
        measureHeight b (heightMeasure (S.H2 k) R₀ T ω) y)) ∂S.P k =
    stationaryMeanCovariance η (S.eps k) (S.v k)
      ((S.P k).map (fun ω => center (ENNReal.ofReal (S.side k)) (S.H k 0 ω))) (S.P k) (S.ξ k)
      T b 0 y := by
  set l := ENNReal.ofReal (S.side k)
  have hl8 : (8 : ℝ≥0∞) ≤ l := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hside
  have hl0 : 0 < l := lt_of_lt_of_le (by norm_num) hl8
  have hlt : l < ⊤ := ENNReal.ofReal_lt_top
  have hdl : ENNReal.ofReal (S.eps k) ≤ l := ENNReal.ofReal_le_ofReal (by linarith)
  have hH := (S.stationary k).measurable 0
  set fl : Height → S.Ω k → Height := fun h ω => flow η (S.eps k) (S.v k) (S.ξ k) 0 T h ω
  set fl' : Height → S.Ω k → Height := fun h ω => flow η (S.eps k) (S.v k) (S.ξ' k) 0 T h ω
  have hfm : Measurable (fun p : Height × S.Ω k => fl p.1 p.2) :=
    StationaryProof.measurable_flow (η := η) (S.eps_pos k) (S.v_pos k).le hdl (S.white k) hT.le
  have hLm : Measurable (fun ω => (fl (S.H k 0 ω) ω, fl' (S.H k 0 ω) ω)) :=
    (StationaryProof.measurable_random_flow (η := η) (S.eps_pos k) (S.v_pos k).le hdl
      (S.white k) hT.le hH).prodMk
      (StationaryProof.measurable_random_flow (η := η) (S.eps_pos k) (S.v_pos k).le hdl
        (S.white' k) hT.le hH)
  have hG1 : Measurable (fun z : Height × (S.Ω k × S.Ω k) => fl z.1 z.2.1) :=
    hfm.comp (f := fun z : Height × (S.Ω k × S.Ω k) => (z.1, z.2.1))
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hG2 : Measurable (fun z : Height × (S.Ω k × S.Ω k) => fl z.1 z.2.2) :=
    hfm.comp (f := fun z : Height × (S.Ω k × S.Ω k) => (z.1, z.2.2))
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  -- the observable of the pair of futures
  have hFm : ∀ x : Plane, Measurable (fun h : Height => smoothedHeight b h x) := fun x =>
    (MeasurementReduction.measurable_smooth_readout b).comp (f := fun h : Height => (h, x))
      (measurable_id.prodMk measurable_const)
  set G : Height × Height → ℝ := fun p => (1 / 2 : ℝ) *
    ((smoothedHeight b p.1 0 - smoothedHeight b p.2 0) *
      (smoothedHeight b p.1 y - smoothedHeight b p.2 y))
  have hGm : Measurable G :=
    measurable_const.mul ((((hFm 0).comp measurable_fst).sub ((hFm 0).comp measurable_snd)).mul
      (((hFm y).comp measurable_fst).sub ((hFm y).comp measurable_snd)))
  -- Step 1: the normalising constants cancel
  have h1 : (fun ω => (1 / 2 : ℝ) * ((measureHeight b (S.measure k T ω) 0 -
        measureHeight b (heightMeasure (S.H2 k) R₀ T ω) 0) *
      (measureHeight b (S.measure k T ω) y -
        measureHeight b (heightMeasure (S.H2 k) R₀ T ω) y))) =ᵐ[S.P k]
      fun ω => G (fl (S.H k 0 ω) ω, fl' (S.H k 0 ω) ω) := by
    filter_upwards [(S.stationary k).flow 0 T hT, bounded_ae hl0 hlt (S.stationary k) T,
      H2_bounded S hside heps T] with ω hω ⟨K, hK⟩ ⟨K', hK'⟩
    have h20 : S.H2 k 0 ω = S.H k 0 ω := H2_of_nonpos S k le_rfl ω
    have h2T : S.H2 k T ω = fl' (S.H k 0 ω) ω := H2_eq_flow S k hT.le ω
    simp only [StationarySequence.measure, measureHeight_heightMeasure hK hb,
      measureHeight_heightMeasure hK' hb, h20, h2T, G]
    rw [hω]
    ring
  rw [integral_congr_ae h1]
  -- Step 2: the law of the two futures
  have h2 := integral_map hLm.aemeasurable hGm.aestronglyMeasurable (μ := S.P k)
  rw [← h2, futures_law S hdl hT.le,
    integral_map (hG1.prodMk hG2).aemeasurable hGm.aestronglyMeasurable]
  have hlaw : (S.P k).map (S.H k 0) = (S.P k).map (fun ω => center l (S.H k 0 ω)) :=
    Measure.map_congr (center_initial (S.stationary k)).symm
  rw [hlaw]
  -- Step 3: polarisation
  have hμ := (S.stationary k).law 0
  let := hμ.1
  obtain ⟨_, -, hV⟩ := MeasurementProof.point_moments (η := η) (S.eps_pos k) (S.v_pos k).le hdl
    hlt (S.white k) hμ hb hT.le
  have hpair := (frozen_covariance_pair (hV T ⟨hT.le, le_rfl⟩ 0).1
    (hV T ⟨hT.le, le_rfl⟩ y).1).2
  simp only [G]
  rw [integral_const_mul, hpair]
  unfold stationaryMeanCovariance
  ring

end KPZ.SHF.MeasurementsProof
