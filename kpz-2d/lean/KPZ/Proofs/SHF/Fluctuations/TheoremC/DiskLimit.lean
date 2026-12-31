module

public import KPZ.Proofs.SHF.Fluctuations.TheoremC.DiskTest
public import KPZ.Proofs.SHF.Fluctuations.TheoremC.LogLaw
import KPZ.Proofs.SHF.Fluctuations.TheoremC.PartC
import KPZ.Proofs.SHF.Fluctuations.DiskMass.Upper

/-!
# Theorem C(e): the mass of a disk in the limit, positivity and moments

Source: `paper-shf/sections/06-fluctuations.tex:152`: "Lemma 2.3(b) shows that the masses
`e^{D_T(d√T)}` of the equation at strength `v` converge in law to `e^{D^*}` as `v → 0`. By
Lemma 6.2(i) the variables `D_T(d√T)` are bounded in every `L^p`. So the limit is positive,
`D_T(d√T) → D^*` in law with all moments".

Notation along a sequence as in `Transfer.RefSeqLimit`: `eqM k = 𝒵^{(k)}_{0,T}(B_q × ℝ²)`,
`eqD k = D_T(q)` at strength `v_k`, `eqγ k = γ(v_k)`, `eqA k = A_{v_k}`. Given the bounds at
strength `v_k` for large `k` and the limits `γ(v_k) → γ_*`, `A_{v_k}(T) → A_*(T)`
(`Transfer.partSequence`), the mass of the limit is positive (`limit_pos`) and
`‖log M - log T - γ_*T - log(πd²)‖_p ≤ C(p)(A_*(T) + 1) + 1` (`limit_lp`).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace KPZ.SHF.PartEProof

open Transfer

/-- The mass of the disk `B_q × ℝ²` at strength `v_k`. -/
@[expose] noncomputable def eqM (η : Mollifier) (vs : ℕ → ℝ) (N : NoiseSequence) (T q : ℝ)
    (k : ℕ) (ω : N.Ω k) : ℝ :=
  (kernelFlow η (refCutoff (vs k)) (vs k) (N.ξ k) 0 T ω (leftDisk q)).toReal

/-- `D_T(q)` at strength `v_k`. -/
@[expose] noncomputable def eqD (η : Mollifier) (vs : ℕ → ℝ) (N : NoiseSequence) (T q : ℝ)
    (k : ℕ) (ω : N.Ω k) : ℝ :=
  diskLog (kernelFlow η (refCutoff (vs k)) (vs k) (N.ξ k)) T q ω

/-- `γ(v_k)`. -/
@[expose] noncomputable def eqγ (η : Mollifier) (vs : ℕ → ℝ) (N : NoiseSequence) (k : ℕ) : ℝ :=
  velocity η (refCutoff (vs k)) (vs k) (N.P k) (N.ξ k)

/-- `A_{v_k}(T)`. -/
@[expose] noncomputable def eqA (η : Mollifier) (vs : ℕ → ℝ) (N : NoiseSequence) (T : ℝ)
    (k : ℕ) : ℝ :=
  twoEndedGrowthSize η (refCutoff (vs k)) (vs k) (N.P k) (N.ξ k) T

theorem one_le_eqA (η : Mollifier) (vs : ℕ → ℝ) (N : NoiseSequence) (T : ℝ) (k : ℕ) :
    1 ≤ eqA η vs N T k :=
  Transfer.one_le_twoEndedGrowthSize η _ _ (N.P k) (N.ξ k) T

/-- Eventually within `ε` of the limit. -/
theorem ev_close {u : ℕ → ℝ} {a : ℝ} (h : Tendsto u atTop (𝓝 a)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, a - ε ≤ u k ∧ u k ≤ a + ε := by
  filter_upwards [Metric.tendsto_nhds.1 h ε hε] with k hk
  rw [Real.dist_eq, abs_lt] at hk
  constructor <;> linarith [hk.1, hk.2]

section Seq

variable {η : Mollifier} {vs : ℕ → ℝ} {N : NoiseSequence} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {Z₀ : Flow Ω}

/-- `log M_k = D_k + log(πd²) + log T`, almost surely. -/
theorem ae_log_eqM (hN : RefSeqLimit η vs N P Z₀) {d T : ℝ} (hd : 0 < d) (hT : 0 < T) (k : ℕ) :
    ∀ᵐ ω ∂N.P k, Real.log (eqM η vs N T (d * Real.sqrt T) k ω) =
      eqD η vs N T (d * Real.sqrt T) k ω + Real.log (Real.pi * d ^ 2) + Real.log T := by
  filter_upwards [ae_log_leftDisk η (N.white k).toIsWhiteNoise
    (Real.exp_pos _ : 0 < refCutoff (vs k)) (hN.1 k).le hT hd] with ω hω
  simp only [eqM, eqD, refCutoff] at hω ⊢
  linarith

theorem ae_eqM_pos (hN : RefSeqLimit η vs N P Z₀) {T q : ℝ} (hT : 0 < T) (hq : 0 < q) (k : ℕ) :
    ∀ᵐ ω ∂N.P k, 0 < eqM η vs N T q k ω :=
  ae_leftDisk_pos η (N.white k).toIsWhiteNoise (Real.exp_pos _ : 0 < refCutoff (vs k))
    (hN.1 k).le hT hq

theorem measurable_eqM (hN : RefSeqLimit η vs N P Z₀) {T : ℝ} (hT : 0 < T) (q : ℝ) (k : ℕ) :
    Measurable (eqM η vs N T q k) :=
  measurable_leftDisk η (N.white k).toIsWhiteNoise (Real.exp_pos _ : 0 < refCutoff (vs k))
    (hN.1 k).le hT q

/-- `100 e^{-(x/s)²/100} ≤ ε` for `x` large. -/
theorem exists_gauss_small {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∃ x : ℝ, 0 ≤ x ∧ 100 * Real.exp (-(x / s) ^ 2 / 100) ≤ ε := by
  set ε' := min ε 1
  have hε' : 0 < ε' := lt_min hε one_pos
  refine ⟨s * (100 / ε'), by positivity, ?_⟩
  have hx : -(s * (100 / ε') / s) ^ 2 / 100 = -(100 / ε' ^ 2) := by
    rw [mul_div_cancel_left₀ _ hs.ne']
    ring
  rw [hx]
  have h1 := Real.add_one_le_exp (100 / ε' ^ 2)
  have h2 : Real.exp (-(100 / ε' ^ 2)) ≤ ε' ^ 2 / 100 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    linarith
  have h3 : ε' ≤ 1 := min_le_right _ _
  have h4 : ε' ≤ ε := min_le_left _ _
  nlinarith

/-- **The mass of the limit is positive.** -/
theorem limit_pos (hN : RefSeqLimit η vs N P Z₀) {d T s : ℝ} (hd : 0 < d) (hT : 0 < T)
    (hs : 0 < s) (hγ : Tendsto (eqγ η vs N) atTop (𝓝 (flowFreeEnergy P Z₀ 1)))
    (hA : Tendsto (eqA η vs N T) atTop (𝓝 (flowSize P Z₀ 1 T)))
    (htail : ∀ᶠ k in atTop, ∀ x : ℝ, 0 ≤ x →
      N.P k {ω | eqD η vs N T (d * Real.sqrt T) k ω ≤ eqγ η vs N k * T - x * eqA η vs N T k} ≤
        ENNReal.ofReal (100 * Real.exp (-(x / s) ^ 2 / 100))) :
    ∀ᵐ ω ∂P, 0 < (Z₀ 0 T ω (leftDisk (d * Real.sqrt T))).toReal := by
  have hq : 0 < d * Real.sqrt T := mul_pos hd (Real.sqrt_pos.2 hT)
  refine ae_pos_of_lawConv (lawConv_leftDisk hN hT _)
    (measurable_flow_disk hN.2.2.1 0 T (measurableSet_leftDisk _)).aemeasurable
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg) fun ε hε => ?_
  obtain ⟨x, hx, hxε⟩ := exists_gauss_small hs hε
  set γ := flowFreeEnergy P Z₀ 1
  set A := flowSize P Z₀ 1 T
  refine ⟨Real.exp (Real.log (Real.pi * d ^ 2) + Real.log T + γ * T - 1 - x * (A + 1)),
    Real.exp_pos _, ?_⟩
  filter_upwards [htail, ev_close hγ (show 0 < 1 / T by positivity),
    ev_close hA one_pos] with k hk hγk hAk
  refine (measure_mono_ae ?_).trans ((hk x hx).trans (ENNReal.ofReal_le_ofReal hxε))
  filter_upwards [ae_log_eqM hN hd hT k, ae_eqM_pos hN hT hq k] with ω hlog hpos hω
  have hω : eqM η vs N T (d * Real.sqrt T) k ω ≤ _ := hω
  show eqD η vs N T (d * Real.sqrt T) k ω ≤ eqγ η vs N k * T - x * eqA η vs N T k
  have h1 := Real.log_le_log hpos hω
  rw [Real.log_exp, hlog] at h1
  have h2 : γ * T - 1 ≤ eqγ η vs N k * T := by
    have := mul_le_mul_of_nonneg_right hγk.1 hT.le
    rw [sub_mul, div_mul_cancel₀ _ hT.ne'] at this
    linarith
  have h3 : x * eqA η vs N T k ≤ x * (A + 1) := mul_le_mul_of_nonneg_left hAk.2 hx
  linarith

/-- **The moments in the limit.** -/
theorem limit_lp (hN : RefSeqLimit η vs N P Z₀) {d T : ℝ} (hd : 0 < d) (hT : 0 < T)
    (hpos : ∀ᵐ ω ∂P, 0 < (Z₀ 0 T ω (leftDisk (d * Real.sqrt T))).toReal)
    (hγ : Tendsto (eqγ η vs N) atTop (𝓝 (flowFreeEnergy P Z₀ 1)))
    (hA : Tendsto (eqA η vs N T) atTop (𝓝 (flowSize P Z₀ 1 T))) {p K : ℝ} (hp : 1 ≤ p)
    (hK : 0 ≤ K)
    (hLp : ∀ᶠ k in atTop, eLpNorm (fun ω => eqD η vs N T (d * Real.sqrt T) k ω -
      eqγ η vs N k * T) (ENNReal.ofReal p) (N.P k) ≤ ENNReal.ofReal (K * eqA η vs N T k)) :
    eLpNorm (fun ω => Real.log (Z₀ 0 T ω (leftDisk (d * Real.sqrt T))).toReal - Real.log T -
        (flowFreeEnergy P Z₀ 1 * T + Real.log (Real.pi * d ^ 2))) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (K * (flowSize P Z₀ 1 T + 1) + 1) := by
  have hq : 0 < d * Real.sqrt T := mul_pos hd (Real.sqrt_pos.2 hT)
  have hp0 : 0 < p := by linarith
  set γ := flowFreeEnergy P Z₀ 1
  set A := flowSize P Z₀ 1 T
  set c := Real.log T + γ * T + Real.log (Real.pi * d ^ 2) with hc
  set B := K * (A + 1) + 1 with hB
  have hB0 : 0 ≤ B := by
    have : 0 ≤ A := by linarith [Transfer.one_le_flowSize P Z₀ 1 T]
    positivity
  have hMm := measurable_flow_disk hN.2.2.1 0 T (measurableSet_leftDisk (d * Real.sqrt T))
  have hfm : Measurable fun ω => Real.log (Z₀ 0 T ω (leftDisk (d * Real.sqrt T))).toReal - c :=
    (Real.measurable_log.comp hMm).sub_const _
  have he : (fun ω => Real.log (Z₀ 0 T ω (leftDisk (d * Real.sqrt T))).toReal - Real.log T -
      (γ * T + Real.log (Real.pi * d ^ 2))) =
      fun ω => Real.log (Z₀ 0 T ω (leftDisk (d * Real.sqrt T))).toReal - c := by
    funext ω; rw [hc]; ring
  rw [he, TheoremCProof.eLpNorm_le_iff hfm.aestronglyMeasurable hp]
  refine lintegral_log_le (lawConv_leftDisk hN hT _) hMm.aemeasurable
    (fun k => ae_eqM_pos hN hT hq k) hpos hp0 ?_
  filter_upwards [hLp, ev_close hγ (show 0 < 1 / T by positivity), ev_close hA one_pos]
    with k hk hγk hAk
  have hwn := (N.white k).toIsWhiteNoise
  have hDm : Measurable (eqD η vs N T (d * Real.sqrt T) k) := by
    unfold eqD diskLog
    exact Real.measurable_log.comp (ENNReal.measurable_toReal.comp
      (DiskMassProof.measurable_disk η hwn (Real.exp_pos _) (hN.1 k).le hT _))
  have hcongr : (fun ω => Real.log (eqM η vs N T (d * Real.sqrt T) k ω) - c) =ᵐ[N.P k]
      fun ω => (eqD η vs N T (d * Real.sqrt T) k ω - eqγ η vs N k * T) +
        (eqγ η vs N k - γ) * T := by
    filter_upwards [ae_log_eqM hN hd hT k] with ω hω
    rw [hω, hc]
    ring
  have hconst : eLpNorm (fun _ : N.Ω k => (eqγ η vs N k - γ) * T) (ENNReal.ofReal p) (N.P k) ≤
      ENNReal.ofReal 1 := by
    refine (eLpNorm_le_of_ae_bound (C := 1) aestronglyMeasurable_const
      (ae_of_all _ fun _ => ?_)).trans ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos hT, ← le_div_iff₀ hT, abs_le]
      constructor <;> linarith [hγk.1, hγk.2]
    · rw [measure_univ, ENNReal.one_rpow, one_mul]
  have hE : eLpNorm (fun ω => Real.log (eqM η vs N T (d * Real.sqrt T) k ω) - c)
      (ENNReal.ofReal p) (N.P k) ≤ ENNReal.ofReal B := by
    rw [eLpNorm_congr_ae hcongr]
    refine (eLpNorm_add_le (f := fun ω => eqD η vs N T (d * Real.sqrt T) k ω - eqγ η vs N k * T)
      (g := fun _ => (eqγ η vs N k - γ) * T) (ENNReal.one_le_ofReal.2 hp)).trans ?_
    refine (add_le_add hk hconst).trans ?_
    rw [← ENNReal.ofReal_add (by have := one_le_eqA η vs N T k; positivity) zero_le_one, hB]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left hAk.2 hK
    linarith
  exact (TheoremCProof.eLpNorm_le_iff
    ((Real.measurable_log.comp (measurable_eqM hN hT _ k)).sub_const c).aestronglyMeasurable
    hp).1 hE

end Seq

end KPZ.SHF.PartEProof
