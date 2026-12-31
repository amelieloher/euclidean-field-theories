module

public import YMFlow.M2.Proofs.HSForm.DenseK
public import YMFlow.Lib.Haar.Haar02
import YMFlow.Lib.Haar.Haar04
import YMFlow.Lib.Haar.Haar05
import YMFlow.Lib.Taylor.Taylor19
import YMFlow.Lib.Taylor.Taylor26
public import YMFlow.Lib.Taylor.Taylor28

/-!
# Part (b) of x.hsform: `𝔡(μ)` is dense in the square integrable vector fields

Let `y ⊥ 𝔡(μ)` in `L²(μ)`, `P` the orthogonal projection onto the closure `K` of the gradients. For a
smooth `F` and a frame index `c`, the field `F e_c` is smooth; `F e_c - P(F e_c)` has divergence `0`
and exterior derivative `d(F e_c)`, so it lies in `𝔡(μ)`: hence `E[F (y - Py)^c] = 0`. The field
`P(F e_c / w)` has the divergence `∂*_{haar}(F e_c) / w` and exterior derivative `0`, so it lies in
`𝔡(μ)`: hence `∫ F (Py)^c d(haar) = 0`. So `y = 0`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory

namespace YMFlow.M2.Proofs.HSForm

open YMFlow

variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## The subspace `𝔡(μ)` -/

/-- The classes of the fields of `𝔡(μ)`. -/
def Dsub (μ : Measure (ι → SU N)) [IsFiniteMeasure μ] : Submodule ℝ (Lp (Ev ι N) 2 μ) where
  carrier := {f | ∃ Z, HS.InFd μ Z ∧ (f : (ι → SU N) → Ev ι N) =ᵐ[μ] vemb Z}
  add_mem' := by
    rintro f f' ⟨Z, hZ, hf⟩ ⟨Z', hZ', hf'⟩
    refine ⟨Z + Z', Lib.Taylor.inFd_add hZ hZ', ?_⟩
    filter_upwards [Lp.coeFn_add f f', hf, hf'] with U h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, vemb_add]
  zero_mem' := by
    refine ⟨0, Lib.Taylor.inFd_zero μ, ?_⟩
    filter_upwards [Lp.coeFn_zero (Ev ι N) 2 μ] with U h
    rw [h]
    exact PiLp.ext fun c => by simp only [Pi.zero_apply, PiLp.zero_apply, vemb_apply, Lib.Haar.cmp_zero]
  smul_mem' := by
    rintro r f ⟨Z, hZ, hf⟩
    refine ⟨r • Z, Lib.Taylor.inFd_smul r hZ, ?_⟩
    filter_upwards [Lp.coeFn_smul r f, hf] with U h1 h2
    rw [h1, Pi.smul_apply, h2, vemb_smul]

theorem isDiv_congr {μ : Measure (ι → SU N)} {X X' : (ι → SU N) → (ι → Lie N)}
    {g : (ι → SU N) → ℝ} (hXX' : X =ᵐ[μ] X') (h : HS.IsDivergence μ X g) :
    HS.IsDivergence μ X' g :=
  ⟨h.1.ae_eq hXX', h.2.1, fun F hF => by
    rw [← h.2.2 F hF]
    exact integral_congr_ae (by filter_upwards [hXX'] with U hU; rw [hU])⟩

/-! ## Test fields -/

/-- The field `F e_c`. -/
def tf (F : (ι → SU N) → ℝ) (c : HS.VecIdx ι N) (U : ι → SU N) : ι → Lie N :=
  F U • HS.basisAt c

omit [Fintype ι] in
theorem xc_tf (F : (ι → SU N) → ℝ) (c a : HS.VecIdx ι N) :
    Lib.Haar.xc (tf F c) a = fun U => F U * (if c = a then 1 else 0) :=
  funext fun U => by simp only [Lib.Haar.xc, tf, Lib.Haar.cmp_smul, Lib.Haar.cmp_basisAt]

theorem isSmooth_tf {F : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) (c : HS.VecIdx ι N) :
    ∀ a, HS.IsSmooth (Lib.Haar.xc (tf F c) a) := fun a => by
  rw [xc_tf]
  exact Lib.Haar.isSmooth_mul hF (Lib.Haar.isSmooth_const _)

theorem inner_vemb_tf (v : Ev ι N) (F : (ι → SU N) → ℝ) (c : HS.VecIdx ι N) (U : ι → SU N) :
    ⟪v, vemb (tf F c) U⟫ = v c * F U := by
  rw [PiLp.inner_apply, Finset.sum_eq_single c]
  · simp only [RCLike.inner_apply, conj_trivial, vemb_apply, tf, Lib.Haar.cmp_smul, Lib.Haar.cmp_basisAt, if_true,
      mul_one]
    exact mul_comm _ _
  · intro a _ hac
    simp only [RCLike.inner_apply, conj_trivial, vemb_apply, tf, Lib.Haar.cmp_smul, Lib.Haar.cmp_basisAt,
      if_neg (Ne.symm hac), mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ c) h

omit [DecidableEq ι] in
theorem memLp_comp_Lp {μ : Measure (ι → SU N)} (f : Lp (Ev ι N) 2 μ) (c : HS.VecIdx ι N) :
    MemLp (fun U => (f : (ι → SU N) → Ev ι N) U c) 2 μ :=
  (Lp.memLp f).of_le ((EuclideanSpace.proj (𝕜 := ℝ) c).continuous.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable f)) (Eventually.of_forall fun _ => PiLp.norm_apply_le _ c)

/-! ## The part orthogonal to the gradients -/

theorem orth_part {μ : Measure (ι → SU N)} [IsProbabilityMeasure μ] (hμ : HS.IsLaw μ)
    {y : Lp (Ev ι N) 2 μ} (hy : y ∈ (Dsub μ)ᗮ) {F : (ι → SU N) → ℝ} (hF : HS.IsSmooth F)
    (c : HS.VecIdx ι N) :
    ∫ U, F U * (⇑(y - (K μ).starProjection y) : (ι → SU N) → Ev ι N) U c ∂μ = 0 := by
  have hTs := isSmooth_tf hF c
  have hTc : Continuous (tf F c) := Lib.Haar.continuous_field hTs
  have hTm : MemLp (tf F c) 2 μ := Lib.Haar.memLp_of_continuous hTc μ 2
  set tL : Lp (Ev ι N) 2 μ := (memLp_vemb hTm).toLp (vemb (tf F c))
  set P : Lp (Ev ι N) 2 μ := (K μ).starProjection tL
  have hPK : P ∈ K μ := Submodule.starProjection_apply_mem _ _
  set Z := tf F c - vrec (P : (ι → SU N) → Ev ι N)
  have hZae : vemb Z =ᵐ[μ] ⇑(tL - P) := by
    filter_upwards [Lp.coeFn_sub tL P, MemLp.coeFn_toLp (memLp_vemb hTm)] with U h1 h2
    rw [vemb_sub, vemb_vrec, h1, Pi.sub_apply, h2]
  have hZae' : vrec ⇑(tL - P) =ᵐ[μ] Z := by
    filter_upwards [hZae] with U h
    rw [← vrec_vemb Z U]
    show ∑ j, (⇑(tL - P) : (ι → SU N) → Ev ι N) U j • _ = ∑ j, vemb Z U j • _
    rw [h]
  have hdiv : HS.IsDivergence μ Z 0 :=
    isDiv_congr hZae' (isDiv_orth (Submodule.sub_starProjection_mem_orthogonal tL))
  have hext : HS.IsExtDeriv Z (Lib.Haar.dX (tf F c) - 0) := Lib.Taylor.isExt_sub (Lib.Haar.isExtDeriv_dX hTs) (isExt_K hμ hPK)
  have hdXc : Continuous (Lib.Haar.dX (tf F c)) := continuous_pi fun a => continuous_pi fun b =>
    Lib.Haar.IsSmooth.continuous (Lib.Haar.isSmooth_dX hTs a b)
  have hZfd : HS.InFd μ Z := ⟨hTc.measurable.sub (measurable_vrec P),
    hTm.sub (memLp_vrec (Lp.memLp P)), ⟨0, hdiv⟩,
    ⟨_, hext, (Lib.Haar.memLp_of_continuous hdXc μ 2).sub MemLp.zero⟩⟩
  have hmem : tL - P ∈ Dsub μ := ⟨Z, hZfd, hZae.symm⟩
  have h0 : ⟪tL - P, y⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hmem hy
  have h1 : ⟪y - (K μ).starProjection y, tL⟫ = 0 := by
    rw [inner_sub_left, Submodule.inner_starProjection_left_eq_right, ← inner_sub_right,
      real_inner_comm, h0]
  rw [L2.inner_def] at h1
  rw [← h1]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_vemb hTm)] with U h
  rw [h, inner_vemb_tf]
  exact mul_comm _ _

/-! ## The part in the closure of the gradients -/

theorem div_tfw {μ : Measure (ι → SU N)} (d : Lib.Haar.LawData μ) {F F' : (ι → SU N) → ℝ}
    (hF : HS.IsSmooth F) (hF' : HS.IsSmooth F') (c : HS.VecIdx ι N) :
    ∫ U, HS.gradPair F' U (tf (fun V => F V / d.w V) c U) ∂μ =
      ∫ U, F' U * (Lib.Haar.divH (fun _ => 0) (tf F c) U / d.w U) ∂μ := by
  have hw : ∀ U, d.w U ≠ 0 := fun U => (d.ha.trans_le (d.hb U).1).ne'
  rw [d.integral_eq, d.integral_eq]
  have e1 : ∀ U, d.w U * HS.gradPair F' U (tf (fun V => F V / d.w V) c U) =
      Lib.Haar.rho (fun _ => (0 : ℝ)) U * HS.gradPair F' U (tf F c U) := fun U => by
    have : tf (fun V => F V / d.w V) c U = (1 / d.w U) • tf F c U := by
      simp only [tf, smul_smul]
      congr 1
      field_simp
    rw [this, Lib.Taylor.gradPair_smul, Lib.Haar.rho_zero, ← mul_assoc, mul_one_div_cancel (hw U), one_mul]
  have e2 : ∀ U, d.w U * (F' U * (Lib.Haar.divH (fun _ => 0) (tf F c) U / d.w U)) =
      Lib.Haar.rho (fun _ => (0 : ℝ)) U * (F' U * Lib.Haar.divH (fun _ => 0) (tf F c) U) := fun U => by
    rw [Lib.Haar.rho_zero, one_mul]
    field_simp [hw U]
  simp_rw [e1, e2]
  exact Lib.Haar.div_identity (Lib.Haar.isSmooth_const 0) (isSmooth_tf hF c) hF'

theorem K_part {μ : Measure (ι → SU N)} [IsProbabilityMeasure μ] (hμ : HS.IsLaw μ)
    (d : Lib.Haar.LawData μ) {y : Lp (Ev ι N) 2 μ} (hy : y ∈ (Dsub μ)ᗮ) {F : (ι → SU N) → ℝ}
    (hF : HS.IsSmooth F) (c : HS.VecIdx ι N) :
    ∫ U, F U * (⇑((K μ).starProjection y) : (ι → SU N) → Ev ι N) U c ∂HS.haar ι N = 0 := by
  have hw : ∀ U, 0 < d.w U := fun U => d.ha.trans_le (d.hb U).1
  set Fw : (ι → SU N) → ℝ := fun U => F U / d.w U
  obtain ⟨C, hC0, hC⟩ := Lib.Taylor.exists_norm_bound (Lib.Haar.IsSmooth.continuous hF)
  have hFw : ∀ U, ‖Fw U‖ ≤ C / d.a := fun U => by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hw U)]
    exact div_le_div₀ hC0 (by simpa [Real.norm_eq_abs] using hC U) d.ha (d.hb U).1
  have hFwm : Measurable Fw := (Lib.Haar.IsSmooth.continuous hF).measurable.div d.hw
  have hTm : MemLp (tf Fw c) 2 μ := by
    refine MemLp.of_bound (hFwm.smul_const (HS.basisAt c)).aestronglyMeasurable
      (C / d.a * ‖(HS.basisAt c : ι → Lie N)‖) (Eventually.of_forall fun U => ?_)
    simp only [tf, norm_smul]
    exact mul_le_mul_of_nonneg_right (hFw U) (norm_nonneg _)
  set sL : Lp (Ev ι N) 2 μ := (memLp_vemb hTm).toLp (vemb (tf Fw c))
  set P : Lp (Ev ι N) 2 μ := (K μ).starProjection sL
  have hPK : P ∈ K μ := Submodule.starProjection_apply_mem _ _
  set g : (ι → SU N) → ℝ := fun U => Lib.Haar.divH (fun _ => 0) (tf F c) U / d.w U
  have hgm : MemLp g 2 μ := by
    have hdc : Continuous (Lib.Haar.divH (fun _ => (0 : ℝ)) (tf F c)) :=
      Lib.Haar.IsSmooth.continuous (Lib.Haar.isSmooth_divH (Lib.Haar.isSmooth_const 0) (isSmooth_tf hF c))
    obtain ⟨D, hD0, hD⟩ := Lib.Taylor.exists_norm_bound hdc
    refine MemLp.of_bound (hdc.measurable.div d.hw).aestronglyMeasurable (D / d.a)
      (Eventually.of_forall fun U => ?_)
    simp only [g, Real.norm_eq_abs, abs_div, abs_of_pos (hw U)]
    exact div_le_div₀ hD0 (by simpa [Real.norm_eq_abs] using hD U) d.ha (d.hb U).1
  have hsL : vrec (sL : (ι → SU N) → Ev ι N) =ᵐ[μ] tf Fw c := by
    filter_upwards [MemLp.coeFn_toLp (memLp_vemb hTm)] with U h
    rw [← vrec_vemb (tf Fw c) U]
    show ∑ j, (sL : (ι → SU N) → Ev ι N) U j • _ = ∑ j, vemb (tf Fw c) U j • _
    rw [h]
  have hdiv : HS.IsDivergence μ (vrec (P : (ι → SU N) → Ev ι N)) g := by
    refine ⟨memLp_vrec (Lp.memLp P), hgm, fun F' hF' => ?_⟩
    rw [← inner_gradLp hF' P, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (gradLp_mem hF'), inner_gradLp hF' sL,
      ← div_tfw d hF hF' c]
    exact integral_congr_ae (by filter_upwards [hsL] with U h; rw [h])
  have hZfd : HS.InFd μ (vrec (P : (ι → SU N) → Ev ι N)) :=
    ⟨measurable_vrec P, memLp_vrec (Lp.memLp P), ⟨g, hdiv⟩, ⟨0, isExt_K hμ hPK, MemLp.zero⟩⟩
  have hmem : P ∈ Dsub μ :=
    ⟨_, hZfd, Eventually.of_forall fun U => (vemb_vrec _ U).symm⟩
  have h0 : ⟪P, y⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hmem hy
  have h1 : ⟪(K μ).starProjection y, sL⟫ = 0 := by
    rw [Submodule.inner_starProjection_left_eq_right, real_inner_comm, h0]
  rw [L2.inner_def] at h1
  rw [← h1, d.integral_eq]
  refine integral_congr_ae ?_
  filter_upwards [d.ae_iff.1 (MemLp.coeFn_toLp (memLp_vemb hTm))] with U h
  rw [h, inner_vemb_tf]
  simp only [Fw]
  field_simp [(hw U).ne']

/-! ## Conclusion -/

theorem orth_eq_bot {μ : Measure (ι → SU N)} [IsProbabilityMeasure μ] (hμ : HS.IsLaw μ) :
    (Dsub μ)ᗮ = ⊥ := by
  obtain ⟨d⟩ := Lib.Haar.IsLaw.data hμ
  refine (Submodule.eq_bot_iff _).2 fun y hy => ?_
  set Py := (K μ).starProjection y
  have h1 : ∀ c, (fun U => (⇑(y - Py) : (ι → SU N) → Ev ι N) U c) =ᵐ[μ] 0 := fun c =>
    Lib.Haar.ae_zero_of_smooth μ (memLp_comp_Lp _ c) fun F hF => orth_part hμ hy hF c
  have h2 : ∀ c, (fun U => (⇑Py : (ι → SU N) → Ev ι N) U c) =ᵐ[μ] 0 := fun c =>
    d.ae_iff.2 (Lib.Haar.ae_zero_of_smooth (HS.haar ι N) (d.memLp_haar (memLp_comp_Lp _ c))
      fun F hF => K_part hμ d hy hF c)
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [Lp.coeFn_sub y Py, ae_all_iff.2 h1, ae_all_iff.2 h2] with U hs e1 e2
  refine PiLp.ext fun c => ?_
  have f1 := e1 c
  have f2 := e2 c
  rw [hs] at f1
  simp only [Pi.sub_apply, PiLp.sub_apply, Pi.zero_apply] at f1 f2
  simp only [Pi.zero_apply, PiLp.zero_apply]
  linarith

/-- **Part (b)**. -/
theorem dense_part (N : ℕ) : _root_.YMFlow.M2.HSForm.Dense N := by
  intro ι _ _ μ hμ X hX δ hδ
  haveI := hμ.1
  have htop : (Dsub μ).topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.2 (orth_eq_bot hμ)
  set xL : Lp (Ev ι N) 2 μ := (memLp_vemb hX).toLp (vemb X)
  have hx : xL ∈ closure (Dsub μ : Set (Lp (Ev ι N) 2 μ)) := by
    rw [← Submodule.topologicalClosure_coe, htop]
    trivial
  obtain ⟨b, ⟨Z, hZ, hbZ⟩, hdist⟩ := Metric.mem_closure_iff.1 hx δ hδ
  refine ⟨Z, hZ, ?_⟩
  have hle : eLpNorm (X - Z) 2 μ ≤ eLpNorm (⇑(xL - b)) 2 μ := eLpNorm_mono_ae (by
    filter_upwards [Lp.coeFn_sub xL b, MemLp.coeFn_toLp (memLp_vemb hX), hbZ] with U h1 h2 h3
    calc ‖(X - Z) U‖ ≤ ‖vemb (X - Z) U‖ := norm_le_vemb _ U
      _ = ‖(⇑(xL - b) : (ι → SU N) → Ev ι N) U‖ := by rw [h1, Pi.sub_apply, h2, h3, vemb_sub])
  have he : eLpNorm (⇑(xL - b)) 2 μ = ENNReal.ofReal ‖xL - b‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  rw [dist_eq_norm] at hdist
  calc eLpNorm (X - Z) 2 μ ≤ _ := hle
    _ = ENNReal.ofReal ‖xL - b‖ := he
    _ < ENNReal.ofReal δ := (ENNReal.ofReal_lt_ofReal_iff hδ).2 hdist

end YMFlow.M2.Proofs.HSForm
