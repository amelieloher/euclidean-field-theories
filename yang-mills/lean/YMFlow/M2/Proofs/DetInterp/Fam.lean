module

public import YMFlow.M2.Proofs.DetInterp.Lim

/-!
# x.detinterp, helper: the derivative of `f(𝒪_θ)` for a family `𝒪_θ` (11:137, 11:352-358)

For a differentiable family of covariant `t`-kernels with positive definite symbols on `[a,b]`, one circle in the
right half plane serves all `θ` (`spec_unif`), and the slope engine of l.covariant (`Fam.slope_tendsto`) gives the
derivative of every entry of `f(𝒪_θ)`, `(2πi)⁻¹∮ f R 𝒪' R`, with kernel bounds uniform in `θ`.
-/

@[expose] public section

noncomputable section

open YMFlow YMFlow.Lib.Misc Complex Set Filter Topology Metric
open scoped ComplexOrder

namespace YMFlow.M2.Proofs.DetInterp

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `(2πi)⁻¹∮ h(z) L(z) dz`, entry by entry. -/
def cint (h : ℂ → ℂ) (L : ℂ → TKernelC ι ι) (c : ℂ) (R : ℝ) : TKernelC ι ι :=
  fun n y y' i j => (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(c, R), h z * L z n y y' i j

omit [Fintype ι] [DecidableEq ι] in
theorem kbqt_cint {h : ℂ → ℂ} {L : ℂ → TKernelC ι ι} {c : ℂ} {R c1 C1 Hf : ℝ} {p : ℕ} (hR : 0 ≤ R)
    (hH : 0 ≤ Hf) (hL : ∀ z ∈ sphere c R, KBqt c1 C1 p (L z))
    (hh : ∀ z ∈ sphere c R, ‖h z‖ ≤ Hf) : KBqt c1 (R * (Hf * C1)) p (cint h L c R) := by
  intro n y y' i j
  set B := C1 * (1 + (pdist y 0 : ℝ)) ^ p * Real.exp (-(c1 * pdist y y'))
  have hb := circleIntegral.norm_integral_le_of_norm_le_const (c := c) (R := R) (C := Hf * B) hR
    (f := fun z => h z * L z n y y' i j)
    (fun z hz => by rw [norm_mul]; exact mul_le_mul (hh z hz) (hL z hz n y y' i j) (norm_nonneg _) hH)
  have e : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_I, mul_one, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      Complex.norm_two]
  have hpi : 0 < 2 * Real.pi := by positivity
  simp only [cint]
  rw [norm_mul, e]
  calc (2 * Real.pi)⁻¹ * ‖∮ z in C(c, R), h z * L z n y y' i j‖ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * R * (Hf * B)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = R * (Hf * C1) * (1 + (pdist y 0 : ℝ)) ^ p * Real.exp (-(c1 * pdist y y')) := by
        field_simp; ring

omit [Fintype ι] [DecidableEq ι] in
theorem row_bound {O : TKernel ι ι} {c C : ℝ} {p : ℕ} (h : KBqt c C p O.toC) (w : Pt ℤ) (i j : ι) :
    ‖O.toC 0 0 w i j‖ ≤ C * Real.exp (-(c * pdist w 0)) := by
  have := h 0 0 w i j
  rwa [YMFlow.Lib.LatticeSym.pdist_self', Nat.cast_zero, add_zero, one_pow, mul_one,
    YMFlow.Lib.LatticeSym.pdist_comm'] at this

/-- The derivative `(2πi)⁻¹∮ f R 𝒪' R` of `f(𝒪_θ)`. -/
def holoD (f : ℂ → ℂ) (O O' : TKernel ι ι) (c : ℂ) (R : ℝ) : TKernelC ι ι :=
  cint f (fun z => M2.cmul (res O.toC z) (M2.cmul O'.toC (res O.toC z))) c R

variable [Nonempty ι] {adE : Matrix ι ι ℝ} {O O' : ℝ → TKernel ι ι} {a b : ℝ}

/-- **The derivative of `f(𝒪_θ)`** on `[a,b]`, with uniform kernel bounds. -/
theorem holo_family (hab : a ≤ b) (hF : M2.IsCovDiffFamily adE adE O O' (Icc a b))
    (hpd : ∀ s ∈ Icc a b, ∀ Oz, (O s).IsCovariantWith adE adE Oz → ∀ k, (tSymbol Oz 0 k).PosDef)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {z | 0 < z.re}) :
    ∃ (c0 : ℂ) (R0 m M : ℝ) (P : ℕ), 0 < m ∧ 0 ≤ M ∧
      (∀ θ ∈ Icc a b, ∀ n y y' i j, HasDerivWithinAt (fun s => (O s).holoC f n y y' i j)
        (holoD f (O θ) (O' θ) c0 R0 n y y' i j) (Icc a b) θ) ∧
      (∀ θ ∈ Icc a b, KBqt m M P ((O θ).holoC f) ∧ KBqt m M P (holoD f (O θ) (O' θ) c0 R0)) := by
  obtain ⟨Oz, Oz', c, C, hc, hcov, hb, hd⟩ := hF
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hC : 0 ≤ C := by
    have i := Classical.arbitrary ι
    exact (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 ((abs_nonneg _).trans (hb a ha 0 0 i i).1)
  have kq : ∀ s ∈ Icc a b, KBqt (c / 2) (cst adE c C) 2 (O s).toC := fun s hs =>
    kbqt_real (hcov s hs).1 hc hC fun z n i j => (hb s hs z n i j).1
  have kq' : ∀ s ∈ Icc a b, KBqt (c / 2) (cst adE c C) 2 (O' s).toC := fun s hs =>
    kbqt_real (hcov s hs).2 hc hC fun z n i j => (hb s hs z n i j).2
  have hcst := cst_nonneg adE hc hC
  obtain ⟨L, H, hL, hLH, hLH'⟩ := spec_unif (O := O) (J := Icc a b) isCompact_Icc (half_pos hc) hcst
    (fun s hs w i j => row_bound (kq s hs) w i j)
    (fun w i j => continuous_ofReal.comp_continuousOn fun s hs => (hd s hs 0 0 w i j).continuousWithinAt)
    (fun s hs => pd_msym (hcov s hs).1 (hpd s hs _ (hcov s hs).1))
  have hA := around_LH hL hLH
  set c0 : ℂ := (((L / 2 + 2 * H) / 2 : ℝ) : ℂ)
  set R0 : ℝ := (2 * H - L / 2) / 2
  have hgood : ∀ s ∈ Icc a b, ∀ z ∈ goodR L H, Good (O s).toC z := fun s hs z hz =>
    good_goodR (hcov s hs).1 (hpd s hs _ (hcov s hs).1) z (goodR_mono (hLH' s hs).1 (hLH' s hs).2 hz)
  have heq : ∀ s ∈ Icc a b, (O s).holoC f = holoQ (O s).toC f c0 R0 := fun s hs =>
    (holoC_indep (hcov s hs).1 (hpd s hs _ (hcov s hs).1) hf (hA.mono (hLH' s hs).1 (hLH' s hs).2)
      (around0 (hcov s hs).1 (hpd s hs _ (hcov s hs).1))).symm
  have hfc : ContinuousOn f (sphere c0 R0) :=
    hf.continuousOn.mono fun z hz => (mem_goodR.1 (hA.sphere_sub hz)).1
  have F := fun θ (hθ : θ ∈ Icc a b) => fam_of (L := L) (H := H) hθ hc hC hcov hb hd hgood
  obtain ⟨c1, C1, p1, hc1, hC1, hR1⟩ := (F a ha).resB hA.sphere_sub
  obtain ⟨Hf, hHf0, hHf⟩ := exists_bound_sphere hfc
  -- common constants for the resolvents and `𝒪'`
  set m := min c1 (c / 2)
  set M := max C1 (cst adE c C)
  have hm : 0 < m := lt_min hc1 (half_pos hc)
  have hM : 0 ≤ M := le_max_of_le_left hC1
  have rB : ∀ s ∈ Icc a b, ∀ z ∈ sphere c0 R0, KBqt m M (p1 + 2) (res (O s).toC z) := fun s hs z hz =>
    (hR1 s hs z hz).mono hC1 (min_le_left _ _) (le_max_left _ _) (Nat.le_add_right _ _)
  have qB : ∀ s ∈ Icc a b, KBqt m M (p1 + 2) (O' s).toC := fun s hs =>
    (kq' s hs).mono hcst (min_le_right _ _) (le_max_right _ _) (Nat.le_add_left _ _)
  set C2 := 3 * compC (Fintype.card ι) m M M (p1 + 2)
  have hC2 : 0 ≤ C2 := by have := compC_nonneg (Fintype.card ι) m (p1 + 2) hM hM; positivity
  have iB : ∀ s ∈ Icc a b, ∀ z ∈ sphere c0 R0,
      KBqt (m / 2) C2 (p1 + 2 + (p1 + 2)) (M2.cmul (O' s).toC (res (O s).toC z)) := fun s hs z hz =>
    KBqt.cmul hm hM hM (qB s hs) (rB s hs z hz)
  set C3 := 3 * compC (Fintype.card ι) (m / 2) (max M C2) (max M C2) (p1 + 2 + (p1 + 2))
  have hM2 : 0 ≤ max M C2 := le_max_of_le_left hM
  have hC3 : 0 ≤ C3 := by
    have := compC_nonneg (Fintype.card ι) (m / 2) (p1 + 2 + (p1 + 2)) hM2 hM2; positivity
  have dB : ∀ s ∈ Icc a b, ∀ z ∈ sphere c0 R0, KBqt (m / 2 / 2) C3 (p1 + 2 + (p1 + 2) + (p1 + 2 + (p1 + 2)))
      (M2.cmul (res (O s).toC z) (M2.cmul (O' s).toC (res (O s).toC z))) := fun s hs z hz =>
    KBqt.cmul (half_pos hm) hM2 hM2 ((rB s hs z hz).mono hM (by linarith) (le_max_left _ _) (Nat.le_add_right _ _))
      ((iB s hs z hz).mono hC2 le_rfl (le_max_right _ _) le_rfl)
  have hR0 : 0 ≤ R0 := hA.1
  refine ⟨c0, R0, m / 2 / 2, max (R0 * (Hf * M)) (R0 * (Hf * C3)),
    p1 + 2 + (p1 + 2) + (p1 + 2 + (p1 + 2)), by positivity, le_max_of_le_left (by positivity),
    fun θ hθ n y y' i j => ?_, fun θ hθ => ⟨?_, ?_⟩⟩
  · rw [hasDerivWithinAt_iff_tendsto_slope]
    refine ((F θ hθ).slope_tendsto hR0 hA.sphere_sub hfc n y y' i j).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [slope_def_module, heq s hs.1, heq θ hθ, Complex.real_smul, ofReal_inv]
  · rw [heq θ hθ]
    exact (kbqt_cint hR0 hHf0 (fun z hz => (rB θ hθ z hz)) hHf).mono (by positivity) (by linarith)
      (le_max_left _ _) (by omega)
  · exact ((kbqt_cint hR0 hHf0 (dB θ hθ) hHf).mono (by positivity) le_rfl (le_max_right _ _) le_rfl)

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem kbqt_re {K : TKernelC ι ι} {c C : ℝ} {p : ℕ} (h : KBqt c C p K) : KBqt c C p K.re.toC := by
  intro n y y' i j
  refine le_trans ?_ (h n y y' i j)
  simp only [TKernel.toC, KernelM.toC, TKernelC.re, Matrix.map_apply, norm_real, Real.norm_eq_abs]
  exact Complex.abs_re_le_norm _

omit [DecidableEq ι] [Nonempty ι] in
theorem coef_bound {P : TKernel ι ι} {c C : ℝ} {p : ℕ} (hc : 0 < c) (hC : 0 ≤ C) (h : KBqt c C p P.toC)
    (z : Pt ℤ) (n : Fin 3) (i j : ι) :
    |cre (kz0 (cC adE) P.toC z n) i j| ≤
      (1 + mb (cC adE)) ^ 2 * C * YMFlow.Lib.Series.powA 4 c * Real.exp (-(c / 2 * pdist z 0)) :=
  (abs_cre_le _ i j).trans (kz0_bound hc hC h z n i j)

omit [DecidableEq ι] [Nonempty ι] in
/-- The entrywise derivative of a family of covariant `t`-kernels with a kernel bound is covariant. -/
theorem deriv_cov {P : ℝ → TKernel ι ι} {θ : ℝ} {D : TKernel ι ι}
    (hP : ∀ᶠ s in 𝓝 θ, ∃ Pz, (P s).IsCovariantWith adE adE Pz)
    (hder : ∀ n y y' i j, HasDerivAt (fun s => P s n y y' i j) (D n y y' i j) θ)
    {c C : ℝ} {p : ℕ} (hc : 0 < c) (hC : 0 ≤ C) (hb : KBqt c C p D.toC) :
    D.IsCovariantWith adE adE (fun z n => cre (kz0 (cC adE) D.toC z n)) := by
  obtain ⟨Qz, hQz⟩ := hP.self_of_nhds
  refine cov_limit (l := 𝓝[≠] θ) (K := fun s => (s - θ)⁻¹ • (P s - P θ))
    (Kz := fun s z n => cre (kz0 (cC adE) ((s - θ)⁻¹ • (P s - P θ)).toC z n)) ?_ (fun n y y' i j => ?_) hc hC hb
  · filter_upwards [nhdsWithin_le_nhds hP] with s hs
    obtain ⟨Pz, hPz⟩ := hs
    exact cov_kz0 (cov_smul _ (cov_sub hPz hQz))
  · refine (hasDerivAt_iff_tendsto_slope.1 (hder n y y' i j)).congr fun s => ?_
    simp only [slope_def_field, Pi.smul_apply, Pi.sub_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring

/-- **`θ ↦ Re f(𝒪_θ)` is a differentiable family** on `[a',b'] ⊂ (a,b)`, with the derivative `tkDeriv` and the
coefficients read on the row `y = 0`; every entry is differentiable at every `θ ∈ [a',b']`. -/
theorem holo_re_family (hab : a ≤ b) (hF : M2.IsCovDiffFamily adE adE O O' (Icc a b))
    (hpd : ∀ s ∈ Icc a b, ∀ Oz, (O s).IsCovariantWith adE adE Oz → ∀ k, (tSymbol Oz 0 k).PosDef)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {z | 0 < z.re}) {a' b' : ℝ} (ha : a < a') (hb : b' < b) :
    M2.IsCovDiffFamily adE adE (fun s => ((O s).holoC f).re) (M2.tkDeriv fun s => ((O s).holoC f).re)
      (Icc a' b') ∧
    ∀ θ ∈ Icc a' b', ∀ n y y' i j, DifferentiableAt ℝ (fun s => ((O s).holoC f).re n y y' i j) θ := by
  have hF' := hF
  obtain ⟨Oz, Oz', c, C, hc, hcov, -, -⟩ := hF'
  obtain ⟨c0, R0, m, M, P, hm, hM, hD, hK⟩ := holo_family hab hF hpd hf
  set Pf := fun s => ((O s).holoC f).re
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha.le hb.le
  have hnhds : ∀ θ ∈ Icc a' b', Icc a b ∈ 𝓝 θ := fun θ hθ =>
    Icc_mem_nhds (by linarith [hθ.1]) (by linarith [hθ.2])
  have hder : ∀ θ ∈ Icc a' b', ∀ n y y' i j,
      HasDerivAt (fun s => Pf s n y y' i j) ((holoD f (O θ) (O' θ) c0 R0 n y y' i j).re) θ :=
    fun θ hθ n y y' i j =>
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ ((hD θ (hsub hθ) n y y' i j).hasDerivAt (hnhds θ hθ)))
  have htk : ∀ θ ∈ Icc a' b', M2.tkDeriv Pf θ = (holoD f (O θ) (O' θ) c0 R0).re := fun θ hθ => by
    funext n y y'; ext i j; exact (hder θ hθ n y y' i j).deriv
  have hPcov : ∀ s ∈ Icc a b, ∃ Pz, (Pf s).IsCovariantWith adE adE Pz := fun s hs =>
    ⟨_, cov_re (holoC_isCovC (hcov s hs).1 (hpd s hs _ (hcov s hs).1) hf)⟩
  have hPc : ∀ θ ∈ Icc a' b', (Pf θ).IsCovariantWith adE adE (fun z n => cre (kz0 (cC adE) (Pf θ).toC z n)) :=
    fun θ hθ => cov_kz0 (hPcov θ (hsub hθ)).choose_spec
  have hDc : ∀ θ ∈ Icc a' b', (M2.tkDeriv Pf θ).IsCovariantWith adE adE
      (fun z n => cre (kz0 (cC adE) (M2.tkDeriv Pf θ).toC z n)) := fun θ hθ =>
    deriv_cov (Eventually.mono (hnhds θ hθ) hPcov) (fun n y y' i j => by
      rw [htk θ hθ]; exact hder θ hθ n y y' i j) hm hM (by rw [htk θ hθ]; exact kbqt_re (hK θ (hsub hθ)).2)
  refine ⟨⟨fun θ z n => cre (kz0 (cC adE) (Pf θ).toC z n),
    fun θ z n => cre (kz0 (cC adE) (M2.tkDeriv Pf θ).toC z n), m / 2,
    (1 + mb (cC adE)) ^ 2 * M * YMFlow.Lib.Series.powA 4 m, half_pos hm,
    fun θ hθ => ⟨hPc θ hθ, hDc θ hθ⟩, fun θ hθ z n i j => ⟨?_, ?_⟩,
    fun θ hθ n y y' i j => ?_⟩, fun θ hθ n y y' i j => (hder θ hθ n y y' i j).differentiableAt⟩
  · exact coef_bound hm hM (kbqt_re (hK θ (hsub hθ)).1) z n i j
  · have h := coef_bound (adE := adE) hm hM (kbqt_re (hK θ (hsub hθ)).2) z n i j
    rw [← htk θ hθ] at h
    exact h
  · have h := (hder θ hθ n y y' i j).hasDerivWithinAt (s := Icc a' b')
    have e : M2.tkDeriv Pf θ n y y' i j = (holoD f (O θ) (O' θ) c0 R0 n y y' i j).re := by rw [htk θ hθ]; rfl
    exact e ▸ h

end YMFlow.M2.Proofs.DetInterp
