module

public import Phi44Eps.Proofs.S17.Upper.Masses
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S17.Upper.StaticConvolution
import Phi44Eps.Proofs.S17.Upper.StaticError
import Phi44Eps.Proofs.S17.Upper.KernelMass

/-!
# The second and the third static term at long lengths

The terms `K_{r'} 𝒳_s K_R^{1/2} u` and `(1 - K_{r'}) G_s K_R^{1/2} u` of e.junc.static3 (paper, lines 7459–7476). Both are fixed convolutions of `u`, so they are bounded by the masses of
their kernels with e.junc.conv.
-/

public section

open MeasureTheory Finset
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Upper

open MobilityBounds

variable {K : GoodTorusConstants} {c C₁ C₂ E Rmax : ℝ} {J : JunctionConstants} {M : ObsModel}

/-- `|u|_*² ≤ Λ |u|²` for `u` supported in the ball of radius `R`. -/
theorem CellInputs.star_le (I : CellInputs K c C₁ C₂ E J M Rmax) {R : ℝ} (hR : 0 < R) (u : M.Fld) (x₀ : TorusSite M.N) (hsupp : ∀ x, u x ≠ 0 → torusNorm (x - x₀) ≤ R) :
    starNormSq (c / 8) R x₀ u ≤ J.Λ * sqNorm u := by
  refine (star_support (by linarith only [I.c_pos]) hR u x₀ hsupp).trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun x _ => sq_nonneg _))
  rw [show 2 * (c / 8) = c / 4 by ring]
  exact I.exp_le

/-- A fixed convolution of `u` with a kernel of the mass at most `m` contributes at most `Λ³ m² |u|²`. -/
theorem fixed_convolution_le (I : CellInputs K c C₁ C₂ E J M Rmax) {R s m : ℝ} (hs : 4 * M.s₀ ≤ s) (hsR : s ≤ R) (hR : R ≤ Rmax) (h u : M.Fld) (hu : 0 ≤ u) (x₀ : TorusSite M.N)
    (hsize : M.size R x₀ h ≤ J.Λ) (hsupp : ∀ x, u x ≠ 0 → torusNorm (x - x₀) ≤ R) {A : M.Mat} (hA : IsConv A) (hm : mass (c / (2 * R)) (fun x y => |A x y|) ≤ m) :
    M.weightedSq R h x₀ s (fun _ => A *ᵥ u) ≤ .ofReal (J.Λ ^ 3 * m ^ 2 * sqNorm u) := by
  have hs₀ := I.two_le
  have hΛ0 := I.Λ_pos
  have hs0 : 0 < s := by linarith only [hs₀, hs]
  have h1 := weighted_abs_convolution hs0.le h u hu x₀ hA (fun ker hk v => I.conv_const R s h x₀ ker hs hsR hR hsize hk v)
  have h2 : kernelNorm c R (fun x => |A x 0|) ≤ m := (kernelNorm_eq_mass c R (fun x y => |A x y|)).trans_le hm
  have h3 : 0 ≤ kernelNorm c R (fun x => |A x 0|) := sum_nonneg fun x _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have h4 := I.star_le (hs0.trans_le hsR) u x₀ hsupp
  have h5 : 0 ≤ starNormSq (c / 8) R x₀ u := sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  calc _ ≤ J.Λ * J.Λ * m ^ 2 * (J.Λ * sqNorm u) := by gcongr
    _ = _ := by ring

private theorem rate_le {R t : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 8) (ht0 : 0 < t) (ht : t ≤ R) : 0 ≤ c / (2 * R) ∧ c / (2 * R) * t ≤ 1 ∧ c / (2 * R) ≤ 8 * c / t := by
  have hR := ht0.trans_le ht
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left ht hc.le, hc', hR]
  · rw [div_le_div_iff₀ (by positivity) ht0]
    nlinarith only [mul_le_mul_of_nonneg_left ht hc.le, mul_pos hc hR]

theorem mass_abs_nonneg (a : ℝ) (A : M.Mat) : 0 ≤ mass a (fun x y => |A x y|) := mass_nonneg a fun _ => abs_nonneg _

/-- **The third term of e.junc.static3** (line 7473). -/
theorem defect_term (I : CellInputs K c C₁ C₂ E J M Rmax) {R s r : ℝ} (hs : 4 * M.s₀ ≤ s) (hsR : s ≤ R) (hR : R ≤ Rmax) (hr : 2 ≤ r) (hrR : r ≤ R)
    (h u : M.Fld) (hu : 0 ≤ u) (x₀ : TorusSite M.N) (hsize : M.size R x₀ h ≤ J.Λ) (hsupp : ∀ x, u x ≠ 0 → torusNorm (x - x₀) ≤ R) :
    M.weightedSq R h x₀ s (fun _ => M.smooth s *ᵥ (((1 - M.smooth r * M.smooth r) * M.cov (.ofReal s)) *ᵥ (M.smooth R *ᵥ u))) ≤
      .ofReal (J.Λ ^ 9 * ((r / R) ^ 2) ^ 2 * (R ^ (2 * M.α) * sqNorm u)) := by
  have hs₀ := I.two_le
  have hΛ0 := I.Λ_pos
  have hs2 : 2 ≤ s := by linarith only [hs₀, hs]
  have hs0 : 0 < s := by linarith only [hs2]
  have hR0 := hs0.trans_le hsR
  have hα := I.alpha_bounds
  obtain ⟨a1, a2, a3⟩ := rate_le I.c_pos I.c_le hs0 hsR
  let P : M.Mat := (1 - M.smooth r * M.smooth r) * M.smooth R
  have cK := isConv_smooth (M := M) s
  have cG := isConv_cov M (.ofReal s)
  have cP : IsConv P := (IsConv.one.sub ((isConv_smooth r).mul (isConv_smooth r))).mul (isConv_smooth R)
  have e : (fun _ : M.Fld => M.smooth s *ᵥ (((1 - M.smooth r * M.smooth r) * M.cov (.ofReal s)) *ᵥ (M.smooth R *ᵥ u))) = fun _ => (M.smooth s * M.cov (.ofReal s) * P) *ᵥ u := by
    funext _
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    have hcomm := (IsConv.one.sub ((isConv_smooth (M := M) r).mul (isConv_smooth r))).commute cG
    dsimp only [P]
    rw [hcomm.eq]
    simp only [Matrix.mul_assoc]
  have hm : mass (c / (2 * R)) (fun x y => |(M.smooth s * M.cov (.ofReal s) * P) x y|) ≤ J.Λ * (J.Λ * s ^ M.α) * (J.Λ * (r / R) ^ 2) := by
    have b1 := mass_abs_mul (cK.mul cG) cP a1
    have b2 := mass_abs_mul cK cG a1
    have b3 : mass (c / (2 * R)) (fun x y => |M.smooth s x y|) ≤ J.Λ := (mass_abs_of_nonneg _ fun x => smooth_entry_nonneg s x 0).trans_le (I.mass_smooth hs2 a1 a2)
    have b4 : mass (c / (2 * R)) (fun x y => |M.cov (.ofReal s) x y|) ≤ J.Λ * s ^ M.α :=
      (mass_abs_of_nonneg _ (I.cov_nonneg s (by linarith only [hs₀, hs]) (hsR.trans hR))).trans_le (I.mass_cov (by linarith only [hs₀, hs]) (hsR.trans hR) a3)
    have b5 := I.defect R r (hs2.trans hsR) (by linarith only [hr]) hrR
    refine b1.trans (mul_le_mul (b2.trans (mul_le_mul b3 b4 (mass_abs_nonneg _ _) hΛ0.le)) b5 (mass_abs_nonneg _ _) (by positivity))
  rw [e]
  refine (fixed_convolution_le I hs hsR hR h u hu x₀ hsize hsupp ((cK.mul cG).mul cP) hm).trans (ENNReal.ofReal_le_ofReal ?_)
  have hu0 : 0 ≤ sqNorm u := sum_nonneg fun x _ => sq_nonneg _
  have h1 : (s ^ M.α) ^ 2 ≤ R ^ (2 * M.α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le, mul_comm M.α]
    exact Real.rpow_le_rpow hs0.le hsR (by push_cast; linarith only [hα.1])
  calc _ = J.Λ ^ 9 * ((r / R) ^ 2) ^ 2 * sqNorm u * (s ^ M.α) ^ 2 := by ring
    _ ≤ J.Λ ^ 9 * ((r / R) ^ 2) ^ 2 * sqNorm u * R ^ (2 * M.α) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

/-- The entries of `𝒳_s K_R^{1/2}` (line 7467). -/
theorem error_entry (I : CellInputs K c C₁ C₂ E J M Rmax) {R s : ℝ} (hs : 4 * M.s₀ ≤ s) (hsR : s ≤ R) (hR : R ≤ Rmax) (x : TorusSite M.N) :
    |((M.cov (.ofReal s) * (1 + M.window s (.ofReal R) * M.cov (.ofReal R)) - M.cov (.ofReal R)) * M.smooth R) x 0| ≤ J.Λ ^ 5 * J.gbar * (R / s) * R ^ (M.α - 3) := by
  obtain ⟨Rs, εs, hset⟩ := I.setting
  have hs₀ := I.two_le
  have hΛ := I.one_le
  have hΛ0 := I.Λ_pos
  have hs0 : 0 < s := by linarith only [hs₀, hs]
  have hR0 := hs0.trans_le hsR
  have hg := hset.gbar_pos
  have hz : M.size R x 0 = 1 := by simp [ObsModel.size, obsSize]
  have hm : ∀ m ∈ ({8, 17, 18} : Finset ℕ), m ≤ 18 → Integrable (fun k => M.size s x k ^ m) (M.obsLaw s (.ofReal R) 0) ∧ ∫ k, M.size s x k ^ m ∂M.obsLaw s (.ofReal R) 0 ≤ J.Λ ^ 2 := by
    intro m hm hm18
    obtain ⟨b1, b2⟩ := I.size m hm R s 0 x hs hsR hR
    refine ⟨b1, b2.trans ?_⟩
    rw [hz, pow_two]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ I.Λ_ge) hΛ0.le
    calc ((1 : ℝ) + 1) ^ m = 2 ^ m := by norm_num
      _ ≤ 2 ^ 60 := pow_le_pow_right₀ (by norm_num) (hm18.trans (by norm_num))
  obtain ⟨c1, c2⟩ := hm 8 (by simp) (by norm_num)
  obtain ⟨d1, d2⟩ := hm 18 (by simp) (by norm_num)
  have hheat : ∀ z, |M.smooth R z 0| ≤ J.Λ * R ^ (-3 : ℝ) := fun z => by
    rw [abs_of_nonneg (smooth_entry_nonneg R z 0)]
    exact I.heat R (by linarith only [hs₀, hs, hsR]) hR z
  have H := static_entry_bound hset I.adm (show M.s₀ < s by linarith only [hs₀, hs]) hsR hR x 0 (H := J.Λ) (V := J.Λ ^ 2) (A := J.Λ ^ 2) (B := J.Λ ^ 2) hΛ0.le (by positivity) (by positivity) (by positivity)
    hheat (I.variance R 0 (hs.trans hsR) hR) c1 c2 d1 d2
  refine H.trans ?_
  have e1 : √(J.Λ ^ 2 * J.Λ ^ 2) = J.Λ ^ 2 := by rw [← pow_two, Real.sqrt_sq (by positivity)]
  have e2 : K.Ck 0 * J.Λ * J.Λ ^ 2 + K.Ck 1 * √(J.Λ ^ 2 * J.Λ ^ 2) ≤ J.Λ ^ 5 := by
    rw [e1]
    have f1 := I.Ck_le 0 (by simp)
    have f2 := I.Ck_le 1 (by simp)
    have f3 : 2 ≤ J.Λ := le_trans (by norm_num) I.Λ_ge
    have f4 : J.Λ ^ 3 ≤ J.Λ ^ 4 := pow_le_pow_right₀ hΛ (by norm_num)
    calc _ ≤ J.Λ * J.Λ * J.Λ ^ 2 + J.Λ * J.Λ ^ 2 := by gcongr
      _ = J.Λ ^ 4 + J.Λ ^ 3 := by ring
      _ ≤ 2 * J.Λ ^ 4 := by linarith only [f4]
      _ ≤ J.Λ * J.Λ ^ 4 := by gcongr
      _ = _ := by ring
  have e3 : 0 ≤ R / s := by positivity
  gcongr

/-- **The second term of e.junc.static3** (line 7469). -/
theorem covariance_term (I : CellInputs K c C₁ C₂ E J M Rmax) {R s r : ℝ} (hs : 4 * M.s₀ ≤ s) (hsR : s ≤ R) (hR : R ≤ Rmax) (hr : 2 ≤ r) (hrR : r ≤ R)
    (h u : M.Fld) (hu : 0 ≤ u) (x₀ : TorusSite M.N) (hsize : M.size R x₀ h ≤ J.Λ) (hsupp : ∀ x, u x ≠ 0 → torusNorm (x - x₀) ≤ R) :
    M.weightedSq R h x₀ s (fun _ => M.smooth s *ᵥ (((M.smooth r * M.smooth r) *
        (M.cov (.ofReal s) * (1 + M.window s (.ofReal R) * M.cov (.ofReal R)) - M.cov (.ofReal R))) *ᵥ (M.smooth R *ᵥ u))) ≤
      .ofReal (J.Λ ^ 20 * (J.gbar * (R / s)) * (R ^ (2 * M.α) * sqNorm u)) := by
  obtain ⟨Rs, εs, hset⟩ := I.setting
  have hs₀ := I.two_le
  have hΛ := I.one_le
  have hΛ0 := I.Λ_pos
  have hs2 : 2 ≤ s := by linarith only [hs₀, hs]
  have hs0 : 0 < s := by linarith only [hs2]
  have hR0 := hs0.trans_le hsR
  have hc := I.c_pos
  have hc' := I.c_le
  have hg := hset.gbar_pos
  obtain ⟨a1, a2, a3⟩ := rate_le hc hc' hs0 hsR
  have hr0 : 0 < r := by linarith only [hr]
  let X : M.Mat := M.cov (.ofReal s) * (1 + M.window s (.ofReal R) * M.cov (.ofReal R)) - M.cov (.ofReal R)
  have cK (t : ℝ) := isConv_smooth (M := M) t
  have cX : IsConv X := ((isConv_cov M _).mul (IsConv.one.add ((isConv_window M _ _).mul (isConv_cov M _)))).sub (isConv_cov M _)
  let Y : M.Mat := X * M.smooth R
  have cY : IsConv Y := cX.mul (cK R)
  let U := J.Λ ^ 5 * J.gbar * (R / s) * R ^ (M.α - 3)
  have hU : 0 ≤ U := by positivity
  -- the mass at the rate `2c/R`
  have hb : 0 ≤ 2 * c / R := by positivity
  have hbR : 2 * c / R * R ≤ 1 := by rw [div_mul_cancel₀ _ hR0.ne']; linarith only [hc']
  have hs₀s : M.s₀ ≤ s := by linarith only [hs₀, hs]
  have hV : mass (2 * c / R) (fun x y => |Y x y|) ≤ (2 * J.Λ ^ 2 + J.Λ ^ 4) * R ^ M.α := by
    refine covariance_error_mass I.adm hs0 hsR hb hΛ ?_ ?_ ?_ ?_
    · refine (mass_abs_of_nonneg _ (I.cov_nonneg s hs₀s (hsR.trans hR))).trans_le (I.mass_cov hs₀s (hsR.trans hR) ?_)
      rw [div_le_div_iff₀ hR0 hs0]
      nlinarith only [mul_le_mul_of_nonneg_left hsR hc.le, mul_pos hc hR0]
    · refine (mass_abs_of_nonneg _ (I.cov_nonneg R (hs₀s.trans hsR) hR)).trans_le (I.mass_cov (hs₀s.trans hsR) hR ?_)
      exact (div_le_div_iff_of_pos_right hR0).2 (by linarith only [hc])
    · exact (mass_abs_of_nonneg _ fun x => window_entry_nonneg I.adm hs0 hsR x 0).trans_le (I.window s R _ (by linarith only [hs2]) hsR hb hbR)
    · exact (mass_abs_of_nonneg _ fun x => smooth_entry_nonneg R x 0).trans_le (I.mass_smooth (hs2.trans hsR) hb hbR)
  have hN := covariance_error_kernel hc (by linarith only [hc']) (by linarith only [hs2, hsR]) hU Y (fun x => error_entry I hs hsR hR x) hV
  have hN0 : 0 ≤ mass (c / (2 * R)) (fun x y => |Y x y|) := mass_abs_nonneg _ _
  rw [kernelNorm_eq_mass c R (fun x y => |Y x y|)] at hN
  have e : (fun _ : M.Fld => M.smooth s *ᵥ (((M.smooth r * M.smooth r) * X) *ᵥ (M.smooth R *ᵥ u))) = fun _ => (M.smooth s * (M.smooth r * M.smooth r) * Y) *ᵥ u := by
    funext _
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    simp only [Y, Matrix.mul_assoc]
  have hKt (t : ℝ) (h2t : 2 ≤ t) (htR : t ≤ R) : mass (c / (2 * R)) (fun x y => |M.smooth t x y|) ≤ J.Λ :=
    (mass_abs_of_nonneg _ fun x => smooth_entry_nonneg t x 0).trans_le (I.mass_smooth h2t a1 (rate_le hc hc' (by linarith only [h2t]) htR).2.1)
  have hm : mass (c / (2 * R)) (fun x y => |(M.smooth s * (M.smooth r * M.smooth r) * Y) x y|) ≤ J.Λ * (J.Λ * J.Λ) * mass (c / (2 * R)) (fun x y => |Y x y|) := by
    refine (mass_abs_mul ((cK s).mul ((cK r).mul (cK r))) cY a1).trans (mul_le_mul_of_nonneg_right ?_ hN0)
    refine (mass_abs_mul (cK s) ((cK r).mul (cK r)) a1).trans (mul_le_mul (hKt s hs2 hsR) ?_ (mass_abs_nonneg _ _) hΛ0.le)
    exact (mass_abs_mul (cK r) (cK r) a1).trans (mul_le_mul (hKt r hr hrR) (hKt r hr hrR) (mass_abs_nonneg _ _) hΛ0.le)
  change M.weightedSq R h x₀ s (fun _ => M.smooth s *ᵥ (((M.smooth r * M.smooth r) * X) *ᵥ (M.smooth R *ᵥ u))) ≤ _
  rw [e]
  refine (fixed_convolution_le I hs hsR hR h u hu x₀ hsize hsupp (((cK s).mul ((cK r).mul (cK r))).mul cY) hm).trans (ENNReal.ofReal_le_ofReal ?_)
  have hu0 : 0 ≤ sqNorm u := sum_nonneg fun x _ => sq_nonneg _
  have hRα := Real.rpow_nonneg hR0.le M.α
  have h1 : 2 * J.Λ ^ 2 + J.Λ ^ 4 ≤ J.Λ ^ 5 := by
    have f3 : 3 ≤ J.Λ := le_trans (by norm_num) I.Λ_ge
    have f4 : J.Λ ^ 2 ≤ J.Λ ^ 4 := pow_le_pow_right₀ hΛ (by norm_num)
    calc _ ≤ 3 * J.Λ ^ 4 := by linarith only [f4]
      _ ≤ J.Λ * J.Λ ^ 4 := by gcongr
      _ = _ := by ring
  have h2 : R ^ M.α * R ^ (M.α - 3) * R ^ 3 = R ^ (2 * M.α) := by
    rw [← Real.rpow_natCast R 3, ← Real.rpow_add hR0, ← Real.rpow_add hR0]
    congr 1
    push_cast
    ring
  have h3 : mass (c / (2 * R)) (fun x y => |Y x y|) ^ 2 ≤ J.Λ ^ 11 * (J.gbar * (R / s)) * R ^ (2 * M.α) := by
    have i0 : 0 ≤ 512 * (6 / c) ^ 3 := by positivity
    have i1 : 0 ≤ R / s := by positivity
    calc _ ≤ (2 * J.Λ ^ 2 + J.Λ ^ 4) * R ^ M.α * U * (512 * (6 / c) ^ 3) * R ^ 3 := hN
      _ ≤ J.Λ ^ 5 * R ^ M.α * U * J.Λ * R ^ 3 := by gcongr; exact I.interp_le
      _ = J.Λ ^ 11 * (J.gbar * (R / s)) * (R ^ M.α * R ^ (M.α - 3) * R ^ 3) := by simp only [U]; ring
      _ = _ := by rw [h2]
  calc _ = J.Λ ^ 9 * sqNorm u * mass (c / (2 * R)) (fun x y => |Y x y|) ^ 2 := by ring
    _ ≤ J.Λ ^ 9 * sqNorm u * (J.Λ ^ 11 * (J.gbar * (R / s)) * R ^ (2 * M.α)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

end Phi44Eps.Proofs.Upper
