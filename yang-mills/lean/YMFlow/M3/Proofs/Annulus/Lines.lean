module

public import YMFlow.M3.Proofs.Annulus.Scale

/-!
# l.annulus, helper: the scaling of the continuum lines (B:976-978)

`L_R(t, Rw) = R^{-a}L_1(R²t, w)` for the continuum lines, `a = 2` for `G̊`, `G̊^χ`, `𝒢̇`, `a = 3` for `N̊`, `N̊*`,
`N̊^χ`, `(N̊^χ)*`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff
open Filter Topology

namespace YMFlow.M3.Proofs.Annulus

variable {N : ℕ} {R : ℝ}

/-! ## Scalars -/

lemma perpV_smul (c : ℝ) (w : Dir → ℝ) : perpV (c • w) = c • perpV w := by
  simp [perpV, Matrix.mulVec_smul]

lemma varsig_smul (hR : 0 < R) (w : Dir → ℝ) : varsig R (R • w) = varsig 1 w := by
  rw [varsig, varsig, enorm4_smul, abs_of_pos hR, div_one, mul_div_cancel_left₀ _ hR.ne']

lemma zz (X : Lie N) (t : ℝ) : zfrak X t * zfrak X t = t ^ 2 • (adMat X * adMat X) := by
  simp only [zfrak, smul_mul_smul_comm, sq]

lemma chiR_smul (χ : ℝ → ℝ) (hR : R ≠ 0) (w : Dir → ℝ) : chiR χ R (R • w) = chiR χ 1 w := by
  simp only [chiR, YMFlow.Lib.Misc.esq_smul, one_pow, div_one]
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hR)]

lemma chiBr_smul (χ : ℝ → ℝ) (hR : R ≠ 0) (q : ℕ) (w : Dir → ℝ) : chiBr χ R q (R • w) = chiBr χ 1 q w := by
  simp only [chiBr, YMFlow.Lib.Misc.esq_smul, one_pow, div_one]
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hR)]

/-! ## The lines -/

lemma Scirc_scale (X : Lie N) (t : ℝ) (hR : 0 < R) (w : Dir → ℝ) :
    Scirc X t R (R • w) = (R ^ 2)⁻¹ • Scirc X (R ^ 2 * t) 1 w := by
  unfold Scirc
  rw [YMFlow.Lib.Misc.esq_smul, YMFlow.Lib.Misc.qfrak_smul, varsig_smul hR, zz, zz]
  have h2 : R ≠ 0 := hR.ne'
  match_scalars <;> field_simp

lemma Gcirc_scale (X : Lie N) (t : ℝ) (hR : 0 < R) (i j : Dir) (w : Dir → ℝ) :
    Gcirc X t R i j (R • w) = (R ^ 2)⁻¹ • Gcirc X (R ^ 2 * t) 1 i j w := by
  unfold Gcirc
  rw [Scirc_scale X t hR, YMFlow.Lib.Misc.esq_smul, varsig_smul hR, perpV_smul, zz, zz, YMFlow.Lib.Misc.zfrak_mul]
  have h2 : R ≠ 0 := hR.ne'
  split_ifs
  · simp only [Pi.smul_apply, smul_eq_mul, smul_add]
    match_scalars <;> field_simp
  · simp only [Pi.smul_apply, smul_eq_mul, smul_add, zero_add]
    match_scalars <;> field_simp

/-- The partial derivative of a dilated function. -/
lemma posDeriv_scale {ι κ : Type} {f g : (Dir → ℝ) → Matrix ι κ ℝ} {c : ℝ} (hR : 0 < R) {w : Dir → ℝ}
    (hw : w ≠ 0) (h : ∀ v, v ≠ 0 → f (R • v) = c • g v) (i : Dir) :
    posDeriv f i (R • w) = (c * R⁻¹) • posDeriv g i w := by
  funext a b
  simp only [posDeriv, Matrix.smul_apply, smul_eq_mul]
  have hc : Continuous (fun s : ℝ => w + (R⁻¹ * s) • Pi.single i (1 : ℝ)) := by fun_prop
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), w + (R⁻¹ * s) • Pi.single i (1 : ℝ) ≠ 0 :=
    hc.continuousAt.eventually_ne (by simpa using hw)
  have he : (fun s : ℝ => f (R • w + s • Pi.single i 1) a b) =ᶠ[𝓝 0]
      fun s => c * (fun s' : ℝ => g (w + s' • Pi.single i 1) a b) (R⁻¹ * s) := by
    filter_upwards [hev] with s hs
    have : R • w + s • Pi.single i (1 : ℝ) = R • (w + (R⁻¹ * s) • Pi.single i 1) := by
      rw [smul_add, smul_smul, mul_inv_cancel_left₀ hR.ne']
    rw [this, h _ hs]; rfl
  have hd := deriv_comp_mul_left (f := fun s' : ℝ => g (w + s' • Pi.single i (1 : ℝ)) a b) (c := R⁻¹) (x := 0)
  rw [mul_zero, smul_eq_mul] at hd
  rw [he.deriv_eq, deriv_const_mul_field]
  beta_reduce
  rw [hd, mul_assoc]

lemma Ncirc_scale (X : Lie N) (t : ℝ) (hR : 0 < R) (i : Dir) {w : Dir → ℝ} (hw : w ≠ 0) :
    Ncirc X t R i (R • w) = (R ^ 3)⁻¹ • Ncirc X (R ^ 2 * t) 1 i w := by
  unfold Ncirc Dop2
  rw [posDeriv_scale hR hw (fun v _ => Scirc_scale X t hR v), Scirc_scale X t hR, perpV_smul, YMFlow.Lib.Misc.zfrak_mul]
  have h2 : R ≠ 0 := hR.ne'
  simp only [Pi.smul_apply, smul_eq_mul, smul_sub, smul_neg, mul_smul_comm, smul_mul_assoc, smul_smul]
  match_scalars <;> field_simp

lemma NcircStar_scale (X : Lie N) (t : ℝ) (hR : 0 < R) (i : Dir) {w : Dir → ℝ} (hw : w ≠ 0) :
    NcircStar X t R i (R • w) = (R ^ 3)⁻¹ • NcircStar X (R ^ 2 * t) 1 i w := by
  unfold NcircStar Dop1
  rw [posDeriv_scale hR hw (fun v _ => Scirc_scale X t hR v), Scirc_scale X t hR, perpV_smul, YMFlow.Lib.Misc.zfrak_mul]
  have h2 : R ≠ 0 := hR.ne'
  simp only [Pi.smul_apply, smul_eq_mul, smul_sub, mul_smul_comm, smul_mul_assoc, smul_smul]
  match_scalars <;> field_simp

lemma GchiCirc_scale (χ : ℝ → ℝ) (X : Lie N) (t : ℝ) (hR : 0 < R) (i j : Dir) (w : Dir → ℝ) :
    GchiCirc χ X t R i j (R • w) = (R ^ 2)⁻¹ • GchiCirc χ X (R ^ 2 * t) 1 i j w := by
  unfold GchiCirc
  rw [chiBr_smul χ hR.ne', YMFlow.Lib.Misc.esq_smul, perpV_smul, zz, zz, YMFlow.Lib.Misc.zfrak_mul]
  have h2 : R ≠ 0 := hR.ne'
  simp only [Pi.smul_apply, smul_eq_mul]
  match_scalars <;> field_simp

lemma NchiCirc_scale (χ : ℝ → ℝ) (X : Lie N) (t : ℝ) (hR : 0 < R) (j : Dir) (w : Dir → ℝ) :
    NchiCirc χ X t R j (R • w) = (R ^ 3)⁻¹ • NchiCirc χ X (R ^ 2 * t) 1 j w := by
  unfold NchiCirc
  rw [chiBr_smul χ hR.ne', chiBr_smul χ hR.ne', YMFlow.Lib.Misc.esq_smul, perpV_smul, YMFlow.Lib.Misc.esq_smul, zz, zz, YMFlow.Lib.Misc.zfrak_mul]
  have h2 : R ≠ 0 := hR.ne'
  simp only [Pi.smul_apply, smul_eq_mul]
  match_scalars <;> field_simp

lemma NchiStar_scale (χ : ℝ → ℝ) (X : Lie N) (t : ℝ) (hR : 0 < R) (j : Dir) (w : Dir → ℝ) :
    NchiStar χ X t R j (R • w) = (R ^ 3)⁻¹ • NchiStar χ X (R ^ 2 * t) 1 j w := by
  unfold NchiStar
  rw [← smul_neg, NchiCirc_scale χ X t hR, Matrix.transpose_smul]

lemma Gdot_scale (X : Lie N) (t : ℝ) (hR : 0 < R) (i j : Dir) (w : Dir → ℝ) :
    Gdot X t i j (R • w) = (R ^ 2)⁻¹ • Gdot X (R ^ 2 * t) i j w := by
  unfold Gdot
  rw [YMFlow.Lib.Misc.qfrak_smul, YMFlow.Lib.Misc.esq_smul, zz, zz, YMFlow.Lib.Misc.zfrak_mul]
  have h2 : R ≠ 0 := hR.ne'
  split_ifs
  · match_scalars <;> field_simp
  · match_scalars <;> field_simp
    ring

lemma GchiLine_scale (χ : ℝ → ℝ) (X : Lie N) (t : ℝ) (hR : 0 < R) (x : Dir → ℝ) (i j : Dir)
    (w : Dir → ℝ) :
    GchiLine χ X t R (R • x) i j (R • w) = (R ^ 2)⁻¹ • GchiLine χ X (R ^ 2 * t) 1 x i j w := by
  unfold GchiLine
  rw [GchiCirc_scale χ X t hR, chiR_smul χ hR.ne', chiR_smul χ hR.ne', Gdot_scale X t hR, smul_add,
    smul_comm (R ^ 2)⁻¹]

/-! ## The bounds -/

/-- **The bound of a line which scales** (B:976): if `L(t, R, Rw) = R^{-m}L(R²t, 1, w)` and `L(·,1,·)` is smooth at
`w ≠ 0`, then on the annulus `aR ≤ |y| ≤ bR` the derivatives of order `q` of `[tʲ]L(·,R,·)` are at most
`C R^{-m+2j-q}`. -/
theorem line_bound {L : ℝ → ℝ → (Dir → ℝ) → ℝ} {m : ℕ}
    (hs : ∀ t R w, 0 < R → w ≠ 0 → L t R (R • w) = (R ^ m)⁻¹ * L (R ^ 2 * t) 1 w)
    (hsm : ∀ t w, w ≠ 0 → ContDiffAt ℝ ∞ (fun p : ℝ × (Dir → ℝ) => L p.1 1 p.2) (t, w))
    {a : ℝ} (ha : 0 < a) (b : ℝ) (j q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ y : Dir → ℝ, a * R ≤ enorm4 y → enorm4 y ≤ b * R →
      ‖iteratedFDeriv ℝ q (fun y => taylorCoeff j (fun t => L t R y)) y‖ ≤
        C * (R ^ m)⁻¹ * R ^ (2 * j) * R⁻¹ ^ q := by
  set ℓ : (Dir → ℝ) → ℝ := fun w => taylorCoeff j (fun t => L t 1 w)
  have hℓ : ∀ w, w ≠ 0 → ContDiffAt ℝ ∞ ℓ w := fun w hw =>
    tc_cda (U := {w | w ≠ 0}) (Φ := fun p => L p.1 1 p.2) (fun t w hw => hsm t w hw) j hw
  obtain ⟨C, hC0, hC⟩ := scale_bound hℓ ha b q
  refine ⟨C, hC0, fun R hR y hy1 hy2 => ?_⟩
  have hy : y ≠ 0 := ne_zero_of_enorm4 ((mul_pos ha hR).trans_le hy1)
  set c : ℝ := (R ^ m)⁻¹ * (R ^ 2) ^ j
  have key : ∀ v : Dir → ℝ, v ≠ 0 → taylorCoeff j (fun t => L t R v) = c * ℓ (R⁻¹ • v) := by
    intro v hv
    obtain ⟨w, rfl⟩ : ∃ w, v = R • w := ⟨R⁻¹ • v, by rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]⟩
    have hw : w ≠ 0 := by rintro rfl; exact hv (smul_zero R)
    rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    simp only [hs _ R w hR hw]
    rw [YMFlow.Lib.Taylor.taylorCoeff_const_mul, YMFlow.Lib.Taylor.taylorCoeff_comp_mul (R ^ 2) (fun t => L t 1 w) j, mul_assoc]
  have hev : (fun y => taylorCoeff j (fun t => L t R y)) =ᶠ[𝓝 y] c • fun y => ℓ (R⁻¹ • y) := by
    filter_upwards [isOpen_ne.mem_nhds hy] with v hv
    rw [key v hv]; rfl
  have hcd : ContDiffAt ℝ ∞ (fun y => ℓ (R⁻¹ • y)) y := by
    refine (hℓ _ ?_).comp y (f := fun y => R⁻¹ • y) (by fun_prop)
    exact smul_ne_zero (inv_ne_zero hR.ne') hy
  rw [(hev.iteratedFDeriv ℝ q).eq_of_nhds, iteratedFDeriv_const_smul_apply (hcd.of_le (by exact_mod_cast le_top)),
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc c * ‖iteratedFDeriv ℝ q (fun y => ℓ (R⁻¹ • y)) y‖ ≤ c * (C * R⁻¹ ^ q) :=
        mul_le_mul_of_nonneg_left (hC R hR y hy1 hy2) (by positivity)
    _ = C * (R ^ m)⁻¹ * R ^ (2 * j) * R⁻¹ ^ q := by rw [pow_mul]; ring

/-- The smoothness of `Smooth` read at `(t, 0, w)`. -/
lemma sm_at {κ ι : Type} {L : P3 → Matrix ι κ ℝ} (h : ∀ p : P3, p.2.2 ≠ 0 → SmE L p) (α : ι) (β : κ) :
    ∀ t w, w ≠ 0 → ContDiffAt ℝ ∞ (fun p : ℝ × (Dir → ℝ) => L (p.1, 0, p.2) α β) (t, w) := by
  intro t w hw
  exact (h (t, 0, w) hw α β).comp (t, w) (f := fun p : ℝ × (Dir → ℝ) => ((p.1, 0, p.2) : P3)) (by fun_prop)

/-- **The bounds of a line on the annuli** (B:976-978): the derivatives of order `q` of the entries of `[tʲ]L_R`
are at most `C R^{-m+2j-q}` on `aR ≤ |y| ≤ bR`. -/
def ScaleBd (m : ℕ) (L : ℝ → ℝ → (Dir → ℝ) → LieEnd N) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ (b : ℝ) (j q : ℕ) (α β : LieIdx N), ∃ C : ℝ, 0 ≤ C ∧
    ∀ R : ℝ, 0 < R → ∀ y : Dir → ℝ, a * R ≤ enorm4 y → enorm4 y ≤ b * R →
      ‖iteratedFDeriv ℝ q (fun y => taylorCoeff j (fun t => L t R y α β)) y‖ ≤
        C * (R ^ m)⁻¹ * R ^ (2 * j) * R⁻¹ ^ q

lemma scaleBd_of {m : ℕ} {L : ℝ → ℝ → (Dir → ℝ) → LieEnd N}
    (hs : ∀ t R w, 0 < R → w ≠ 0 → L t R (R • w) = (R ^ m)⁻¹ • L (R ^ 2 * t) 1 w)
    (hsm : ∀ p : P3, p.2.2 ≠ 0 → SmE (fun q : P3 => L q.1 1 q.2.2) p) : ScaleBd m L := by
  intro a ha b j q α β
  refine line_bound (L := fun t R y => L t R y α β) (m := m) (fun t R w hR hw => ?_) (sm_at hsm α β) ha b j q
  simp only [hs t R w hR hw, Matrix.smul_apply, smul_eq_mul]

variable (X : Lie N) {χ : ℝ → ℝ}

lemma scaleBd_GchiCirc (hχ : ContDiff ℝ ∞ χ) (i j : Dir) : ScaleBd 2 (fun t R y => GchiCirc χ X t R i j y) :=
  scaleBd_of (fun t _ w hR _ => GchiCirc_scale χ X t hR i j w) fun _ hp => sm_GchiCirc hχ X 1 i j hp

lemma scaleBd_NchiCirc (hχ : ContDiff ℝ ∞ χ) (j : Dir) : ScaleBd 3 (fun t R y => NchiCirc χ X t R j y) :=
  scaleBd_of (fun t _ w hR _ => NchiCirc_scale χ X t hR j w) fun _ hp => sm_NchiCirc hχ X 1 j hp

end YMFlow.M3.Proofs.Annulus
