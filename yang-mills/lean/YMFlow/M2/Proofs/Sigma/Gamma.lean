module

public import YMFlow.M2.Statements.Linear
public import YMFlow.Lib.Torus.PF1
public import YMFlow.Lib.Torus.Torus02
public import YMFlow.Lib.Torus.Torus06
public import YMFlow.Lib.Misc.Misc13

/-!
# x.sigma, helper: bounds on `γ_m(0) = E[(curl A)(p)²]` independent of `m`

05:134: `γ_m(0)` lies between two positive constants. Here directly from part (i) of l.km (`Body`): `C_m = ΠĜ_mΠ`
with `c|h|⁻² ≤ Ĝ_m ≤ C|h|⁻²`, so `γ_m(0) = (2π)⁻⁴ ∫ Re w* C_m w` with `w` the transform of `curl* 1_p`, which
is orthogonal to `h`, and `c|w|²/|h|² ≤ Re w* C_m w ≤ C|w|²/|h|² ≤ C`; on `[π/2,π]⁴` the ratio
`|w|²/|h|²` is at least `1/16`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Sigma

open YMFlow MeasureTheory Matrix YMFlow.Lib.Torus YMFlow.Lib.Resolvent YMFlow.Lib.Misc
open scoped ComplexOrder MatrixOrder

/-- The Fourier transform of `curl* 1_p`. -/
private abbrev wP (k : Dir → ℝ) : Dir → ℂ := fourierField (curlTest (plaqJ 0)) k

private theorem integrable_dot (Y : (Dir → ℝ) → Matrix Dir Dir ℂ)
    (hY : ∀ i j, IntegrableOn (fun k => Y k i j) kbox) :
    Integrable (fun k => star (wP k) ⬝ᵥ (Y k *ᵥ wP k)) (volume.restrict kbox) := by
  simp_rw [wP, star_fourier_dot]
  exact integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun s' _ =>
    integrable_term Y hY _ _ _ _ _

private theorem integrable_qf (Y : (Dir → ℝ) → Matrix Dir Dir ℂ)
    (hY : ∀ i j, IntegrableOn (fun k => Y k i j) kbox) :
    IntegrableOn (fun k => qf (Y k) (wP k)) kbox :=
  (integrable_dot Y hY).re

/-- `γ_m(0) = (2π)⁻⁴ ∫_{[-π,π]⁴} Re w* C_m w`. -/
private theorem gamma_eq_integral (p : BlockParams) (m : ℕ)
    (hY : ∀ i j, IntegrableOn (fun k => (Kseq p m).transInv k i j) kbox) :
    gammaM p m 0 = ((2 * Real.pi) ^ 4)⁻¹ * ∫ k in kbox, qf ((Kseq p m).transInv k) (wP k) := by
  unfold gammaM
  rw [curlCov_eq_fourierPair _ hY]
  unfold fourierPair
  congr 1
  exact (integral_re (integrable_dot _ hY)).symm

/-- `w = 0` where `h = 0`. -/
private theorem wP_eq_zero {k : Dir → ℝ} (h0 : hsq k = 0) : wP k = 0 := by
  have h1 : vsq (wP k) = 0 := le_antisymm (h0 ▸ vsq_ff_curlTest_le _ k) (vsq_nonneg _)
  funext i
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h1 i (Finset.mem_univ i)
  simpa using h2

/-- The pointwise bounds `c|w|²/|h|² ≤ Re w* C w ≤ C|w|²/|h|²`. -/
private theorem qf_bounds {c C : ℝ} {T G : Matrix Dir Dir ℂ} {k : Dir → ℝ}
    (hB : hsq k ≠ 0 → T = piK k * G * piK k ∧
      (c : ℂ) • (((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) ≤ G ∧
      G ≤ (C : ℂ) • (((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ))) :
    c * vsq (wP k) / hsq k ≤ qf T (wP k) ∧ qf T (wP k) ≤ C * vsq (wP k) / hsq k := by
  by_cases h0 : hsq k = 0
  · rw [wP_eq_zero h0, h0]
    simp [qf]
  obtain ⟨hT, hlo, hhi⟩ := hB h0
  have hpi : piK k *ᵥ wP k = wP k := pi_mulVec_perp (dot_ff_curlTest _ k)
  have hqT : qf T (wP k) = qf G (wP k) := by
    rw [hT]
    have := qf_congr (piK k) G (wP k)
    rw [hpi, show (piK k)ᴴ = piK k from piOf_herm _] at this
    exact this.symm
  have hsc : ∀ a : ℝ, (a : ℂ) • (((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) =
      ((a * (hsq k)⁻¹ : ℝ) : ℂ) • (1 : Matrix Dir Dir ℂ) := fun a => by
    rw [smul_smul]; push_cast; rfl
  have hn : nsq (wP k) = vsq (wP k) := re_star_dot_self _
  have h1 := qf_le_of_le hlo (wP k)
  have h2 := qf_le_of_le hhi (wP k)
  rw [hsc, qf_smul, qf_one, hn] at h1 h2
  rw [hqT]
  constructor
  · calc c * vsq (wP k) / hsq k = c * (hsq k)⁻¹ * vsq (wP k) := by ring
      _ ≤ _ := h1
  · calc qf G (wP k) ≤ C * (hsq k)⁻¹ * vsq (wP k) := h2
      _ = _ := by ring

/-- On `[π/2,π]⁴`, `|w|² ≥ 1`. -/
private theorem one_le_vsq {k : Dir → ℝ} (hk : ∀ i, Real.pi / 2 ≤ k i ∧ k i ≤ Real.pi) :
    1 ≤ vsq (wP k) := by
  have h0 : ‖wP k 0‖ ^ 2 ≤ vsq (wP k) :=
    Finset.single_le_sum (f := fun i => ‖wP k i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ 0)
  have hw : wP k 0 = star (ewave k (plaqJ 0).1) * -star (hvec k 1) := by
    simp only [wP]
    rw [ff_curlTest_eq]
    simp [plaqJ, plane12]
  have hn : ‖wP k 0‖ ^ 2 = Complex.normSq (hvec k 1) := by
    rw [hw, norm_mul, norm_star, norm_ewave, one_mul, norm_neg, norm_star, Complex.sq_norm]
  rw [hn, normSq_hvec_F2_1] at h0
  have hs := sin_sq_lower (t := k 1) (by rw [abs_of_nonneg (by linarith [(hk 1).1, Real.pi_pos])]; exact (hk 1).2)
  have hpi := Real.pi_pos
  have h3 : (Real.pi / 2) ^ 2 ≤ k 1 ^ 2 := pow_le_pow_left₀ (by positivity) (hk 1).1 2
  have h4 : 1 / 4 ≤ k 1 ^ 2 / Real.pi ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  nlinarith

/-- The box `[π/2,π]⁴` inside `[-π,π]⁴`. -/
private abbrev boxB : Set (Dir → ℝ) := Set.Icc (fun _ => Real.pi / 2) fun _ => Real.pi

private theorem boxB_sub : boxB ⊆ kbox := by
  intro k hk
  have hpi := Real.pi_pos
  exact ⟨fun i => by have := hk.1 i; simp only at this ⊢; linarith, hk.2⟩

/-- **Bounds on `γ_m(0)`** from part (i) of l.km. -/
theorem gamma_bounds {p : BlockParams} {m : ℕ} {c ν C : ℝ} {G : (Dir → ℝ) → Matrix Dir Dir ℂ}
    (hc : 0 < c) (hC : 0 < C) (hB : M2.KmAll.Body c ν C (Kseq p m) G) :
    c / 4096 ≤ gammaM p m 0 ∧ gammaM p m 0 ≤ C := by
  obtain ⟨hG, -, -, -, -, -, -, -, hint, -⟩ := hB
  have hpt : ∀ k, c * vsq (wP k) / hsq k ≤ qf ((Kseq p m).transInv k) (wP k) ∧
      qf ((Kseq p m).transInv k) (wP k) ≤ C * vsq (wP k) / hsq k := fun k =>
    qf_bounds fun h => ⟨(hG k h).1, (hG k h).2.1, (hG k h).2.2.1⟩
  have hnn : ∀ k, 0 ≤ qf ((Kseq p m).transInv k) (wP k) := fun k =>
    le_trans (by have := vsq_nonneg (wP k); have : 0 ≤ hsq k := Finset.sum_nonneg fun _ _ =>
      Complex.normSq_nonneg _; positivity) (hpt k).1
  have hle : ∀ k, qf ((Kseq p m).transInv k) (wP k) ≤ C := fun k => by
    refine (hpt k).2.trans ?_
    by_cases h0 : hsq k = 0
    · rw [h0, div_zero]; exact hC.le
    · have hpos : 0 < hsq k := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
        (Ne.symm h0)
      rw [div_le_iff₀ hpos]
      exact mul_le_mul_of_nonneg_left (vsq_ff_curlTest_le _ k) hC.le
  have hI := integrable_qf _ hint
  have hpi := Real.pi_pos
  have hvol : volume.real kbox = (2 * Real.pi) ^ 4 := by
    rw [measureReal_def, kbox, Real.volume_Icc_pi_toReal (fun _ => by linarith)]
    simp; ring
  have hvolB : volume.real boxB = (Real.pi / 2) ^ 4 := by
    rw [measureReal_def, boxB, Real.volume_Icc_pi_toReal (fun _ => by linarith)]
    simp; ring
  rw [gamma_eq_integral p m hint]
  have h2pi : 0 < ((2 * Real.pi) ^ 4)⁻¹ := by positivity
  constructor
  · have hlowB : ∀ k ∈ boxB, c / 16 ≤ qf ((Kseq p m).transInv k) (wP k) := fun k hk => by
      refine le_trans ?_ (hpt k).1
      have hv := one_le_vsq (k := k) fun i => ⟨hk.1 i, hk.2 i⟩
      have hh := YMFlow.Lib.Misc.hsq_le k
      have hpos : 0 < hsq k := by
        have := hsq_pos (boxB_sub hk) (fun h0 => by
          have := congrFun h0 0; have := hk.1 0; simp only [Pi.zero_apply] at *; linarith)
        exact this
      rw [le_div_iff₀ hpos]
      nlinarith
    have h1 := setIntegral_ge_of_const_le_real (μ := volume) measurableSet_Icc
      (measure_Icc_lt_top).ne hlowB (hI.mono_set boxB_sub)
    have h2 := setIntegral_mono_set hI (Filter.Eventually.of_forall hnn)
      (Filter.Eventually.of_forall boxB_sub)
    rw [hvolB] at h1
    calc c / 4096 = ((2 * Real.pi) ^ 4)⁻¹ * (c / 16 * (Real.pi / 2) ^ 4) := by
          field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans h2) h2pi.le
  · have h1 := setIntegral_mono_on hI (integrableOn_const (measure_Icc_lt_top).ne)
      measurableSet_Icc fun k _ => hle k
    rw [setIntegral_const, hvol, smul_eq_mul] at h1
    calc ((2 * Real.pi) ^ 4)⁻¹ * ∫ k in kbox, qf ((Kseq p m).transInv k) (wP k)
        ≤ ((2 * Real.pi) ^ 4)⁻¹ * ((2 * Real.pi) ^ 4 * C) := mul_le_mul_of_nonneg_left h1 h2pi.le
      _ = C := by field_simp

end YMFlow.M2.Proofs.Sigma
