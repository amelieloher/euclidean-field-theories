module

public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Proofs.MaxwellCone.Step1
public import YMFlow.M2.Proofs.MaxwellCone.Gauss
public import YMFlow.M2.Proofs.MaxwellCone.Period
public import YMFlow.M2.Proofs.MaxwellCone.Fibre
import YMFlow.Lib.Gaussian.Gaussian07
import YMFlow.Lib.Laplace.Laplace01
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Torus.Torus02
import YMFlow.Lib.Gaussian.XU1

/-!
# l.maxwell (Lemma 5.2): the cone lower bound and the pairing

`K.KmDomain` is the first conjunct of l.km, the first sentence of the lemma is M1 `Maxwell`. The pairing
is Step 1 (`curlCov_eq_fourierPair`, helper `Step1`). For the cone (with `ε_* = 1/8`): the covariance is
`(2π)⁻⁴ Re ∫_{[-π,π]⁴} 𝓘_m(k) e^{-ik·x} dk` (Step 1, `C_m = ΠĜ_mΠ` from l.km (i)); `𝓘_m = Σ_n 𝓘(·+2πn) + D_m`;
the periodised part is `∫_{ℝ⁴} 𝓘 e^{-ik·x}` (helper `Period`), at least `π²c⁻²(1 - 2/c - 2d/c)`
(helper `Gauss`), and the part of `D_m` is at most `C K₀ x₄⁻⁵` (x.maxwellsymbol and five integrations by
parts on the lines in `k₄`, helper `Fibre`). Legendre is not used.
-/

public section

noncomputable section

open MeasureTheory Matrix

namespace YMFlow.M2.Proofs.MaxwellCone

open YMFlow YMFlow.M2.MaxwellSymbol

/-! ## Arithmetic -/

private lemma sq_le_of_abs {u R : ℝ} (h : |u| ≤ 1 / 8 * R) : u ^ 2 ≤ R ^ 2 / 64 := by
  have h0 := abs_nonneg u
  have := pow_le_pow_left₀ h0 h 2
  rw [sq_abs] at this
  linarith

private lemma Q_bounds {R x0 x1 x2 x3 : ℝ} (hR0 : 0 < R)
    (h0 : |x0| ≤ 1 / 8 * R) (h1 : |x1| ≤ 1 / 8 * R) (h2 : |x2| ≤ 1 / 8 * R)
    (h3 : |x3 - R| ≤ 1 / 8 * R) :
    49 / 64 * R ^ 2 ≤ x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 ∧
      x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 ≤ 84 / 64 * R ^ 2 ∧ x0 ^ 2 + x1 ^ 2 ≤ 2 / 64 * R ^ 2 := by
  have hl : 7 / 8 * R ≤ x3 := by linarith [(abs_le.1 h3).1]
  have hu : x3 ≤ 9 / 8 * R := by linarith [(abs_le.1 h3).2]
  have s0 := sq_le_of_abs h0
  have s1 := sq_le_of_abs h1
  have s2 := sq_le_of_abs h2
  have s3 : x3 ^ 2 ≤ (9 / 8 * R) ^ 2 := pow_le_pow_left₀ (by linarith) hu 2
  have s3l : (7 / 8 * R) ^ 2 ≤ x3 ^ 2 := pow_le_pow_left₀ (by positivity) hl 2
  have q0 := sq_nonneg x0
  have q1 := sq_nonneg x1
  have q2 := sq_nonneg x2
  refine ⟨?_, ?_, ?_⟩
  · have : (7 / 8 * R) ^ 2 = 49 / 64 * R ^ 2 := by ring
    linarith
  · have : (9 / 8 * R) ^ 2 = 81 / 64 * R ^ 2 := by ring
    linarith
  · linarith

private lemma bracket_bound {R Q D2 : ℝ} (hR : 10 ≤ R) (hQl : 49 / 64 * R ^ 2 ≤ Q)
    (hD2 : D2 ≤ 2 / 64 * R ^ 2) :
    4 / 5 ≤ 1 - 2 / (Q / 4) - 2 * (D2 / 4) / (Q / 4) := by
  have hR2 : 100 ≤ R ^ 2 := by nlinarith
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hQl
  have hb1 : 2 / (Q / 4) ≤ 512 / 4900 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hb2 : 2 * (D2 / 4) / (Q / 4) ≤ 4 / 49 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

private lemma prefactor_bound {R Q : ℝ} (hR : 0 < R) (hQ0 : 0 < Q) (hQu : Q ≤ 84 / 64 * R ^ 2) :
    9 * Real.pi ^ 2 * (R ^ 4)⁻¹ ≤ Real.pi ^ 2 / (Q / 4) ^ 2 := by
  have hq : (Q / 4) ^ 2 ≤ (21 / 64 * R ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hR4 : 0 ≤ R ^ 4 := by positivity
  have hq2 : (21 / 64 * R ^ 2) ^ 2 ≤ R ^ 4 / 9 := by
    rw [show (21 / 64 * R ^ 2) ^ 2 = 441 / 4096 * R ^ 4 by ring]
    linarith
  calc 9 * Real.pi ^ 2 * (R ^ 4)⁻¹ = Real.pi ^ 2 / (R ^ 4 / 9) := by field_simp
    _ ≤ Real.pi ^ 2 / (Q / 4) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (hq.trans hq2)

private lemma err_bound {R A E x3 : ℝ} (hR : 10 + |A| ≤ R) (h3 : |x3 - R| ≤ 1 / 8 * R)
    (hE : |E| ≤ (|x3| ^ 5)⁻¹ * A) : |E| ≤ 2 * (R ^ 4)⁻¹ := by
  have hA := abs_nonneg A
  have hR0 : 0 < R := by linarith
  have hx3l : 7 / 8 * R ≤ x3 := by linarith [(abs_le.1 h3).1]
  have hx3 : 0 < x3 := by linarith
  refine hE.trans ?_
  rw [abs_of_pos hx3]
  have h5 : (7 / 8 * R) ^ 5 ≤ x3 ^ 5 := pow_le_pow_left₀ (by positivity) hx3l 5
  have hAR : A ≤ R := by linarith [le_abs_self A]
  calc (x3 ^ 5)⁻¹ * A ≤ ((7 / 8 * R) ^ 5)⁻¹ * R := by
        rcases le_or_gt A 0 with hA0 | hA0
        · have : (x3 ^ 5)⁻¹ * A ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hA0
          exact this.trans (by positivity)
        · exact mul_le_mul (inv_anti₀ (by positivity) h5) hAR hA0.le (by positivity)
    _ = 32768 / 16807 * (R ^ 4)⁻¹ := by field_simp; ring
    _ ≤ 2 * (R ^ 4)⁻¹ := by gcongr; norm_num

private lemma final_step {R M E : ℝ} (hR : 0 < R) (hM : 36 / 5 * Real.pi ^ 2 * (R ^ 4)⁻¹ ≤ M)
    (hE : |E| ≤ 2 * (R ^ 4)⁻¹) :
    1 / (4 * Real.pi ^ 2 * R ^ 4) ≤ ((2 * Real.pi) ^ 4)⁻¹ * (M + E) := by
  have hu0 : 0 < (R ^ 4)⁻¹ := by positivity
  have hE' := (abs_le.1 hE).1
  have hpi2 : 2 * (R ^ 4)⁻¹ ≤ 16 / 5 * Real.pi ^ 2 * (R ^ 4)⁻¹ := by
    have h2pi := Real.two_le_pi
    have : 2 ≤ 16 / 5 * Real.pi ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this hu0.le
  have hsum : 4 * Real.pi ^ 2 * (R ^ 4)⁻¹ ≤ M + E := by linarith
  have hpi := Real.pi_pos
  calc 1 / (4 * Real.pi ^ 2 * R ^ 4) = ((2 * Real.pi) ^ 4)⁻¹ * (4 * Real.pi ^ 2 * (R ^ 4)⁻¹) := by
        field_simp; ring
    _ ≤ _ := by gcongr

private lemma cone_arith {R A M E x0 x1 x2 x3 : ℝ} (hR : 10 + |A| ≤ R)
    (h0 : |x0| ≤ 1 / 8 * R) (h1 : |x1| ≤ 1 / 8 * R) (h2 : |x2| ≤ 1 / 8 * R)
    (h3 : |x3 - R| ≤ 1 / 8 * R)
    (hM : Real.pi ^ 2 / ((x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) / 4) ^ 2 *
        (1 - 2 / ((x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) / 4) -
          2 * ((x0 ^ 2 + x1 ^ 2) / 4) / ((x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) / 4)) ≤ M)
    (hE : |E| ≤ (|x3| ^ 5)⁻¹ * A) :
    1 / (4 * Real.pi ^ 2 * R ^ 4) ≤ ((2 * Real.pi) ^ 4)⁻¹ * (M + E) := by
  have hA := abs_nonneg A
  have hR10 : 10 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨hQl, hQu, hD2⟩ := Q_bounds hR0 h0 h1 h2 h3
  have hQ0 : 0 < x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 := lt_of_lt_of_le (by positivity) hQl
  have hB := bracket_bound hR10 hQl hD2
  have hP := prefactor_bound hR0 hQ0 hQu
  refine final_step hR0 (le_trans ?_ hM) (err_bound hR h3 hE)
  calc 36 / 5 * Real.pi ^ 2 * (R ^ 4)⁻¹ = 9 * Real.pi ^ 2 * (R ^ 4)⁻¹ * (4 / 5) := by ring
    _ ≤ _ := mul_le_mul hP hB (by norm_num) (by positivity)

/-! ## Step 1 on the box -/

/-- The integrand of the pairing is `𝓘_m(k) e^{-ik·x}` almost everywhere on the box. -/
private lemma integrand_ae (p : BlockParams) (m : ℕ) (Cm : (Dir → ℝ) → Matrix Dir Dir ℂ)
    (hCm : ∀ k, hsq k ≠ 0 → Cm k = piK k * Ghat p.b p.r m (realK k) * piK k) (y x : Pt ℤ) :
    (fun k => star (fourierField (curlTest (y, plane12)) k) ⬝ᵥ
        (Cm k *ᵥ fourierField (curlTest (y + x, plane12)) k)) =ᵐ[volume.restrict kbox]
      fun k => Isym p m k * star (ewave k x) := by
  filter_upwards [Lib.Gaussian.ae_kbox_ne] with k hk
  rw [hCm k hk.2, integrand_eq y x k _ fun i j hij => Lib.Laplace.Ghat_offdiag p.b p.r m _ hij, normSq_hvec,
    normSq_hvec]
  rfl

private lemma ewave_shift (k : Dir → ℝ) (n x : Pt ℤ) :
    star (ewave (fun i => k i + 2 * Real.pi * n i) x) = star (ewave k x) := by
  congr 1
  unfold ewave kdot
  have h : ((∑ a, (k a + 2 * Real.pi * (n a : ℝ)) * (x a : ℝ) : ℝ) : ℂ) * Complex.I =
      ((∑ a, k a * (x a : ℝ) : ℝ) : ℂ) * Complex.I +
        ((∑ a, n a * x a : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    simp only [Fin.sum_univ_four]
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma Iflat_eq : Iflat = Lib.Gaussian.Imod := rfl

/-- `𝓘_m = Σ_n 𝓘(·+2πn) + D_m`, and the periodised part integrates to the integral over `ℝ⁴`. -/
private lemma split_integral (p : BlockParams) (m : ℕ) {CD : ℝ} (H : HypD (Dsym p m) CD)
    (x : Pt ℤ) (hI : IntegrableOn (fun k => Isym p m k * star (ewave k x)) kbox) :
    ∫ k in kbox, Isym p m k * star (ewave k x) =
      (∫ k, (Lib.Gaussian.Imod k : ℂ) * ewv (fun α => (x α : ℝ)) k) +
        ∫ k in kbox, Dsym p m k * star (ewave k x) := by
  have hD := integrableOn_D H x
  set P : (Dir → ℝ) → ℂ := fun k =>
    (∑' n : Pt ℤ, ((Iflat fun i => k i + 2 * Real.pi * n i : ℝ) : ℂ)) * star (ewave k x) with hPdef
  have hsplit : ∀ k, Isym p m k * star (ewave k x) = P k + Dsym p m k * star (ewave k x) := by
    intro k
    simp only [P, Dsym]
    ring
  have hP : IntegrableOn P kbox := by
    refine (hI.sub hD).congr_fun (fun k _ => ?_) Lib.Misc.measurableSet_kbox
    simp only [Pi.sub_apply]
    rw [hsplit k]
    ring
  simp_rw [hsplit]
  rw [integral_add hP hD]
  congr 1
  have hg : Integrable (fun k => (Lib.Gaussian.Imod k : ℂ) * star (ewave k x)) :=
    Lib.Gaussian.integrable_Imod.ofReal.mul_bdd (c := 1) (continuous_ewave x).star.aestronglyMeasurable
      (Filter.Eventually.of_forall fun k => by rw [norm_star, norm_ewave])
  have h := integral_periodize (fun k => (Lib.Gaussian.Imod k : ℂ) * star (ewave k x)) hg
  simp only [ewave_shift] at h
  simp only [tsum_mul_right] at h
  simp only [P, Iflat_eq]
  rw [h]
  congr 1
  funext k
  rw [star_ewave_eq]

private lemma qr_cast (x : Pt ℤ) :
    Lib.Misc.sqn (fun α => (x α : ℝ)) = (x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2 + (x 3 : ℝ) ^ 2 := by
  simp [Lib.Misc.sqn, Fin.sum_univ_four]

/-- The covariance at `x` in terms of the two parts. -/
private lemma cov_split (p : BlockParams) (m : ℕ) {CD : ℝ} (H : HypD (Dsym p m) CD)
    (hCm : ∀ k, hsq k ≠ 0 → (Kseq p m).transInv k = piK k * Ghat p.b p.r m (realK k) * piK k)
    (hCint : ∀ i j, IntegrableOn (fun k => (Kseq p m).transInv k i j) kbox) (y x : Pt ℤ) :
    curlCov (covKernel (Kseq p m).transInv) (y, plane12) (y + x, plane12) =
      ((2 * Real.pi) ^ 4)⁻¹ * ((∫ k, (Lib.Gaussian.Imod k : ℂ) * ewv (fun α => (x α : ℝ)) k).re +
        (∫ k in kbox, Dsym p m k * star (ewave k x)).re) := by
  have hae := integrand_ae p m _ hCm y x
  have hI : IntegrableOn (fun k => Isym p m k * star (ewave k x)) kbox :=
    (integrableOn_pair _ hCint _ _).congr_fun_ae hae
  rw [Lib.Torus.curlCov_eq_fourierPair _ hCint]
  unfold fourierPair
  rw [integral_congr_ae hae, split_integral p m H x hI, Complex.add_re]

/-- **The cone lower bound**, with `ε_* = 1/8`. -/
private lemma cone (N : ℕ) (ε : ℝ) (K : Construction N ε) (hKm : _root_.YMFlow.M2.KmAll.Stmt N ε K)
    (hMS : _root_.YMFlow.M2.MaxwellSymbol.Stmt N ε K) : _root_.YMFlow.M2.MaxwellCone.Cone N ε K := by
  obtain ⟨hDom, -, c, ν, CK, -, -, -, -, hBody, -⟩ := hKm
  obtain ⟨CD, hCD, -, hper, hD⟩ := hMS
  refine ⟨1 / 8, 10 + |CD * K0|, by norm_num, le_rfl, by positivity, ?_⟩
  intro m R hR y x hx hx3
  have H : HypD (Dsym K.params m) CD :=
    { nonneg := hCD.le
      smooth := fun k hk hk0 => (hD m k hk hk0).1
      bound := fun k hk hk0 i hi => ((hD m k hk hk0).2 i hi).1
      per := fun k hk => hper m k 3 hk }
  have hCm : ∀ k, hsq k ≠ 0 → (Kseq K.params m).transInv k =
      piK k * Ghat K.params.b K.params.r m (realK k) * piK k :=
    fun k hk => ((hBody m 0).1.1 k hk).1
  rw [cov_split K.params m H hCm (hDom m).2.2.1 y x]
  have hA := abs_nonneg (CD * K0)
  have hR0 : 0 < R := by linarith
  have hx3pos : 0 < (x 3 : ℝ) := by linarith [(abs_le.1 hx3).1]
  have hx3' : x 3 ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hx3pos
    exact lt_irrefl _ hx3pos
  have hq : 0 < Lib.Misc.sqn (fun α => (x α : ℝ)) := by
    rw [qr_cast]
    positivity
  have hM := gauss_lower (fun α => (x α : ℝ)) hq
  rw [qr_cast] at hM
  refine cone_arith hR (hx 0 (by decide)) (hx 1 (by decide)) (hx 2 (by decide)) hx3 hM ?_
  exact (Complex.abs_re_le_norm _).trans ((box_D H x hx3').trans (le_of_eq (by ring)))

/-- **Lemma l.maxwell.** -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.KmAll.Stmt N ε K) → (_root_.YMFlow.M2.MaxwellSymbol.Stmt N ε K) →
    (_root_.YMFlow.Legendre.Stmt) → (_root_.YMFlow.Maxwell.Stmt N ε K) →
    _root_.YMFlow.M2.MaxwellCone.Stmt N ε K := by
  intro N ε K hKm hMS _ hMax
  have hDom := hKm.1
  exact ⟨hDom, hMax, cone N ε K hKm hMS,
    fun m y x => Lib.Torus.curlCov_eq_fourierPair _ (hDom m).2.2.1 _ _⟩

end YMFlow.M2.Proofs.MaxwellCone
