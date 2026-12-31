module

public import YMFlow.M1.Proofs.Symbols.ConjKernel
import YMFlow.Lib.Haar.Haar01
import YMFlow.Lib.Haar.Haar03

/-!
# (e.conj) as an identity of kernels
-/

@[expose] public section

namespace YMFlow.M1.Symbols

open YMFlow Matrix MeasureTheory

/-- The integrand of the covariance kernel of `T^j Y (T^*)^j`, as a function of the fine momentum. -/
noncomputable def kerFun (b r j : ℕ) (Y : (Dir → ℝ) → Matrix Dir Dir ℂ) (f f' : Link ℤ)
    (k : Dir → ℝ) : ℂ :=
  ewave (((b : ℝ) ^ j) • k) f.1 * star (ewave (((b : ℝ) ^ j) • k) f'.1) *
    conjEntry b r j Y f.2 f'.2 k

theorem kerFun_eq_sum {b : ℕ} (hb : Odd b) (r j : ℕ) (Y : (Dir → ℝ) → Matrix Dir Dir ℂ)
    (f f' : Link ℤ) (k : Dir → ℝ) :
    kerFun b r j Y f f' k = ∑ g ∈ rowS b r j f', ∑ h ∈ rowS b r j f,
      ((Tpow b r j f h : ℂ) * (Tpow b r j f' g : ℂ)) *
        (ewave k h.1 * star (ewave k g.1) * Y k h.2 g.2) :=
  (kernel_integrand hb r j f f' k Y).symm

theorem integrableOn_kerFun {b : ℕ} (hb : Odd b) (r j : ℕ) (Y : (Dir → ℝ) → Matrix Dir Dir ℂ)
    (hY : ∀ i i', IntegrableOn (fun k => Y k i i') kbox) (f f' : Link ℤ) :
    IntegrableOn (kerFun b r j Y f f') kbox := by
  have : kerFun b r j Y f f' = fun k => ∑ g ∈ rowS b r j f', ∑ h ∈ rowS b r j f,
      ((Tpow b r j f h : ℂ) * (Tpow b r j f' g : ℂ)) *
        (ewave k h.1 * star (ewave k g.1) * Y k h.2 g.2) := funext (kerFun_eq_sum hb r j Y f f')
  rw [this]
  exact integrable_finsetSum _ fun g _ => integrable_finsetSum _ fun h _ =>
    (integrable_wave_entry Y hY h.1 g.1 h.2 g.2).const_mul _

theorem kerFun_fm {b : ℕ} (hb : Odd b) (r j : ℕ) (Y : (Dir → ℝ) → Matrix Dir Dir ℂ)
    (f f' : Link ℤ) (z : Pt ℤ) (k : Dir → ℝ) :
    kerFun b r j Y f f' (fineMom b j k z) =
      ewave k f.1 * star (ewave k f'.1) * conjEntry b r j Y f.2 f'.2 (fineMom b j k z) := by
  unfold kerFun
  rw [smul_fineMom hb, Lib.Haar.ewave_add_int, Lib.Haar.ewave_add_int]

theorem kernel_identity {b : ℕ} (hb : Odd b) (r j : ℕ) (Y : (Dir → ℝ) → Matrix Dir Dir ℂ)
    (hY : ∀ i i', IntegrableOn (fun k => Y k i i') kbox) :
    ((Tpow b r j).comp (covKernel Y)).comp (Tpow b r j).transpose =
      covKernel (conjSymbol b r j Y) := by
  funext f f'
  have hbj : Odd (b ^ j) := hb.pow
  set c : ℝ := ((2 * Real.pi) ^ 4)⁻¹ with hc
  -- the right side
  have hR : covKernel (conjSymbol b r j Y) f f' = c * (∫ k in kbox, kerFun b r j Y f f' k).re := by
    unfold covKernel
    congr 2
    have hΦ := integrableOn_kerFun hb r j Y hY f f'
    have hdec : ∫ k in kbox, kerFun b r j Y f f' k = (((b ^ j : ℕ) : ℝ) ^ 4)⁻¹ •
        ∑ z ∈ centredCube (b ^ j), ∫ k in kbox, kerFun b r j Y f f' (fineMom b j k z) :=
      Lib.Haar.integral_kbox_decomp hbj _ hΦ
    have e : ∀ z : Pt ℤ, (fun k => ewave k f.1 * star (ewave k f'.1) *
        conjEntry b r j Y f.2 f'.2 (fineMom b j k z)) =
        fun k => kerFun b r j Y f f' (fineMom b j k z) :=
      fun z => funext fun k => (kerFun_fm hb r j Y f f' z k).symm
    have hz : ∀ z ∈ centredCube (b ^ j), Integrable (fun k => ewave k f.1 * star (ewave k f'.1) *
        conjEntry b r j Y f.2 f'.2 (fineMom b j k z)) (volume.restrict kbox) := by
      intro z hz
      rw [e z]
      exact Lib.Haar.integrableOn_fm_kbox hbj _ hΦ hz
    have hL : ∫ k in kbox, ewave k f.1 * star (ewave k f'.1) * conjSymbol b r j Y k f.2 f'.2 =
        (ellC b j)⁻¹ ^ 4 * ∑ z ∈ centredCube (b ^ j), ∫ k in kbox, ewave k f.1 *
          star (ewave k f'.1) * conjEntry b r j Y f.2 f'.2 (fineMom b j k z) := by
      calc _ = ∫ k in kbox, (ellC b j)⁻¹ ^ 4 * ∑ z ∈ centredCube (b ^ j),
            (ewave k f.1 * star (ewave k f'.1) * conjEntry b r j Y f.2 f'.2 (fineMom b j k z)) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
            simp only
            rw [conjSymbol_apply, mul_left_comm, Finset.mul_sum]
        _ = _ := by rw [integral_const_mul, integral_finsetSum _ hz]
    rw [hL, hdec]
    simp_rw [← e]
    rw [Complex.real_smul]
    simp only [ellC]
    push_cast
    rw [inv_pow]
  rw [hR]
  show ∑' g, (∑' h, Tpow b r j f h * covKernel Y h g) * Tpow b r j f' g = _
  have e1 : ∀ g, ∑' h, Tpow b r j f h * covKernel Y h g =
      ∑ h ∈ rowS b r j f, Tpow b r j f h * covKernel Y h g := fun g =>
    tsum_eq_sum fun h hh => by rw [Tpow_eq_zero_of_not_mem b r j f h hh, zero_mul]
  simp_rw [e1]
  rw [tsum_eq_sum (s := rowS b r j f') fun g hg => by
    rw [Tpow_eq_zero_of_not_mem b r j f' g hg, mul_zero]]
  have hF : ∀ h g : Link ℤ, Integrable (fun k => ewave k h.1 * star (ewave k g.1) * Y k h.2 g.2)
      (volume.restrict kbox) := fun h g => integrable_wave_entry Y hY h.1 g.1 h.2 g.2
  have hint : ∫ k in kbox, kerFun b r j Y f f' k = ∑ g ∈ rowS b r j f', ∑ h ∈ rowS b r j f,
      ((Tpow b r j f h : ℂ) * (Tpow b r j f' g : ℂ)) *
        ∫ k in kbox, ewave k h.1 * star (ewave k g.1) * Y k h.2 g.2 := by
    simp_rw [kerFun_eq_sum hb r j Y f f']
    rw [integral_finsetSum _ (fun g _ => integrable_finsetSum _ fun h _ => (hF h g).const_mul _)]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [integral_finsetSum _ (fun h _ => (hF h g).const_mul _)]
    exact Finset.sum_congr rfl fun h _ => integral_const_mul _ _
  rw [hint]
  simp only [covKernel, Complex.re_sum, ← Complex.ofReal_mul, Complex.re_ofReal_mul, hc,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
  ring

end YMFlow.M1.Symbols
