module

public import YMFlow.M2.Proofs.ThirdGauge.GaussF
import YMFlow.Lib.Resolvent.Resolvent03
import YMFlow.Lib.Resolvent.Resolvent08
import YMFlow.Lib.Series.Series03

/-!
# x.thirdgauge: the fields `X_k` (10:269-273)

The kernels `J_ℓ` have row and column sums at most `T` and `|Γ_ℓ| ≤ C_U` (M1 Uniform). The subfamily
`i ↦ Z_{m'+k+i}` is a realization of M1 Covariance at level `m'+k`, `X_{m'+k}` is `J_{m'+k,n-k}B` plus
its `Z_{m'+k,n-k}` (`Covariance.Zsum`), and the variances of `Z_{m'+k,n-k}` (`covMulti`) are at most
`n C_U T^{2n}`. Arithmetic: `j ≤ Ch log β`, and a constant is at most a power of `log β`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.ThirdGauge

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- Row and column sums of `J_ℓ` and the bound of `Γ_ℓ` (M1 Uniform). -/
theorem setupJ (hU : _root_.YMFlow.Uniform.Stmt N ε K) : ∃ T CU : ℝ, 1 ≤ T ∧ 0 < CU ∧
    (∀ ℓ f, ∑' g, ENNReal.ofReal |Jseq K.params ℓ f g| ≤ ENNReal.ofReal T) ∧
    (∀ ℓ g, ∑' f, ENNReal.ofReal |Jseq K.params ℓ f g| ≤ ENNReal.ofReal T) ∧
    (∀ ℓ e e', |Gseq K.params ℓ e e'| ≤ CU) := by
  obtain ⟨c, C, hc, hC, hm⟩ := hU
  have hb : 1 ≤ K.b := by have := K.three_le_b; omega
  set T := max (Lib.Series.bigB c C 0).toReal 1
  have hB : Lib.Series.bigB c C 0 ≤ ENNReal.ofReal T := by
    rw [← ENNReal.ofReal_toReal (Lib.Series.bigB_ne_top hc C 0)]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hK : ∀ ℓ, Lib.Resolvent.KDecay (Jseq K.params ℓ) K.b c C := fun ℓ f e => (hm ℓ).2.1 f e
  refine ⟨T, C, le_max_right _ _, hC, fun ℓ f => (Lib.Resolvent.row_sum_le (hK ℓ) hb hc hC.le f).trans hB,
    fun ℓ g => (Lib.Resolvent.col_sum_le (hK ℓ) hc hC.le g).trans hB, fun ℓ e e' => ?_⟩
  refine ((hm ℓ).1 e e').trans ?_
  have : Real.exp (-(c * (ldist e e' : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.2 (by have : (0 : ℝ) ≤ ldist e e' := Nat.cast_nonneg _; nlinarith)
  nlinarith

/-- `|(KB)_f| ≤ R M` if the row of `K` at `f` has sum at most `R` and `|B| ≤ M`. -/
theorem norm_act_le' {Kn : Kern} {B : Field ℤ (Lie N)} {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hB : ∀ g, ‖B g‖ ≤ M) {f : Link ℤ} (hrow : ∑' g, ENNReal.ofReal |Kn f g| ≤ ENNReal.ofReal R) :
    ‖Kn.act B f‖ ≤ R * M := by
  have h1 : ‖Kn.act B f‖ₑ ≤ ENNReal.ofReal R * ENNReal.ofReal M := by
    refine (Lib.Resolvent.enorm_act_le Kn B f).trans ?_
    calc ∑' g, ENNReal.ofReal |Kn f g| * ‖B g‖ₑ ≤ ∑' g, ENNReal.ofReal |Kn f g| * ENNReal.ofReal M :=
          ENNReal.tsum_le_tsum fun g => by
            gcongr; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hB g)
      _ = (∑' g, ENNReal.ofReal |Kn f g|) * ENNReal.ofReal M := ENNReal.tsum_mul_right
      _ ≤ _ := by gcongr
  rw [← ENNReal.ofReal_mul hR, ← ofReal_norm] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1

theorem row_jmulti_real {p : BlockParams} {T : ℝ} (hT : 1 ≤ T)
    (hJ : ∀ ℓ f, ∑' g, ENNReal.ofReal |Jseq p ℓ f g| ≤ ENNReal.ofReal T) (L i : ℕ) (f : Link ℤ) :
    ∑' g, ENNReal.ofReal |Jmulti p L i f g| ≤ ENNReal.ofReal (T ^ i) := by
  rw [ENNReal.ofReal_pow (by linarith)]; exact row_jmulti hJ L i f

theorem col_jmulti_real {p : BlockParams} {T : ℝ} (hT : 1 ≤ T)
    (hJ : ∀ ℓ g, ∑' f, ENNReal.ofReal |Jseq p ℓ f g| ≤ ENNReal.ofReal T) (L i : ℕ) (g : Link ℤ) :
    ∑' f, ENNReal.ofReal |Jmulti p L i f g| ≤ ENNReal.ofReal (T ^ i) := by
  rw [ENNReal.ofReal_pow (by linarith)]; exact col_jmulti hJ L i g

/-- The variances of `Z_{L,n}`: `|covMulti(f,f)| ≤ n C_U T^{2n}`. -/
theorem abs_covMulti_le {p : BlockParams} {T CU : ℝ} (hT : 1 ≤ T) (hCU : 0 ≤ CU)
    (hJ : ∀ ℓ f, ∑' g, ENNReal.ofReal |Jseq p ℓ f g| ≤ ENNReal.ofReal T)
    (hG : ∀ ℓ e e', |Gseq p ℓ e e'| ≤ CU) (L n : ℕ) (f : Link ℤ) :
    |covMulti p L n f f| ≤ n * CU * T ^ (2 * n) := by
  have key : ∀ i, ENNReal.ofReal |∑' g, ∑' g', Jmulti p L i f g * Gseq p (L + i) g g' * Jmulti p L i f g'|
      ≤ ENNReal.ofReal (CU * T ^ (2 * i)) := by
    intro i
    rw [← Real.enorm_eq_ofReal_abs]
    refine enorm_tsum_le_tsum_enorm.trans ?_
    calc ∑' g, ‖∑' g', Jmulti p L i f g * Gseq p (L + i) g g' * Jmulti p L i f g'‖ₑ
        ≤ ∑' g, ∑' g', ENNReal.ofReal |Jmulti p L i f g| *
            (ENNReal.ofReal CU * ENNReal.ofReal |Jmulti p L i f g'|) :=
          ENNReal.tsum_le_tsum fun g => enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun g' => by
            rw [enorm_mul, enorm_mul, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
              Real.enorm_eq_ofReal_abs, mul_assoc]
            gcongr; exact hG _ g g')
      _ = (∑' g, ENNReal.ofReal |Jmulti p L i f g|) * (ENNReal.ofReal CU *
            ∑' g', ENNReal.ofReal |Jmulti p L i f g'|) := by
          simp_rw [ENNReal.tsum_mul_left]; rw [ENNReal.tsum_mul_right]
      _ ≤ ENNReal.ofReal (T ^ i) * (ENNReal.ofReal CU * ENNReal.ofReal (T ^ i)) := by
          gcongr <;> exact row_jmulti_real hT hJ L i f
      _ = ENNReal.ofReal (CU * T ^ (2 * i)) := by
          rw [← ENNReal.ofReal_mul hCU, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have h2 : ∀ i ∈ Finset.range n,
      |∑' g, ∑' g', Jmulti p L i f g * Gseq p (L + i) g g' * Jmulti p L i f g'| ≤
        CU * T ^ (2 * n) := fun i hi => by
    have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (key i)
    refine h3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT ?_) hCU)
    have := Finset.mem_range.1 hi; omega
  unfold covMulti
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h2).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- The subfamily `i ↦ Z_{m'+k+i}`, `i < n - k`, is a realization of M1 Covariance at level `m'+k`. -/
theorem realization_sub {p : BlockParams} {m' n : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {Z : ℕ → Ω₀ → Field ℤ (Lie N)} (hZ : IsLevelFamily p m' n P Z) {k : ℕ} (hk : k ≤ n) :
    _root_.YMFlow.Covariance.Realization p (m' + k) (n - k) P (fun i : Fin (n - k) => Z (k + i)) := by
  refine ⟨hZ.1, ?_, fun i => ?_⟩
  · have hg : Function.Injective fun i : Fin (n - k) => (⟨k + i, by omega⟩ : Fin n) :=
      fun a b h => Fin.ext (by simpa using congrArg Fin.val h)
    exact Kernel.iIndepFun.precomp hg hZ.2.1
  · have h := hZ.2.2 ⟨k + i, by omega⟩
    simp only at h
    rwa [← add_assoc] at h

/-- `X_{m'+k} = J_{m'+k,n-k}B + Z_{m'+k,n-k}`. -/
theorem telescopeField_eq (p : BlockParams) (m' n : ℕ) (B : Field ℤ (Lie N)) {Ω₀ : Type}
    (Z : ℕ → Ω₀ → Field ℤ (Lie N)) (k : ℕ) (ω : Ω₀) :
    telescopeField p m' n B Z k ω = (Jmulti p (m' + k) (n - k)).act B +
      _root_.YMFlow.Covariance.Zsum p (m' + k) (fun i : Fin (n - k) => Z (k + i)) ω := by
  unfold telescopeField _root_.YMFlow.Covariance.Zsum
  congr 1
  funext e
  exact Finset.sum_range (fun i => (Jmulti p (m' + k) i).act (Z (k + i) ω) e)

end YMFlow.M2.Proofs.ThirdGauge
