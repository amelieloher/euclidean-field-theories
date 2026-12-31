module

public import YMFlow.M2.Proofs.KmAll.Lim1
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc30
import YMFlow.Lib.Taylor.Taylor12
import YMFlow.Lib.Torus.Torus06

/-!
# KmAll: the limits `K_∞`, `Ĝ_∞` satisfy (i), (ii), the rates, and `(K_∞)' = K_∞`

For every pair of limits (S6 `IsKinf`, `IsGhatInf`): the bounds of (i) and (ii) pass to the limit
(closed bounds, convergence of the symbols), `C_∞ = ΠĜ_∞Π` by the uniqueness of the transverse inverse
(`transInvMat_unique`, from `ΠĜ_mΠK̂_m = Π`), the entries of `Ĝ_∞` are integrable (`Ĝ_0` plus a bounded
measurable function), the norm is lower semicontinuous (rates), and `(K_∞)' = K_∞` by the Lipschitz
bound of Statement 4.9(v) (`Fluctuation.PartV`): `|K_∞'(e,e') - K_{m+1}(e,e')| ≤ C_F‖K_∞ - K_m‖_ν → 0`
(06:258-260).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.KmAll

open YMFlow Matrix Filter Topology MeasureTheory
open scoped ComplexOrder MatrixOrder ENNReal

namespace Hyp

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} (H : Hyp K) {Kinf : Kern}
  {G : (Dir → ℝ) → Matrix Dir Dir ℂ}

include H in
theorem kinf_rate (hK : IsKinf K.params Kinf) (m : ℕ) :
    (Kseq K.params m - Kinf).wnorm H.ν ≤ ENNReal.ofReal (H.C * ((K.b : ℝ)⁻¹) ^ m) := by
  refine wnorm_le_of_tendsto (F := fun n => Kseq K.params m - Kseq K.params (m + n))
    (mul_nonneg H.hC.le (pow_nonneg hβ0 m)) (fun e e' => ?_) (fun n => ?_)
  · exact tendsto_const_nhds.sub (tendsto_shift (hK e e') m)
  · rw [wnorm_sub_comm]; exact H.kseq_rate m n

include H in
theorem kinf_decay (hK : IsKinf K.params Kinf) : Decay Kinf H.Cs H.νs := fun e e' =>
  le_of_tendsto' ((hK e e').abs) fun m => (H.strip m).2 e e'

include H in
theorem kinf_class (hK : IsKinf K.params Kinf) : InClass H.c H.ν Kinf := by
  refine ⟨fun e e' => ?_, fun v e e' => ?_, ?_, fun A => ?_⟩
  · refine tendsto_nhds_unique (hK e e') ?_
    simpa [(H.body _).2.1.1 e' e] using hK e' e
  · refine tendsto_nhds_unique (hK _ _) ?_
    simpa [(H.body _).2.1.2.1 v e e'] using hK e e'
  · exact wnorm_le_of_tendsto (inv_nonneg.2 H.hc.le) hK fun m => (H.body m).2.1.2.2.1
  · have ht : Tendsto (fun m => (Kseq K.params m).quad A) atTop (𝓝 (Kinf.quad A)) := by
      unfold Kern.quad
      exact tendsto_finsetSum _ fun e _ => tendsto_finsetSum _ fun e' _ =>
        ((hK e e').const_mul _).mul_const _
    exact ⟨ge_of_tendsto' ht fun m => ((H.body m).2.1.2.2.2 A).1,
      le_of_tendsto' ht fun m => ((H.body m).2.1.2.2.2 A).2⟩

include H in
theorem kinf_symbol (hK : IsKinf K.params Kinf) (k : Dir → ℝ) :
    Tendsto (fun m => (Kseq K.params m).symbolK k) atTop (𝓝 (Kinf.symbolK k)) :=
  tendsto_symbolK H.hνs hK (fun n => (H.strip n).2) k

include H in
theorem kinf_sym (hK : IsKinf K.params Kinf) (k : Dir → ℝ) :
    (H.c : ℂ) • symbolK0 k ≤ Kinf.symbolK k ∧ Kinf.symbolK k ≤ (H.C : ℂ) • symbolK0 k ∧
      mnorm (Kinf.symbolK k - symbolK0 k) ≤ H.C * kEuc k ^ 4 :=
  ⟨le_of_tendsto_loewner (H.kinf_symbol hK k) fun m => (H.sym m k).1,
    ge_of_tendsto_loewner (H.kinf_symbol hK k) fun m => (H.sym m k).2.1,
    mnorm_le_of_tendsto ((H.kinf_symbol hK k).sub tendsto_const_nhds) fun m => (H.sym m k).2.2⟩

theorem hb0' : K.b ≠ 0 := by have := K.three_le_b; omega

omit H in
theorem g_tendsto (hG : IsGhatInf K.params G) {k : Dir → ℝ} (hk : hsq k ≠ 0) :
    Tendsto (fun m => Ghat K.b K.r m (realK k)) atTop (𝓝 (G k)) :=
  hG k fun m => indm_of_hsq hb0' m hk

include H in
theorem g_rate (hG : IsGhatInf K.params G) (m : ℕ) {k : Dir → ℝ} (hk : hsq k ≠ 0) :
    mnorm (G k - Ghat K.b K.r m (realK k)) ≤ H.C * ((K.b : ℝ)⁻¹) ^ (2 * m) :=
  mnorm_le_of_tendsto ((tendsto_shift_m (g_tendsto hG hk) m).sub tendsto_const_nhds)
    fun n => H.ghat_rate' m n hk

include H in
theorem g_bounds (hG : IsGhatInf K.params G) {k : Dir → ℝ} (hk : hsq k ≠ 0) :
    (H.c : ℂ) • (((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) ≤ G k ∧
      G k ≤ (H.C : ℂ) • (((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) ∧
      mnorm (G k - ((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) ≤ H.C := by
  have ht := g_tendsto hG hk
  exact ⟨le_of_tendsto_loewner ht fun m => ((H.body m).1 k hk).2.1,
    ge_of_tendsto_loewner ht fun m => ((H.body m).1 k hk).2.2.1,
    mnorm_le_of_tendsto (ht.sub tendsto_const_nhds) fun m => ((H.body m).1 k hk).2.2.2⟩

include H in
theorem kinf_tinv (hK : IsKinf K.params Kinf) (hG : IsGhatInf K.params G) {k : Dir → ℝ}
    (hk : hsq k ≠ 0) : Kinf.transInv k = piK k * G k * piK k := by
  have hv := Lib.Misc.hvec_ne_of_hsq hk
  obtain ⟨s1, s2, -⟩ := H.kinf_sym hK k
  obtain ⟨hY, hY', -, hu⟩ := sym_of_bounds hv H.hc s1 s2
  have hX : (piK k * G k * piK k) *ᵥ hvec k = 0 := by
    rw [← mulVec_mulVec, piK, Lib.Torus.piOf_mulVec_self, mulVec_zero]
  have hXY : piK k * G k * piK k * Kinf.symbolK k = piK k := by
    have ht : Tendsto (fun m => piK k * Ghat K.b K.r m (realK k) * piK k *
        (Kseq K.params m).symbolK k) atTop (𝓝 (piK k * G k * piK k * Kinf.symbolK k)) :=
      ((tendsto_const_nhds.mul (g_tendsto hG hk)).mul tendsto_const_nhds).mul
        (H.kinf_symbol hK k)
    have hc : (fun m => piK k * Ghat K.b K.r m (realK k) * piK k * (Kseq K.params m).symbolK k) =
        fun _ => piK k := funext fun m => by
      rw [← ((H.body m).1 k hk).1]
      exact (tinv_of_bounds hv H.hc (H.sym m k).1 (H.sym m k).2.1).2.1
    rw [hc] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  exact (transInvMat_unique hv hY hY' hu hX hXY).symm

include H in
theorem g_integrable (hG : IsGhatInf K.params G) (i j : Dir) :
    IntegrableOn (fun k => G k i j) kbox := by
  haveI : IsFiniteMeasure (volume.restrict kbox) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Lib.Taylor.volume_kbox_lt_top⟩
  have hae : ∀ᵐ k ∂(volume.restrict kbox), hsq k ≠ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, Lib.Misc.ae_ne_zero_kbox] with k hk hk0
    exact (Lib.Misc.hsq_pos_of_ne (Lib.Misc.hvec_ne_zero hk hk0)).ne'
  have hm : AEStronglyMeasurable (fun k => G k i j) (volume.restrict kbox) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => (H.po n i j).aestronglyMeasurable) ?_
    filter_upwards [hae] with k hk
    exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (g_tendsto hG hk) i) j
  refine Integrable.mono' ((H.po 0 i j).norm.add (integrable_const H.C)) hm ?_
  filter_upwards [hae] with k hk
  have h1 := (Lib.Misc.norm_entry_le_mnorm _ i j).trans (H.g_rate hG 0 hk)
  simp only [pow_zero, mul_one, Matrix.sub_apply, mul_zero] at h1
  have h2 := norm_sub_norm_le (G k i j) (Ghat K.b K.r 0 (realK k) i j)
  simp only [Pi.add_apply]
  linarith

include H in
theorem kinf_symInv (hK : IsKinf K.params Kinf) : Kinf.SymInv := fun σ => by
  funext e e'
  refine tendsto_nhds_unique ((hK _ _).const_mul _) ?_
  have := hK e e'
  refine this.congr fun m => ?_
  have h := congrFun (congrFun ((H.km m).1 σ) e) e'
  rw [← h]
  rfl

include H in
theorem kinf_maxwell (hK : IsKinf K.params Kinf) : Kinf.HasMaxwell 1 := by
  refine ⟨(H.kinf_decay hK).summable_z H.hνs, H.C + H.Hs + 20, fun k => ?_⟩
  rw [Complex.ofReal_one, one_smul]
  have hE := Lib.Misc.kEuc_nonneg k
  have hC := H.hC
  have hHs := H.hHs
  by_cases h1 : kEuc k ≤ 1
  · calc _ ≤ H.C * kEuc k ^ 4 := (H.kinf_sym hK k).2.2
      _ ≤ H.C * kEuc k ^ 3 := by
          refine mul_le_mul_of_nonneg_left ?_ hC.le
          nlinarith [pow_nonneg hE 3]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hE 3)
  · push Not at h1
    have h3 : 1 ≤ kEuc k ^ 3 := one_le_pow₀ h1.le
    have h4 := (H.kinf_decay hK).mnorm_symbol_le H.hνs k
    calc _ ≤ mnorm (Kinf.symbolK k) + mnorm (symbolK0 k) := Lib.Misc.mnorm_sub _ _
      _ ≤ H.Hs + 20 := add_le_add h4 (Lib.Misc.mnorm_K0_le k)
      _ ≤ (H.C + H.Hs + 20) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by linarith)

include H in
/-- **`Body` for the limits.** -/
theorem body_inf (hK : IsKinf K.params Kinf) (hG : IsGhatInf K.params G) :
    M2.KmAll.Body H.c H.ν H.C Kinf G := by
  have hd : Decay Kinf H.Cs (8 * H.ν) := by rw [H.h8ν]; exact H.kinf_decay hK
  refine body_of H.hc H.hν (fun k hk => ⟨H.kinf_tinv hK hG hk, H.g_bounds hG hk⟩)
    (H.kinf_class hK) hd H.le_C_Cs (by rw [H.h8ν]; exact H.le_C_exp) (by rw [H.h8ν]; exact H.le_C_Hs)
    (H.kinf_sym hK) (H.kinf_symInv hK) (H.kinf_maxwell hK)
    (integrable_tinv (H.g_integrable hG) fun k hk hk0 =>
      H.kinf_tinv hK hG (Lib.Misc.hsq_pos_of_ne (Lib.Misc.hvec_ne_zero hk hk0)).ne')

include H in
/-- **`(K_∞)' = K_∞`.** -/
theorem kinf_prime (hF : Fluctuation.Stmt N ε K) (hK : IsKinf K.params Kinf) :
    Kinf.prime K.params = Kinf := by
  obtain ⟨cF, CF, hcF, hFb⟩ := hF H.c H.ν H.hc H.hc1 H.hν
  have hV := (hFb Kinf (H.kinf_class hK)).2.2.2.2.1
  have hb : ∀ m (e e' : Link ℤ), |(Kinf.prime K.params - Kseq K.params (m + 1)) e e'| ≤
      |CF| * (H.C * ((K.b : ℝ)⁻¹) ^ m) := fun m e e' => by
    have h1 := (hV (Kseq K.params m) (H.body m).2.1).2.2
    rw [wnorm_sub_comm Kinf] at h1
    have h2 : (Kinf.prime K.params - (Kseq K.params m).prime K.params).wnorm cF ≤
        ENNReal.ofReal (|CF| * (H.C * ((K.b : ℝ)⁻¹) ^ m)) := by
      refine h1.trans ?_
      rw [ENNReal.ofReal_mul (abs_nonneg _)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_abs_self _)) (H.kinf_rate hK m)
    exact abs_le_of_wnorm hcF.le (by have := H.hC; positivity) h2 e e'
  funext e e'
  have t1 : Tendsto (fun m => Kseq K.params (m + 1) e e') atTop (𝓝 (Kinf e e')) :=
    (tendsto_add_atTop_iff_nat 1).2 (hK e e')
  have t0 : Tendsto (fun m => |CF| * (H.C * ((K.b : ℝ)⁻¹) ^ m)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).const_mul H.C).const_mul |CF|
  have t2 : Tendsto (fun m => Kseq K.params (m + 1) e e') atTop (𝓝 (Kinf.prime K.params e e')) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) t0
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact hb m e e'
  exact tendsto_nhds_unique t2 t1

end Hyp

end YMFlow.M2.Proofs.KmAll
