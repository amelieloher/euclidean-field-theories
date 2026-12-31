module

public import YMFlow.M2.Proofs.ThirdGauge.Setup
import YMFlow.Lib.Gaussian.Gaussian05
public import YMFlow.Lib.Laplace.Laplace02
import YMFlow.Lib.Laplace.Laplace04
import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Resolvent.Resolvent03

/-!
# x.thirdgauge: (e.growth) and the domain of the fields `X_k` (10:273-278)

"The components of `X_k` have mean at most `C^j(log β_m)^D` and standard deviation at most `C^j` …
So by Lemma l.localisation(iii) there is `D'`, depending only on `D`, such that for all `k` and all links
`f` … (e.growth)" and "By the Borel–Cantelli lemma `X_k` has at most polynomial growth almost surely".
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.ThirdGauge

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The mean part of `X_{m'+k}`: `|J_{L,i}B| ≤ T (log β_m)^{a+D}` for `i ≤ j`. -/
theorem norm_mean_le {T : ℝ} (hT : 1 ≤ T)
    (hJ : ∀ ℓ f, ∑' g, ENNReal.ofReal |Jseq K.params ℓ f g| ≤ ENNReal.ofReal T) {β : ℝ} (hβ : 3 ≤ β)
    {j : ℕ} (hj : IsHalvingDepth K.b β j) {D : ℝ} {B : Field ℤ (Lie N)}
    (hB : ∀ f, ‖B f‖ ≤ Real.log β ^ D) (L i : ℕ) (hi : i ≤ j) (f : Link ℤ) :
    ‖(Jmulti K.params L i).act B f‖ ≤ T * Real.log β ^ (Lib.Laplace.aOf K T + D) := by
  have hl := Lib.Laplace.log_pos_of_three hβ
  have h1 := norm_act_le' (Real.rpow_nonneg hl.le D) (by positivity) hB
    (row_jmulti_real hT hJ L i f)
  refine h1.trans ?_
  calc T ^ i * Real.log β ^ D ≤ T * Real.log β ^ Lib.Laplace.aOf K T * Real.log β ^ D :=
        mul_le_mul_of_nonneg_right (Lib.Laplace.pow_le_of_halving hβ hj hT hi) (Real.rpow_nonneg hl.le D)
    _ = T * Real.log β ^ (Lib.Laplace.aOf K T + D) := by rw [mul_assoc, Lib.Laplace.log_rpow_add hβ]

/-- The variances of `Z_{L,i}`: `|covMulti(f,f)| ≤ Ch C_U T² (log β_m)^{1+2a}` for `i ≤ j`. -/
theorem abs_cov_le {T CU : ℝ} (hT : 1 ≤ T) (hCU : 0 ≤ CU)
    (hJ : ∀ ℓ f, ∑' g, ENNReal.ofReal |Jseq K.params ℓ f g| ≤ ENNReal.ofReal T)
    (hG : ∀ ℓ e e', |Gseq K.params ℓ e e'| ≤ CU) {β : ℝ} (hβ : 3 ≤ β)
    {j : ℕ} (hj : IsHalvingDepth K.b β j) (L i : ℕ) (hi : i ≤ j) (f : Link ℤ) :
    |covMulti K.params L i f f| ≤ Lib.Laplace.Ch * CU * T ^ 2 * Real.log β ^ (1 + 2 * Lib.Laplace.aOf K T) := by
  have hl := Lib.Laplace.log_pos_of_three hβ
  have hj' := Lib.Laplace.halving_le_log K.three_le_b hβ hj
  have hpow := Lib.Laplace.pow_le_of_halving hβ hj hT hi
  have hTi : 0 ≤ T ^ i := by positivity
  have hCh : 0 ≤ Lib.Laplace.Ch := by unfold Lib.Laplace.Ch; have := Lib.Laplace.log_pos_of_three (le_refl (3 : ℝ)); positivity
  refine (abs_covMulti_le hT hCU hJ hG L i f).trans ?_
  have e1 : T ^ (2 * i) = (T ^ i) ^ 2 := by ring
  have e2 : Real.log β ^ (1 + 2 * Lib.Laplace.aOf K T) = Real.log β * (Real.log β ^ Lib.Laplace.aOf K T) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le, ← Real.rpow_one_add' hl.le (by
      have := Lib.Laplace.aOf_nonneg K hT; push_cast; linarith)]
    push_cast; ring_nf
  rw [e1, e2]
  have hi' : (i : ℝ) ≤ Lib.Laplace.Ch * Real.log β := (Nat.cast_le.2 hi).trans hj'
  have h3 : (T ^ i) ^ 2 ≤ (T * Real.log β ^ Lib.Laplace.aOf K T) ^ 2 := pow_le_pow_left₀ hTi hpow 2
  calc (i : ℝ) * CU * (T ^ i) ^ 2 ≤ (Lib.Laplace.Ch * Real.log β) * CU * (T * Real.log β ^ Lib.Laplace.aOf K T) ^ 2 := by
        gcongr
    _ = _ := by ring

variable {u cdec Cdec : ℝ} {C2 C3 : ℝ → ℝ → ℝ}

/-- The data of (e.growth): the field `X_{m'+k}` is the sum of a field bounded by `(log β_L)^{D₁}` and a
centred Gaussian field with variances at most `(log β_L)^{2D₁}`, for `D₁ ≥ D0Of - 2`. -/
theorem growth_data {T CU : ℝ} (hT : 1 ≤ T) (hCU : 0 < CU)
    (hJ : ∀ ℓ f, ∑' g, ENNReal.ofReal |Jseq K.params ℓ f g| ≤ ENNReal.ofReal T)
    (hG : ∀ ℓ e e', |Gseq K.params ℓ e e'| ≤ CU) {D D₁ : ℝ} (hD : 0 ≤ D) (hD₁ : Lib.Laplace.D0Of K T CU D - 2 ≤ D₁)
    (Dt : ContractionData K u cdec Cdec C2 C3) {m : ℕ} (hm : m ≤ Dt.M) {j : ℕ}
    (hj : IsHalvingDepth K.b (Dt.βs m) j) {m' : ℕ} (hm' : m' = m - j) {B : Field ℤ (Lie N)}
    (hB : ∀ f, ‖B f‖ ≤ Real.log (Dt.βs m) ^ D) {k : ℕ} (hk : k ≤ m - m') :
    (∀ f, ‖(Jmulti K.params (m' + k) (m - m' - k)).act B f‖ ≤ Real.log (Dt.βs (m' + k)) ^ D₁) ∧
      ∀ f, |covMulti K.params (m' + k) (m - m' - k) f f| ≤ Real.log (Dt.βs (m' + k)) ^ (2 * D₁) := by
  have hβ := Dt.hyp.three_le m hm
  have hβL : Dt.βs m ≤ Dt.βs (m' + k) := Lib.Laplace.beta_anti Dt (by omega) hm
  have hβL3 : 3 ≤ Dt.βs (m' + k) := hβ.trans hβL
  have hlog : Real.log (Dt.βs m) ≤ Real.log (Dt.βs (m' + k)) := Real.log_le_log (by linarith) hβL
  have hi : m - m' - k ≤ j := by omega
  have ha := Lib.Laplace.aOf_nonneg K hT
  have hqT := Lib.Laplace.qOf_nonneg T
  have hqV := Lib.Laplace.qOf_nonneg (Lib.Laplace.Ch * CU * T ^ 2)
  unfold Lib.Laplace.D0Of at hD₁
  have hD1 : 1 ≤ D₁ := by linarith
  have hlm := Lib.Gaussian.one_le_log hβ
  refine ⟨fun f => ?_, fun f => ?_⟩
  · refine (norm_mean_le hT hJ hβ hj hB _ _ hi f).trans ?_
    calc T * Real.log (Dt.βs m) ^ (Lib.Laplace.aOf K T + D)
        ≤ Real.log (Dt.βs m) ^ Lib.Laplace.qOf T * Real.log (Dt.βs m) ^ (Lib.Laplace.aOf K T + D) :=
          mul_le_mul_of_nonneg_right (Lib.Laplace.le_log_rpow hβ T le_rfl) (by positivity)
      _ = Real.log (Dt.βs m) ^ (Lib.Laplace.qOf T + (Lib.Laplace.aOf K T + D)) := Lib.Laplace.log_rpow_add hβ
      _ ≤ Real.log (Dt.βs m) ^ D₁ := Lib.Misc.log_rpow_mono hβ (by linarith)
      _ ≤ Real.log (Dt.βs (m' + k)) ^ D₁ := Real.rpow_le_rpow (by linarith) hlog (by linarith)
  · refine (abs_cov_le hT hCU.le hJ hG hβ hj _ _ hi f).trans ?_
    calc Lib.Laplace.Ch * CU * T ^ 2 * Real.log (Dt.βs m) ^ (1 + 2 * Lib.Laplace.aOf K T)
        ≤ Real.log (Dt.βs m) ^ Lib.Laplace.qOf (Lib.Laplace.Ch * CU * T ^ 2) * Real.log (Dt.βs m) ^ (1 + 2 * Lib.Laplace.aOf K T) :=
          mul_le_mul_of_nonneg_right (Lib.Laplace.le_log_rpow hβ _ le_rfl) (by positivity)
      _ = Real.log (Dt.βs m) ^ (Lib.Laplace.qOf (Lib.Laplace.Ch * CU * T ^ 2) + (1 + 2 * Lib.Laplace.aOf K T)) := Lib.Laplace.log_rpow_add hβ
      _ ≤ Real.log (Dt.βs m) ^ (2 * D₁) := Lib.Misc.log_rpow_mono hβ (by linarith)
      _ ≤ Real.log (Dt.βs (m' + k)) ^ (2 * D₁) := Real.rpow_le_rpow (by linarith) hlog (by linarith)

/-- **(e.growth)** for one choice of the data, with the constant of l.localisation `Tail`. -/
theorem growth_core (hL : _root_.YMFlow.M2.Localisation.Stmt N ε K)
    (hU : _root_.YMFlow.Uniform.Stmt N ε K) (hC : _root_.YMFlow.Covariance.Stmt N ε K) :
    ∃ T CU : ℝ, 1 ≤ T ∧ 0 < CU ∧ ∀ (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) (D : ℝ), 1 ≤ D →
      ∀ D' : ℝ, Lib.Laplace.D0Of K T CU D ≤ D' → ∀ w : ℝ, 0 ≤ w → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m ≤ Dt.M, ∀ j : ℕ,
        IsHalvingDepth K.b (Dt.βs m) j → ∀ m' : ℕ, m' = m - j → ∀ B : Field ℤ (Lie N),
        (∀ f, ‖B f‖ ≤ Real.log (Dt.βs m) ^ D) →
        ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P : Measure Ω₀) (Z : ℕ → Ω₀ → Field ℤ (Lie N)),
          IsLevelFamily K.params m' (m - m') P Z → ∀ k ≤ m - m', ∀ f : Link ℤ,
            P {ω | ENNReal.ofReal (Real.log (Dt.βs (m' + k)) ^ D') <
                weightedSup (telescopeField K.params m' (m - m') B Z k ω) f D'} ≤
              ENNReal.ofReal (C * Dt.βs m ^ (-w)) := by
  obtain ⟨T, CU, hT, hCU, hJr, -, hG⟩ := setupJ hU
  obtain ⟨Ccov, -, hCov⟩ := hC
  refine ⟨T, CU, hT, hCU, fun u cdec Cdec C2 C3 D hD D' hD' w hw => ?_⟩
  have ha := Lib.Laplace.aOf_nonneg K hT
  have hqT := Lib.Laplace.qOf_nonneg T
  have hqV := Lib.Laplace.qOf_nonneg (Lib.Laplace.Ch * CU * T ^ 2)
  have hD1 : 1 ≤ D' - 2 := by unfold Lib.Laplace.D0Of at hD'; linarith
  obtain ⟨CT, hCT⟩ := hL.2.2.2.2.2.1 u cdec Cdec C2 C3 (D' - 2) hD1 w hw
  refine ⟨max CT 0, le_max_right _ _, fun Dt m hm j hj m' hm' B hB Ω₀ _ P Z hZ k hk f => ?_⟩
  obtain ⟨hA, hV⟩ := growth_data hT hCU hJr hG (D₁ := D' - 2) (by linarith) (by linarith) Dt hm hj hm' hB hk
  have hreal := realization_sub hZ hk
  have hbody := (hCov (m' + k) (m - m' - k)).2 Ω₀ P _ hreal
  have hgauss := hbody.2.1
  have hβ := Dt.hyp.three_le m hm
  have hβL : Dt.βs m ≤ Dt.βs (m' + k) := Lib.Laplace.beta_anti Dt (by omega) hm
  have hwA : weightedSup ((Jmulti K.params (m' + k) (m - m' - k)).act B) f (D' - 2) ≤
      ENNReal.ofReal (Real.log (Dt.βs (m' + k)) ^ (D' - 2)) :=
    Lib.Resolvent.weightedSup_le_of_bdd hA f (by linarith)
  have hΓ : ∀ (f : Link ℤ) (a : LieIdx N),
      scalarCov (covMulti K.params (m' + k) (m - m' - k)) (f, a) (f, a) ≤
      Real.log (Dt.βs (m' + k)) ^ (2 * (D' - 2)) := fun f a => by
    simp only [scalarCov, if_true]
    exact (le_abs_self _).trans (hV f)
  have h := hCT Dt (m' + k) (by omega) f _ hwA Ω₀ P _ _ hZ.1 hgauss hΓ
  rw [sub_add_cancel] at h
  simp_rw [telescopeField_eq]
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : Dt.βs (m' + k) ^ (-w) ≤ Dt.βs m ^ (-w) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hβL (by linarith)
  have h2 : 0 ≤ Dt.βs (m' + k) ^ (-w) := Real.rpow_nonneg (by linarith) _
  calc CT * Dt.βs (m' + k) ^ (-w) ≤ max CT 0 * Dt.βs (m' + k) ^ (-w) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) h2
    _ ≤ max CT 0 * Dt.βs m ^ (-w) := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)

/-- **`Growth`** (e.growth). -/
theorem growth (hL : _root_.YMFlow.M2.Localisation.Stmt N ε K)
    (hU : _root_.YMFlow.Uniform.Stmt N ε K) (hC : _root_.YMFlow.Covariance.Stmt N ε K) :
    ThirdGauge.Growth N ε K := by
  obtain ⟨T, CU, -, -, h⟩ := growth_core hL hU hC
  intro u cdec Cdec C2 C3 D hD
  refine ⟨Lib.Laplace.D0Of K T CU D, fun D' hD' w hw => ?_⟩
  obtain ⟨C, -, hC⟩ := h u cdec Cdec C2 C3 D hD D' hD' w hw
  exact ⟨C, hC⟩

/-- **`Domain`**: the sums defining `X_k` converge, and `X_k` has at most polynomial growth almost surely. -/
theorem domain (hU : _root_.YMFlow.Uniform.Stmt N ε K) (hC : _root_.YMFlow.Covariance.Stmt N ε K) :
    ThirdGauge.Domain N ε K := by
  obtain ⟨T, CU, hT, hCU, hJr, -, hG⟩ := setupJ hU
  obtain ⟨Ccov, -, hCov⟩ := hC
  intro u cdec Cdec C2 C3 D hD Dt m hm j hj m' hm' B hB Ω₀ _ P Z hZ
  have hβ := Dt.hyp.three_le m hm
  set M := Real.log (Dt.βs m) ^ D
  have hM : 0 ≤ M := Real.rpow_nonneg (Lib.Laplace.log_pos_of_three hβ).le D
  have hbody : ∀ k, k ≤ m - m' → _root_.YMFlow.Covariance.Body K.params Ccov (m' + k) (m - m' - k) P
      (fun i : Fin (m - m' - k) => Z (k + i)) := fun k hk =>
    (hCov (m' + k) (m - m' - k)).2 Ω₀ P _ (realization_sub hZ hk)
  refine ⟨fun k _ f => ?_, ?_, ?_⟩
  · have hrow := row_jmulti_real hT hJr (m' + k) (m - m' - k) f
    refine Summable.of_enorm (ne_top_of_le_ne_top (b := ENNReal.ofReal (T ^ (m - m' - k)) *
      ENNReal.ofReal M) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ?_)
    calc ∑' g, ‖‖Jmulti K.params (m' + k) (m - m' - k) f g • B g‖‖ₑ
        = ∑' g, ENNReal.ofReal |Jmulti K.params (m' + k) (m - m' - k) f g| * ‖B g‖ₑ :=
          tsum_congr fun g => by rw [enorm_norm, enorm_smul, Real.enorm_eq_ofReal_abs]
      _ ≤ ∑' g, ENNReal.ofReal |Jmulti K.params (m' + k) (m - m' - k) f g| * ENNReal.ofReal M :=
          ENNReal.tsum_le_tsum fun g => by
            gcongr; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hB g)
      _ = (∑' g, ENNReal.ofReal |Jmulti K.params (m' + k) (m - m' - k) f g|) * ENNReal.ofReal M :=
          ENNReal.tsum_mul_right
      _ ≤ ENNReal.ofReal (T ^ (m - m' - k)) * ENNReal.ofReal M := by gcongr
  · have hk : ∀ k, ∀ᵐ ω ∂P, k ≤ m - m' → ∀ i < m - m' - k, ∀ f : Link ℤ,
        Summable fun g => |Jmulti K.params (m' + k) i f g| * ‖Z (k + i) ω g‖ := by
      intro k
      by_cases hk : k ≤ m - m'
      · filter_upwards [(hbody k hk).1] with ω hω _ i hi f
        exact hω ⟨i, hi⟩ f
      · exact Filter.Eventually.of_forall fun ω h => absurd h hk
    filter_upwards [ae_all_iff.2 hk] with ω hω k hk' i hi f
    exact hω k hk' i hi f
  · have hk : ∀ k, ∀ᵐ ω ∂P, k ≤ m - m' →
        HasPolyGrowth (telescopeField K.params m' (m - m') B Z k ω) := by
      intro k
      by_cases hk : k ≤ m - m'
      · haveI := hZ.1
        have hA : ∀ f, ‖(Jmulti K.params (m' + k) (m - m' - k)).act B f‖ ≤ T ^ (m - m' - k) * M :=
          fun f => norm_act_le' hM (by positivity) hB (row_jmulti_real hT hJr _ _ f)
        have hV : ∀ (f : Link ℤ) (a : LieIdx N),
            scalarCov (covMulti K.params (m' + k) (m - m' - k)) (f, a) (f, a) ≤
              (m - m' - k : ℕ) * CU * T ^ (2 * (m - m' - k)) := fun f a => by
          simp only [scalarCov, if_true]
          exact (le_abs_self _).trans (abs_covMulti_le hT hCU.le hJr hG _ _ f)
        filter_upwards [ae_hasPolyGrowth (hbody k hk).2.1 hV _ hA] with ω hω _
        rwa [telescopeField_eq]
      · exact Filter.Eventually.of_forall fun ω h => absurd h hk
    filter_upwards [ae_all_iff.2 hk] with ω hω k hk'
    exact hω k hk'

end YMFlow.M2.Proofs.ThirdGauge
