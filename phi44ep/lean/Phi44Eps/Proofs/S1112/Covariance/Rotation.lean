module

public import Phi44Eps.Proofs.S1112.Covariance.Correlation
public import Phi44Eps.Statements.S10.Comparison
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Phi44Eps.Proofs.S10.Calculus.Localize
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S10.Calculus.Tests
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals
import Phi44Eps.Proofs.S9.Amplitude.Forms

/-!
# The displacement norm and orthogonal maps

Paper `paper/phi44eps.tex`, line 3891 ("By the symmetries of `Φ` the measure `ρ` is invariant under orthogonal transformations"). The symmetry comes from (e.fix.decay), line 3496, for one critical law and its image under an
orthogonal map `O`: the distance of the two laws contains the norm of the difference of `P_R` and of its image. This module has the two steps that do not use (e.fix.decay):

* the norm bounds the change of the integrals of correlations under `O` (`exists_rotate_bound`);
* the integrals of the correlations of unit tests determine a finite measure (`ext_of_unitTests`).
-/

public section

open Finset MeasureTheory
open scoped ENNReal ContDiff Manifold

namespace Phi44Eps.Proofs.LimitCov

open KernelNorm

/-! ### Test functions as linear combinations of unit tests (from `Phi44Eps/Proofs/S10/Data/Tests.lean`) -/

private theorem exists_jet_bound {f : Space → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) : ∃ A : ℝ, 0 < A ∧ ∀ z, HasJet A f z := by
  have h (k : Fin 3) : ∃ B, ∀ z, ‖iteratedFDeriv ℝ k f z‖ ≤ B :=
    (hf.continuous_iteratedFDeriv (by have := k.2; exact_mod_cast (by omega : (k : ℕ) ≤ 2))).bounded_above_of_compact_support (hc.iteratedFDeriv k)
  choose B hB using h
  refine ⟨1 + ∑ k, |B k|, by positivity, fun z k hk => ?_⟩
  have h1 := single_le_sum (f := fun k => |B k|) (fun _ _ => abs_nonneg _) (mem_univ (⟨k, by omega⟩ : Fin 3))
  have h2 := hB ⟨k, by omega⟩ z
  have h3 := le_abs_self (B ⟨k, by omega⟩)
  dsimp only at h1 h2
  linarith

private theorem exists_unitTests {q : Space → ℝ} (hq : ContDiff ℝ 2 q) (hc : HasCompactSupport q) :
    ∃ (ι : Type) (s : Finset ι) (c : ι → ℝ) (a : ι → Space) (u : ι → Space → ℝ), (∀ j, IsUnitTest (a j) (u j)) ∧ ∀ z, q z = ∑ j ∈ s, c j * u j z := by
  classical
  obtain ⟨s, hs⟩ := hc.isCompact.elim_finite_subcover (fun c : Space => Metric.ball c 1) (fun _ => Metric.isOpen_ball)
    fun z _ => Set.mem_iUnion_of_mem z (Metric.mem_ball_self one_pos)
  have hcover : tsupport q ⊆ ⋃ j : s, Metric.ball (j : Space) 1 := fun z hz => by
    obtain ⟨j, hj, hzj⟩ := Set.mem_iUnion₂.1 (hs hz)
    exact Set.mem_iUnion_of_mem ⟨j, hj⟩ hzj
  obtain ⟨ψ, hψ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, Space)) (isClosed_tsupport q) (fun j : s => Metric.ball (j : Space) 1) (fun _ => Metric.isOpen_ball) hcover
  let f (j : s) (z : Space) := ψ j z * q z
  have hψs (j : s) : ContDiff ℝ 2 (ψ j) := (ψ j).contMDiff.contDiff.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hf (j : s) : ContDiff ℝ 2 (f j) := (hψs j).mul hq
  have hfc (j : s) : HasCompactSupport (f j) := hc.mul_left
  choose A hA hj using fun j => exists_jet_bound (hf j) (hfc j)
  refine ⟨s, univ, A, fun j => j, fun j z => (A j)⁻¹ * f j z, fun j => unitTest_of_hasJet (hA j) (hf j) (fun z hz => ?_) (hj j), fun z => ?_⟩
  · have h : ψ j z = 0 := by
      by_contra hne
      have h1 := hψ j (subset_tsupport _ hne)
      rw [Metric.mem_ball, dist_eq_norm] at h1
      exact lt_asymm hz h1
    simp only [f, h, zero_mul]
  · simp only [mul_inv_cancel_left₀ (hA _).ne', f]
    rw [← sum_mul]
    by_cases hz : z ∈ tsupport q
    · rw [← finsum_eq_sum_of_fintype, ψ.sum_eq_one hz, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]

/-! ### The form of a difference of two laws of a displacement -/

private theorem unitTest_isCc {a : Space} {u : Space → ℝ} (h : IsUnitTest a u) : IsCc u := ⟨h.contDiff.continuous, unitTest_compact h⟩

private theorem isCc_of_c2 {u : Space → ℝ} (h : ContDiff ℝ 2 u ∧ HasCompactSupport u) : IsCc u := ⟨h.1.continuous, h.2⟩

/-- The form of the difference `P - P'` at two test functions. -/
private noncomputable def diffForm (P P' : Measure Space) : SourceForm 2 := fun _ q => ∫ v, corr (q 0) (q 1) v ∂P - ∫ v, corr (q 0) (q 1) v ∂P'

private theorem corr_linear_left {u v q : Space → ℝ} (hu : IsCc u) (hv : IsCc v) (hq : IsCc q) (a b : ℝ) (z : Space) :
    corr (a • u + b • v) q z = a * corr u q z + b * corr v q z := by
  rw [corr, corr, corr, ← integral_const_mul, ← integral_const_mul, ← integral_add ((corr_integrable hu hq z).const_mul a) ((corr_integrable hv hq z).const_mul b)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem corr_linear_right {u v q : Space → ℝ} (hu : IsCc u) (hv : IsCc v) (hq : IsCc q) (a b : ℝ) (z : Space) :
    corr q (a • u + b • v) z = a * corr q u z + b * corr q v z := by
  rw [corr, corr, corr, ← integral_const_mul, ← integral_const_mul, ← integral_add ((corr_integrable hq hu z).const_mul a) ((corr_integrable hq hv z).const_mul b)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem multilinear_diffForm (P P' : Measure Space) [IsFiniteMeasure P] [IsFiniteMeasure P'] : IsMultilinearForm (diffForm P P') := by
  intro h _ q hq i u v a b hu hu' hv hv'
  have cu : IsCc u := isCc_of_c2 ⟨hu, hu'⟩
  have cv : IsCc v := isCc_of_c2 ⟨hv, hv'⟩
  have c0 := isCc_of_c2 (hq 0)
  have c1 := isCc_of_c2 (hq 1)
  have key {F G : Space → ℝ} (hF : IsCc F) (hG : IsCc G) (μ : Measure Space) [IsFiniteMeasure μ] : ∫ z, (a * F z + b * G z) ∂μ = a * ∫ z, F z ∂μ + b * ∫ z, G z ∂μ := by
    rw [integral_add ((hF.integrable' μ).const_mul a) ((hG.integrable' μ).const_mul b), integral_const_mul, integral_const_mul]
  fin_cases i
  · simp only [diffForm, Fin.zero_eta, Function.update_self, ne_eq, one_ne_zero, not_false_eq_true, Function.update_of_ne, corr_linear_left cu cv c1]
    rw [key (isCc_corr cu c1) (isCc_corr cv c1), key (isCc_corr cu c1) (isCc_corr cv c1)]
    ring
  · simp only [diffForm, Fin.mk_one, Function.update_self, ne_eq, zero_ne_one, not_false_eq_true, Function.update_of_ne, corr_linear_right cu cv c0]
    rw [key (isCc_corr c0 cu) (isCc_corr c0 cv), key (isCc_corr c0 cu) (isCc_corr c0 cv)]
    ring

private theorem formNorm_diffForm (P P' : Measure Space) [IsFiniteMeasure P] [IsFiniteMeasure P'] : formNorm (diffForm P P') = displacementNorm (signedDiff P P') := by
  rw [displacementNorm, configNorm]
  refine lintegral_congr fun a => ?_
  congr 1
  refine iSup_congr fun x => iSup_congr fun h => iSup_congr fun _ => iSup_congr fun q => iSup_congr fun hq => ?_
  have c0 := unitTest_isCc (hq 0)
  have c1 := unitTest_isCc (hq 1)
  have hc := isCc_corr c0 c1
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, ‖corr (q 0) (q 1) x‖ ≤ M := hc.1.bounded_above_of_compact_support hc.2
  have e (z : Fin 2 → Space) : tupleInt q z = corr (q 0) (q 1) (z 1 - z 0) := by
    rw [tupleInt]
    refine (integral_congr_ae (ae_of_all _ fun a => ?_)).trans (integral_add_right_eq_self (μ := (volume : Measure Space)) (fun a => q 0 a * q 1 (a + (z 1 - z 0))) (z 0))
    simp [Fin.prod_univ_two, add_assoc]
  have hm : Measurable (tupleInt q) := by
    rw [show tupleInt q = fun z => corr (q 0) (q 1) (z 1 - z 0) from funext e]
    exact (hc.1.comp (by fun_prop)).measurable
  have e2 : configForm ((signedDiff P P').map displacementConfig) q = diffForm P P' h q := by
    rw [configForm_eq, LatticeOps.integral_map_bdd _ measurable_displacementConfig hm (B := M) fun z => by rw [e]; exact hM _]
    simp only [e, displacementConfig, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero]
    exact integral_signedDiff P P' (hc.integrable' P) (hc.integrable' P')
  simp only [e2]

/-- The integrals of the correlation of two unit tests, for two laws of a displacement. -/
private theorem exists_unit_bound : ∃ C : ℝ, 0 < C ∧ ∀ (P P' : Measure Space) [IsFiniteMeasure P] [IsFiniteMeasure P'] (η : ℝ), 0 ≤ η → displacementNorm (signedDiff P P') ≤ ENNReal.ofReal η →
    ∀ (a b : Space) (u v : Space → ℝ), IsUnitTest a u → IsUnitTest b v → |∫ z, corr u v z ∂P - ∫ z, corr u v z ∂P'| ≤ C * η := by
  obtain ⟨C, hC, H⟩ := formPointBound 2 (by norm_num)
  refine ⟨C, hC, fun P P' _ _ η hη hd a b u v hu hv => ?_⟩
  have h0 : IsC2Source (0 : Space → ℝ) := ⟨contDiff_const, 0, fun k hk i z => by simp [coordDeriv]⟩
  have h1 := H _ (multilinear_diffForm P P') 0 ![a, b] ![u, v] h0 fun i => by
    fin_cases i
    · exact hu
    · exact hv
  have hz (x : Space) : c2Amplitude (0 : Space → ℝ) x = 0 := by simp [c2Amplitude, coordDeriv]
  have h2 : C / (1 + configDiam ![a, b]) ^ 400 * (1 + ⨆ i, c2Amplitude (0 : Space → ℝ) (![a, b] i)) ^ (40 * 2) ≤ C := by
    simp only [hz, ciSup_const, add_zero, one_pow, mul_one]
    exact div_le_self hC.le (one_le_pow₀ (le_add_of_nonneg_right Metric.diam_nonneg))
  rw [formNorm_diffForm] at h1
  have h3 := h1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal h2) hd)
  rw [← ENNReal.ofReal_mul hC.le] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3

/-- If the integrals of the correlations of unit tests agree, those of all test functions do. -/
private theorem corr_of_units {P P' : Measure Space} [IsFiniteMeasure P] [IsFiniteMeasure P'] (h : ∀ (a b : Space) (u v : Space → ℝ), IsUnitTest a u → IsUnitTest b v → ∫ z, corr u v z ∂P = ∫ z, corr u v z ∂P')
    {f q : Space → ℝ} (hf : IsC2c f) (hq : IsC2c q) : ∫ z, corr f q z ∂P = ∫ z, corr f q z ∂P' := by
  obtain ⟨ι, s, c, a, u, hu, ef⟩ := exists_unitTests hf.1 hf.2
  obtain ⟨κ, t, d, b, v, hv, eq⟩ := exists_unitTests hq.1 hq.2
  have e (z : Space) : corr f q z = ∑ i ∈ s, ∑ j ∈ t, c i * d j * corr (u i) (v j) z := by
    have h1 (x : Space) : f x * q (x + z) = ∑ i ∈ s, ∑ j ∈ t, c i * d j * (u i x * v j (x + z)) := by
      rw [ef, eq, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have hi (i : ι) (j : κ) := (corr_integrable (unitTest_isCc (hu i)) (unitTest_isCc (hv j)) z).const_mul (c i * d j)
    rw [corr]
    simp only [h1]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hi i j]
    exact sum_congr rfl fun j _ => integral_const_mul _ _
  have hs (μ : Measure Space) [IsFiniteMeasure μ] : ∫ z, corr f q z ∂μ = ∑ i ∈ s, ∑ j ∈ t, c i * d j * ∫ z, corr (u i) (v j) z ∂μ := by
    have hi (i : ι) (j : κ) := ((isCc_corr (unitTest_isCc (hu i)) (unitTest_isCc (hv j))).integrable' μ).const_mul (c i * d j)
    simp only [e]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hi i j]
    exact sum_congr rfl fun j _ => integral_const_mul _ _
  rw [hs P, hs P']
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h _ _ _ _ (hu i) (hv j)]

/-- Two finite measures are equal if the integrals of the correlations of unit tests agree. -/
theorem ext_of_unitTests {P P' : Measure Space} [IsFiniteMeasure P] [IsFiniteMeasure P']
    (h : ∀ (a b : Space) (u v : Space → ℝ), IsUnitTest a u → IsUnitTest b v → ∫ z, corr u v z ∂P = ∫ z, corr u v z ∂P') : P = P' :=
  ext_of_corr fun _ _ hf hq => corr_of_units h hf hq

/-- The norm of `P - OP` bounds the change of the integrals of correlations under the orthogonal map `O`. The constant does not depend on `P` and `O`. -/
theorem exists_rotate_bound : ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure Space) [IsFiniteMeasure P] (O : Space ≃ₗᵢ[ℝ] Space) (η : ℝ), 0 ≤ η → displacementNorm (signedDiff P (P.map O)) ≤ ENNReal.ofReal η →
    ∀ (a b : Space) (u v : Space → ℝ), IsUnitTest a u → IsUnitTest b v → |∫ z, corr u v z ∂P - ∫ z, corr u v (O z) ∂P| ≤ C * η := by
  obtain ⟨C, hC, H⟩ := exists_unit_bound
  refine ⟨C, hC, fun P _ O η hη hd a b u v hu hv => ?_⟩
  have h1 : IsFiniteMeasure (P.map O) := Measure.isFiniteMeasure_map _ _
  have h2 := H P (P.map O) η hη hd a b u v hu hv
  rwa [integral_map O.continuous.measurable.aemeasurable (isCc_corr (unitTest_isCc hu) (unitTest_isCc hv)).1.aestronglyMeasurable] at h2

end Phi44Eps.Proofs.LimitCov
