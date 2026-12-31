module

public import Phi44Eps.Statements.S10.Comparison
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Phi44Eps.Proofs.S10.Calculus.Tests
import Phi44Eps.Proofs.S10.Calculus.Transport

/-!
# The norm of a form after an orthogonal transformation

Paper `paper/phi44eps.tex`, lines 3452–3460. The norm (e.src.norm) is defined with partial derivatives, so an orthogonal map `O` of `ℝ³` changes it by a factor that depends only on the order. If `q` is a unit test, then
`q ∘ O` is at most nine times a unit test, and the amplitude of `h ∘ O` is at most nine times that of `h`.

The two bounds of derivatives by the amplitude are those of the file `S9/BackwardPath/Extension.lean`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.LateFixed

open KernelNorm

variable {l : ℕ}

/-! ### The amplitude -/

private theorem amplitude_nonneg (f : Space → ℝ) (a : Space) : 0 ≤ c2Amplitude f a := Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => by positivity

private theorem amplitude_max_nonneg (f : Space → ℝ) (a : Fin l → Space) : 0 ≤ ⨆ i, c2Amplitude f (a i) := Real.iSup_nonneg fun _ => amplitude_nonneg _ _

private theorem coordDeriv_le {k : ℕ} (i : Fin k → Fin 3) (f : Space → ℝ) (z : Space) : |coordDeriv i f z| ≤ ‖iteratedFDeriv ℝ k f z‖ := by
  simpa only [coordDeriv, Real.norm_eq_abs, EuclideanSpace.single, PiLp.norm_single, norm_one, Finset.prod_const_one, mul_one] using
    (iteratedFDeriv ℝ k f z).le_opNorm fun t => EuclideanSpace.single (i t) 1

/-- Bounds of the partial derivatives give operator norms. -/
private theorem opNorm_le {k : ℕ} (hk : k ≤ 2) {f : Space → ℝ} {z : Space} {M : ℝ} (hM : 0 ≤ M) (h : ∀ i : Fin k → Fin 3, |coordDeriv i f z| ≤ M) : ‖iteratedFDeriv ℝ k f z‖ ≤ 9 * M := by
  let L := iteratedFDeriv ℝ k f z
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  change ‖L‖ ≤ 9 * M
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  have hrepr (i : Fin k) : (∑ j, ((v i) j) • e j) = v i := by
    simpa only [e, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr] using e.sum_repr (v i)
  have heval (j : Fin k → Fin 3) : ‖L (fun i => e (j i))‖ ≤ M := by
    simpa only [L, e, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, Real.norm_eq_abs, coordDeriv] using h j
  have hv : L v = ∑ j : Fin k → Fin 3, (∏ i, (v i) (j i)) * L (fun i => e (j i)) := by
    calc
      L v = L.toMultilinearMap (fun i => ∑ j, (v i) j • e j) := by simp only [hrepr]; rfl
      _ = _ := by
        rw [L.toMultilinearMap.map_sum]
        simp only [MultilinearMap.map_smul_univ, smul_eq_mul]
        rfl
  calc
    ‖L v‖ ≤ ∑ j : Fin k → Fin 3, ‖(∏ i, (v i) (j i)) * L (fun i => e (j i))‖ := by
      rw [hv]
      exact norm_sum_le _ _
    _ ≤ ∑ _j : Fin k → Fin 3, (∏ i, ‖v i‖) * M := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul, norm_prod]
      exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => PiLp.norm_apply_le (v i) (j i)) (heval j) (norm_nonneg _) (by positivity)
    _ = (3 : ℝ) ^ k * (M * ∏ i, ‖v i‖) := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      ring
    _ ≤ 9 * (M * ∏ i, ‖v i‖) := mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (by norm_num) hk).trans_eq (by norm_num)) (by positivity)
    _ = _ := by ring

private theorem jet_le_amplitude {f : Space → ℝ} (hf : IsC2Source f) (a : Space) {k : ℕ} (hk : k ≤ 2) (z : Space) : ‖iteratedFDeriv ℝ k f z‖ ≤ 9 * (c2Amplitude f a * (1 + ‖z - a‖)) := by
  obtain ⟨-, M, hM⟩ := hf
  have hM0 : 0 ≤ M := by
    have h := (abs_nonneg _).trans (hM 0 (by norm_num) (fun i => i.elim0) 0)
    simpa using h
  have hb (p : (k : Fin 3) × (Fin k → Fin 3)) : BddAbove (Set.range fun z : Space => |coordDeriv p.2 f z| / (1 + ‖z - a‖)) := by
    refine ⟨M * (1 + ‖a‖), ?_⟩
    rintro _ ⟨z, rfl⟩
    dsimp only
    rw [div_le_iff₀ (by positivity), mul_assoc]
    refine (hM _ (by omega) p.2 z).trans (mul_le_mul_of_nonneg_left ?_ hM0)
    have h1 : ‖z‖ ≤ ‖z - a‖ + ‖a‖ := by simpa using norm_add_le (z - a) a
    nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg (z - a))]
  refine opNorm_le hk (mul_nonneg (amplitude_nonneg f a) (by positivity)) fun i => ?_
  rw [← div_le_iff₀ (by positivity)]
  exact (le_ciSup (hb ⟨⟨k, by omega⟩, i⟩) z).trans
    (le_ciSup (f := fun p : (k : Fin 3) × (Fin k → Fin 3) => ⨆ z : Space, |coordDeriv p.2 f z| / (1 + ‖z - a‖)) (Set.finite_range _).bddAbove ⟨⟨k, by omega⟩, i⟩)

/-! ### Tests and sources after the transformation -/

variable (O : Space ≃ₗᵢ[ℝ] Space)

private theorem contDiff_comp {f : Space → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (f ∘ O) := hf.comp O.contDiff

private theorem source_comp {h : Space → ℝ} (hh : IsC2Source h) : IsC2Source (h ∘ O) := by
  refine ⟨contDiff_comp O hh.1, 9 * c2Amplitude h 0, fun k hk i z => (coordDeriv_le i _ z).trans ?_⟩
  rw [O.norm_iteratedFDeriv_comp_right]
  refine (jet_le_amplitude hh 0 hk (O z)).trans_eq ?_
  rw [sub_zero, O.norm_map, mul_assoc]

private theorem amplitude_comp {h : Space → ℝ} (hh : IsC2Source h) (b : Space) : c2Amplitude (h ∘ O) (O.symm b) ≤ 9 * c2Amplitude h b := by
  refine Real.iSup_le (fun p => Real.iSup_le (fun z => ?_) (mul_nonneg (by norm_num) (amplitude_nonneg h b))) (mul_nonneg (by norm_num) (amplitude_nonneg h b))
  rw [div_le_iff₀ (by positivity)]
  refine (coordDeriv_le p.2 _ z).trans ?_
  rw [O.norm_iteratedFDeriv_comp_right]
  refine (jet_le_amplitude hh b (by omega) (O z)).trans_eq ?_
  have h1 : ‖O z - b‖ = ‖z - O.symm b‖ := by rw [← O.symm.norm_map, map_sub, O.symm_apply_apply]
  rw [h1, mul_assoc]

private theorem test_comp {b : Space} {q : Space → ℝ} (hq : IsUnitTest b q) : IsUnitTest (O.symm b) fun z => 9⁻¹ * (q ∘ O) z := by
  refine unitTest_of_hasJet (by norm_num) (contDiff_comp O hq.contDiff) (fun z hz => hq.eq_zero _ ?_) fun z k hk => ?_
  · rwa [← O.symm.norm_map, map_sub, O.symm_apply_apply]
  · rw [O.norm_iteratedFDeriv_comp_right]
    exact hasJet_unitTest hq (O z) k hk

/-! ### The norm -/

/-- A form that is homogeneous of degree one in each test function. -/
@[expose] def IsHomogeneousForm (T : SourceForm l) : Prop :=
  ∀ h, IsC2Source h → ∀ q : Fin l → Space → ℝ, (∀ i, ContDiff ℝ 2 (q i) ∧ HasCompactSupport (q i)) → ∀ c : ℝ, T h (fun i z => c * q i z) = c ^ l * T h q

private theorem compact_comp {b : Space} {q : Space → ℝ} (hq : IsUnitTest b q) : HasCompactSupport (q ∘ O) := (unitTest_compact hq).comp_homeomorph O.toHomeomorph

private theorem formSup_rotate {T : SourceForm l} (hT : IsHomogeneousForm T) (a : Fin l → Space) :
    formSup (rotateForm O T) a ≤ ENNReal.ofReal (9 ^ l * 9 ^ (40 * l)) * formSup T fun i => O.symm (a i) := by
  refine iSup_le fun x => iSup₂_le fun h hh => iSup₂_le fun q hq => ?_
  have hq' (i : Fin l) : IsUnitTest (O.symm x + O.symm (a i)) fun z => 9⁻¹ * (q i ∘ O) z := by
    rw [← map_add]
    exact test_comp O (hq i)
  have h1 : ENNReal.ofReal (|T (h ∘ O) fun i z => 9⁻¹ * (q i ∘ O) z| / (1 + ⨆ i, c2Amplitude (h ∘ O) (O.symm x + O.symm (a i))) ^ (40 * l)) ≤ formSup T fun i => O.symm (a i) :=
    le_iSup_of_le (O.symm x) (le_iSup₂_of_le (h ∘ O) (source_comp O hh) (le_iSup₂_of_le (fun i z => 9⁻¹ * (q i ∘ O) z) hq' le_rfl))
  refine le_trans ?_ (mul_le_mul' le_rfl h1)
  rw [← ENNReal.ofReal_mul (by positivity), hT (h ∘ O) (source_comp O hh) (fun i => q i ∘ O) (fun i => ⟨contDiff_comp O (hq i).contDiff, compact_comp O (hq i)⟩)]
  refine ENNReal.ofReal_le_ofReal ?_
  set A : ℝ := T (h ∘ O) fun i => q i ∘ O with hA
  have h2 : rotateForm O T h q = A := rfl
  set D : ℝ := 1 + ⨆ i, c2Amplitude h (x + a i) with hD
  set D' : ℝ := 1 + ⨆ i, c2Amplitude (h ∘ O) (O.symm x + O.symm (a i)) with hD'
  have hD0 : 1 ≤ D := le_add_of_nonneg_right (amplitude_max_nonneg h fun i => x + a i)
  have hD0' : 1 ≤ D' := le_add_of_nonneg_right (amplitude_max_nonneg (h ∘ O) fun i => O.symm x + O.symm (a i))
  have h3 : D' ≤ 9 * D := by
    have h4 : (⨆ i, c2Amplitude (h ∘ O) (O.symm x + O.symm (a i))) ≤ 9 * ⨆ i, c2Amplitude h (x + a i) := by
      refine Real.iSup_le (fun i => ?_) (mul_nonneg (by norm_num) (amplitude_max_nonneg h fun i => x + a i))
      rw [← map_add]
      exact (amplitude_comp O hh _).trans (mul_le_mul_of_nonneg_left (le_ciSup (f := fun i => c2Amplitude h (x + a i)) (Set.finite_range _).bddAbove i) (by norm_num))
    rw [hD, hD']
    linarith
  have h5 : D' ^ (40 * l) ≤ 9 ^ (40 * l) * D ^ (40 * l) := (pow_le_pow_left₀ (by linarith) h3 _).trans_eq (mul_pow _ _ _)
  have hDp : 0 < D ^ (40 * l) := by positivity
  have hDp' : 0 < D' ^ (40 * l) := by positivity
  rw [h2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 9⁻¹ ^ l)]
  generalize D ^ (40 * l) = U at *
  generalize D' ^ (40 * l) = V at *
  generalize (9 : ℝ) ^ (40 * l) = N at *
  have h6 : (9 : ℝ) ^ l * 9⁻¹ ^ l = 1 := by rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
  have h7 : 9 ^ l * N * (9⁻¹ ^ l * |A| / V) = N * |A| / V := by
    calc _ = (9 ^ l * 9⁻¹ ^ l) * (N * |A| / V) := by ring
      _ = _ := by rw [h6, one_mul]
  rw [h7, div_le_div_iff₀ hDp hDp']
  calc |A| * V ≤ |A| * (N * U) := mul_le_mul_of_nonneg_left h5 (abs_nonneg A)
    _ = N * |A| * U := by ring

private theorem diam_comp (a : Fin l → Space) : configDiam (fun i => O.symm (a i)) = configDiam a := by
  have h (P : Space ≃ₗᵢ[ℝ] Space) (b : Fin l → Space) : configDiam (fun i => P (b i)) ≤ configDiam b := configDiam_le (configDiam_nonneg b) fun i j => by
    rw [← map_sub, P.norm_map]
    exact dist_le_configDiam b i j
  refine le_antisymm (h O.symm a) ?_
  have h1 := h O fun i => O.symm (a i)
  simpa only [O.apply_symm_apply] using h1

private theorem pinned_comp : MeasurePreserving (fun (a : Fin l → Space) i => O.symm (a i)) (pinnedVolume l) (pinnedVolume l) := by
  have hσ (i : Fin l) : SigmaFinite (if i.val = 0 then Measure.dirac (0 : Space) else volume) := by split_ifs <;> infer_instance
  refine measurePreserving_pi _ _ fun i => ?_
  split_ifs with hi
  · refine ⟨O.symm.continuous.measurable, ?_⟩
    rw [Measure.map_dirac' O.symm.continuous.measurable, map_zero]
  · exact O.symm.measurePreserving

/-- **An orthogonal transformation changes the norm of a form by a bounded factor.** -/
theorem formNorm_rotate {T : SourceForm l} (hT : IsHomogeneousForm T) : formNorm (rotateForm O T) ≤ ENNReal.ofReal (9 ^ l * 9 ^ (40 * l)) * formNorm T := by
  have he : MeasurableEmbedding fun (a : Fin l → Space) i => O.symm (a i) :=
    (MeasurableEquiv.piCongrRight fun _ : Fin l => O.symm.toHomeomorph.toMeasurableEquiv).measurableEmbedding
  have e := (pinned_comp O).lintegral_comp_emb he fun a => ENNReal.ofReal ((1 + configDiam a) ^ 400) * formSup T a
  rw [formNorm, formNorm, ← e, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun a => ?_
  rw [diam_comp, mul_left_comm]
  exact mul_le_mul' le_rfl (formSup_rotate O hT a)

/-! ### Differences -/

private theorem formSup_sub_le (T T' : SourceForm l) (a : Fin l → Space) : formSup (T - T') a ≤ formSup T a + formSup T' a := by
  refine iSup_le fun x => iSup₂_le fun h hh => iSup₂_le fun q hq => ?_
  have hD : 0 ≤ (1 + ⨆ i, c2Amplitude h (x + a i)) ^ (40 * l) := pow_nonneg (add_nonneg zero_le_one (amplitude_max_nonneg h fun i => x + a i)) _
  have h1 (T : SourceForm l) : ENNReal.ofReal (|T h q| / (1 + ⨆ i, c2Amplitude h (x + a i)) ^ (40 * l)) ≤ formSup T a :=
    le_iSup_of_le x (le_iSup₂_of_le h hh (le_iSup₂_of_le q hq le_rfl))
  refine le_trans ?_ (add_le_add (h1 T) (h1 T'))
  rw [← ENNReal.ofReal_add (div_nonneg (abs_nonneg _) hD) (div_nonneg (abs_nonneg _) hD), ← add_div]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (abs_sub _ _) hD)

/-- The triangle inequality, if the supremum of the first form is measurable. -/
theorem formNorm_sub_le {T : SourceForm l} (T' : SourceForm l) (hT : Measurable (formSup T)) : formNorm (T - T') ≤ formNorm T + formNorm T' := by
  have hw : Measurable fun a : Fin l → Space => ENNReal.ofReal ((1 + configDiam a) ^ 400) := by
    simpa only [← weight_eq] using (measurable_weight (m := l))
  refine le_trans (lintegral_mono fun a => ?_) (lintegral_add_left (μ := pinnedVolume l) (hw.mul hT) fun a => ENNReal.ofReal ((1 + configDiam a) ^ 400) * formSup T' a).le
  rw [Pi.mul_apply]
  rw [← mul_add]
  exact mul_le_mul' le_rfl (formSup_sub_le T T' a)

/-- The norm depends only on the values at unit tests. -/
theorem formNorm_congr {T T' : SourceForm l} (h : ∀ g, ∀ (a : Fin l → Space) (q : Fin l → Space → ℝ), (∀ i, IsUnitTest (a i) (q i)) → T g q = T' g q) : formNorm T = formNorm T' := by
  have h1 : formSup T = formSup T' := by
    funext a
    refine iSup_congr fun x => iSup_congr fun g => iSup_congr fun _ => iSup_congr fun q => iSup_congr fun hq => ?_
    rw [h g (fun i => x + a i) q hq]
  rw [formNorm, formNorm, h1]

end Phi44Eps.Proofs.LateFixed
