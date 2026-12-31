module

public import Phi44.Proofs.S1314.Generator.GridHistory
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Phi44.Proofs.S1314.Generator.Ito.ItoGridDriver
import Phi44.Proofs.S1314.Generator.Ito.ItoPredictable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import Phi44.Proofs.S1314.Generator.Ito.ItoGaussianProduct
import Phi44.Proofs.P1.DynExist.NoiseInc

/-! The additive-noise Itô expansion on a finite set of coordinates of the infinite system. -/

open Filter MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal NNReal Topology ContDiff

namespace Phi44.Proofs.Generator

open Ito

private def dyadic (q : ℕ) : ℕ := 2 ^ q - 1

private theorem dyadic_count (q : ℕ) : dyadic q + 1 = 2 ^ q :=
  Nat.sub_add_cancel (Nat.one_le_pow q 2 (by decide))

private theorem dyadic_tendsto : Tendsto dyadic atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  have h := (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2 : ℕ) by decide)).eventually_ge_atTop (k + 1)
  filter_upwards [h] with q hq
  have he : k + 1 ≤ dyadic q + 1 := by rwa [dyadic_count]
  exact Nat.le_of_add_le_add_right he

private theorem dyadic_square_sum (t : ℝ) :
    Summable (fun q => ∑ _k ∈ range (dyadic q + 1), ouItoMesh 0 t (dyadic q) ^ 2) := by
  have h (q : ℕ) : (∑ _k ∈ range (dyadic q + 1), ouItoMesh 0 t (dyadic q) ^ 2) =
      t ^ 2 * (1 / 2 : ℝ) ^ q := by
    simp only [sum_const, card_range, nsmul_eq_mul, ouItoMesh, sub_zero, ← Nat.cast_add_one,
      dyadic_count, Nat.cast_pow, Nat.cast_ofNat, div_pow, one_pow]
    field_simp
  simpa only [h] using
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)).mul_left (t ^ 2)

private theorem continuousOn_drift {m g : ℝ} {a : ℝ → Field}
    (h : ∀ x, ContinuousOn (fun s => a s x) (Ici 0)) (x : Site) :
    ContinuousOn (fun s => langevinDrift m g (a s) x) (Ici 0) := by
  unfold langevinDrift latticeLaplacian
  fun_prop

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {m g : ℝ} {μ : Measure Field} {η : (ℝ × Site → ℝ) → Ω → ℝ} {φ : ℝ → Ω → Field}

/-- The coordinate projection of the field to a finite-dimensional Euclidean space. -/
@[expose] public noncomputable def spinVec (S : Finset Site) (u : Field) : EuclideanSpace ℝ S :=
  WithLp.toLp 2 fun x => u x

private theorem measurable_spinVec (S : Finset Site) : Measurable (spinVec S) :=
  (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr fun x => measurable_pi_apply (x : Site))

/-- The drift term and Laplacian term in the Itô expansion, in finite-dimensional coordinates. -/
@[expose] public noncomputable def itoCylinderDrift (S : Finset Site) (m g : ℝ)
    (F : EuclideanSpace ℝ S → ℝ) (u : Field) : ℝ :=
  fderiv ℝ F (spinVec S u) (spinVec S (langevinDrift m g u)) +
    ∑ i : S, fderiv ℝ (fderiv ℝ F) (spinVec S u) (EuclideanSpace.basisFun S ℝ i)
      (EuclideanSpace.basisFun S ℝ i)

/-- The cylinder increment minus its time-integrated generator is the almost-sure
limit of left-point noise sums. For bounded first derivative and bounded initial
test, the tested sums have mean zero and uniformly bounded second moments. -/
public theorem cylinder_ito_sums [IsProbabilityMeasure P] (hwalk : WalkBounds.Stmt)
    (hg : 0 ≤ g) (hφ : IsLangevinSolution m g μ η φ P) (S : Finset Site)
    {t : ℝ} (ht : 0 ≤ t) (F : EuclideanSpace ℝ S → ℝ) (hF : ContDiff ℝ 2 F)
    {D : ℝ} (hD : ∀ z, ‖fderiv ℝ F z‖ ≤ D) (G : Field → ℝ) (hG : Measurable G)
    {K : ℝ} (hK : ∀ u, ‖G u‖ ≤ K) :
    ∃ (M : ℕ → Ω → ℝ) (C : ℝ),
      (∀ q, MemLp (M q) 2 P ∧ (∫ w, M q w ∂P) = 0 ∧ (∫ w, M q w ^ 2 ∂P) ≤ C) ∧
      ∀ᵐ w ∂P,
        IntervalIntegrable (fun s => itoCylinderDrift S m g F (φ s w)) volume 0 t ∧
        Tendsto (fun q => M q w) atTop (𝓝 (G (φ 0 w) *
          (F (spinVec S (φ t w)) - F (spinVec S (φ 0 w)) -
            ∫ s in (0 : ℝ)..t, itoCylinderDrift S m g F (φ s w)))) := by
  classical
  let U := ouItoTime 0 t
  let δ (q : ℕ) := ouItoMesh 0 t (dyadic q)
  let τ (q k : ℕ) := (U (dyadic q) k).toNNReal
  have hU (q k : ℕ) : 0 ≤ U (dyadic q) k := by
    unfold U ouItoTime
    exact add_nonneg le_rfl (mul_nonneg (Nat.cast_nonneg _) (ou_itoMesh_nonneg ht _))
  have hτ (q : ℕ) : Monotone (τ q) := by
    intro k j hkj
    apply Real.toNNReal_le_toNNReal
    unfold U ouItoTime
    exact add_le_add_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkj) (ou_itoMesh_nonneg ht _)) 0
  have he (q k : ℕ) : (τ q k : ℝ) = U (dyadic q) k := Real.coe_toNNReal _ (hU q k)
  have hδ (q k : ℕ) : (τ q (k + 1) : ℝ) - τ q k = δ q := by
    rw [he, he]; unfold U δ; rw [ou_itoTime_succ, add_sub_cancel_left]
  have hδ₀ (q : ℕ) : 0 ≤ δ q := ou_itoMesh_nonneg ht _
  obtain ⟨ℱ, X, W, X₀, hae, ha₀, hm₀, hmX, hmW, hind, hcoord⟩ :=
    langevin_grid_history hwalk hg hφ τ hτ
  let X' (s : ℝ) (w : Ω) := spinVec S (X s w)
  let W' (s : ℝ) (w : Ω) := spinVec S (W s w)
  let b (s : ℝ) (w : Ω) := spinVec S (langevinDrift m g (φ s w))
  let σ : EuclideanSpace ℝ S →L[ℝ] EuclideanSpace ℝ S :=
    Real.sqrt 2 • ContinuousLinearMap.id ℝ _
  let ν (q k : ℕ) (i : S) (w : Ω) := W' (U (dyadic q) (k + 1)) w i - W' (U (dyadic q) k) w i
  have hn_eq (q k : ℕ) (i : S) : ν q k i =ᵐ[P] fun w =>
      η (timeSiteIndicator (τ q (k + 1)) i) w - η (timeSiteIndicator (τ q k) i) w := by
    filter_upwards [hcoord q k, hcoord q (k + 1)] with w h1 h2
    change W (U (dyadic q) (k + 1)) w i - W (U (dyadic q) k) w i = _
    rw [← he, ← he, h1, h2]
  have hν (q k : ℕ) (i : S) : HasLaw (ν q k i) (gaussianReal 0 (δ q).toNNReal) P := by
    rw [← hδ q k]
    exact (DynExist.noise_increment hφ.noise (τ q k).2
      (NNReal.coe_le_coe.mpr (hτ q (Nat.le_succ k))) i).congr (hn_eq q k i)
  have hνI (q k : ℕ) (i j : S) (hij : i ≠ j) : IndepFun (ν q k i) (ν q k j) P :=
    (site_increments_indep hφ.noise (τ q k).2 (NNReal.coe_le_coe.mpr (hτ q (Nat.le_succ k)))
      (fun hh => hij (Subtype.ext hh))).congr (hn_eq q k i).symm (hn_eq q k j).symm
  let Q := fun i j q k => ouItoCentered W' 0 t dyadic i j q k
  have hQ (i j : S) (q k : ℕ) : MemLp (Q i j q k) 2 P ∧ (∫ w, Q i j q k w ∂P) = 0 ∧
      (∫ w, Q i j q k w ^ 2 ∂P) ≤ (2 * ouGauss4.toReal + 2) * δ q ^ 2 := by
    have H := ou_gaussian_centered_product (ν q k) (δ q).toNNReal (hν q k) (hνI q k) i j
    rw [Real.coe_toNNReal _ (hδ₀ q)] at H
    have e : Q i j q k = fun w => ν q k i w * ν q k j w - (if i = j then δ q else 0) := by
      funext w
      simp only [Q, ouItoCentered, ν, U, δ, PiLp.sub_apply, ite_mul, one_mul, zero_mul]
    rw [e]
    exact H
  have hνM (q k : ℕ) (i : S) : Measurable[ℱ q (k + 1)] (ν q k i) := by
    let _ : MeasurableSpace Ω := ℱ q (k + 1)
    have hk := (measurable_pi_apply (i : Site)).comp (hmW q (k + 1))
    have hj := (measurable_pi_apply (i : Site)).comp
      ((hmW q k).mono ((ℱ q).mono (Nat.le_succ k)) le_rfl)
    rw [show ν q k i = ((fun f : Field => f i) ∘ W (τ q (k + 1))) -
        ((fun f : Field => f i) ∘ W (τ q k)) by
      funext w
      simp only [ν, W', spinVec, he, Pi.sub_apply, Function.comp_apply]]
    exact hk.sub hj
  have hQM (i j : S) (q k : ℕ) : Measurable[ℱ q (k + 1)] (Q i j q k) := by
    let _ : MeasurableSpace Ω := ℱ q (k + 1)
    exact ((hνM q k i).mul (hνM q k j)).sub_const _
  let Δ (q k : ℕ) (w : Ω) (x : Site) := W (τ q (k + 1)) w x - W (τ q k) w x
  have hΔ (q k : ℕ) : Indep (ℱ q k) (MeasurableSpace.comap (Δ q k) inferInstance) P :=
    hind q k
  have hνInd (i : S) (q k : ℕ) : Indep (ℱ q k) ((borel ℝ).comap (ν q k i)) P := by
    have hle : (borel ℝ).comap (ν q k i) ≤ MeasurableSpace.comap (Δ q k) inferInstance := by
      rw [show ν q k i = (fun z : Field => z i) ∘ Δ q k by
        funext w
        simp only [ν, Δ, Function.comp_apply, he]
        rfl, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
    exact indep_of_indep_of_le_right (hΔ q k) hle
  have hQI (i j : S) (q k : ℕ) : Indep (ℱ q k) ((borel ℝ).comap (Q i j q k)) P := by
    let f (z : Field) := z i * z j - (if i = j then 1 else 0) * δ q
    have hm : Measurable f := ((measurable_pi_apply (i : Site)).mul (measurable_pi_apply (j : Site))).sub_const _
    have hle : (borel ℝ).comap (Q i j q k) ≤ MeasurableSpace.comap (Δ q k) inferInstance := by
      rw [show Q i j q k = f ∘ Δ q k by
        funext w
        simp only [Q, ouItoCentered, f, Function.comp_apply, Δ, he]
        rfl, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hm.comap_le
    exact indep_of_indep_of_le_right (hΔ q k) hle
  have hE (i j : S) : Summable fun q => ∑ k ∈ range (dyadic q + 1), ∫ w, Q i j q k w ^ 2 ∂P := by
    refine ((dyadic_square_sum t).mul_left (2 * ouGauss4.toReal + 2)).of_nonneg_of_le
      (fun q => sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) ?_
    intro q
    rw [mul_sum]
    exact sum_le_sum fun k _ => (hQ i j q k).2.2
  have hb (w : Ω) (h : ∀ x, ContinuousOn (fun s => φ s w x) (Ici 0)) :
      ContinuousOn (fun s => b s w) (Icc 0 t) :=
    (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i =>
      (continuousOn_drift h i).mono Icc_subset_Ici_self)
  have hpaths : ∀ᵐ w ∂P,
      ContinuousOn (fun s => X' s w) (Icc 0 t) ∧ ContinuousOn (fun s => W' s w) (Icc 0 t) ∧
      ∀ u ∈ Icc 0 t, ∀ v ∈ Icc 0 t,
        X' v w - X' u w = σ (W' v w - W' u w) + ∫ s in u..v, b s w := by
    filter_upwards [hφ.continuous, hae] with w hc hw
    have hX' : ContinuousOn (fun s => X' s w) (Icc 0 t) := by
      convert (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i : S =>
        (hc i).mono (t := Icc 0 t) Icc_subset_Ici_self) using 1
      funext s
      simp only [X', (hw s).1, spinVec, Function.comp_apply]
    have hi (i : S) : IntervalIntegrable (fun s => langevinDrift m g (φ s w) i) volume 0 t :=
      ((continuousOn_drift hc i).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
    have hInt (i : S) : ContinuousOn
        (fun s => ∫ r in (0 : ℝ)..s, langevinDrift m g (φ r w) i) (Icc 0 t) := by
      rw [← uIcc_of_le ht]
      exact intervalIntegral.continuousOn_primitive_interval' (hi i) left_mem_uIcc
    refine ⟨hX', ?_, ?_⟩
    · apply (PiLp.continuous_toLp 2 _).comp_continuousOn
      apply continuousOn_pi.2
      intro i
      have h := (((hc i).mono (t := Icc 0 t) Icc_subset_Ici_self).sub (continuousOn_const (c := φ 0 w i))).sub (hInt i)
      change ContinuousOn (fun s => W s w i) (Icc 0 t)
      convert h.div_const (Real.sqrt 2) using 1
      funext s
      exact congrFun (hw s).2 (i : Site)
    · intro u hu v hv
      apply WithLp.ofLp_injective 2
      funext i
      have hI₀ (s : ℝ) (hs : s ∈ Icc 0 t) : IntervalIntegrable (fun r => b r w) volume 0 s :=
        (hb w hc).intervalIntegrable_of_Icc ht |>.mono_set (by
          rw [uIcc_of_le hs.1, uIcc_of_le ht]; exact Icc_subset_Icc_right hs.2)
      have hcI := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : S => ℝ) i).intervalIntegral_comp_comm
        ((hI₀ u hu).symm.trans (hI₀ v hv))
      change (∫ r in u..v, langevinDrift m g (φ r w) i) = (∫ r in u..v, b r w) i at hcI
      change X v w i - X u w i =
        Real.sqrt 2 * (W v w i - W u w i) + (∫ r in u..v, b r w) i
      rw [← hcI, (hw u).1, (hw v).1, (hw u).2, (hw v).2, integratedLatticeNoise, integratedLatticeNoise]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((continuousOn_drift hc i).mono (t := Icc 0 u) (by intro s hs; exact hs.1)
          |>.intervalIntegrable_of_Icc hu.1)
        (((hi i).mono_set (by rw [uIcc_of_le hu.1, uIcc_of_le ht]; exact Icc_subset_Icc_right hu.2)).symm.trans
          ((hi i).mono_set (by rw [uIcc_of_le hv.1, uIcc_of_le ht]; exact Icc_subset_Icc_right hv.2)))
      rw [← hsplit]
      field_simp [Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 2)]
      ring
  have hIto := ou_ito_grid_driver ht dyadic_tendsto ℱ W' σ X' b
    (hpaths.mono fun _ h => h.1) (hpaths.mono fun _ h => h.2.1)
    (hφ.continuous.mono hb) (fun q k => by
      change Measurable[ℱ q k] (X' (U (dyadic q) k))
      rw [← he]
      exact (measurable_spinVec S).comp (hmX q k))
    (hpaths.mono fun _ h => h.2.2) hQM hQI
    (fun i j q k => (hQ i j q k).1) (fun i j q k => (hQ i j q k).2.1) hE hF
  let a (q k : ℕ) (i : S) (w : Ω) :=
    G (X₀ w) * fderiv ℝ F (X' (U (dyadic q) k) w) (σ (EuclideanSpace.basisFun S ℝ i))
  let M (q : ℕ) (w : Ω) := ∑ i : S, ∑ k ∈ range (dyadic q + 1), a q k i w * ν q k i w
  let B (i : S) := K * (D * ‖σ (EuclideanSpace.basisFun S ℝ i)‖)
  have hB (i : S) : 0 ≤ B i :=
    mul_nonneg ((norm_nonneg _).trans (hK 0)) (mul_nonneg ((norm_nonneg _).trans (hD 0)) (norm_nonneg _))
  have ha (q k : ℕ) (i : S) : Measurable[ℱ q k] (a q k i) := by
    let _ : MeasurableSpace Ω := ℱ q k
    have hD' := (hF.continuous_fderiv (by norm_num)).clm_apply
      (continuous_const (y := σ (EuclideanSpace.basisFun S ℝ i)))
    exact (hG.comp (hm₀ q k)).mul (hD'.measurable.comp
      ((measurable_spinVec S).comp (by rw [← he]; exact hmX q k)))
  have ha₂ (q k : ℕ) (i : S) : MemLp (a q k i) 2 P := by
    apply MemLp.of_bound (((ha q k i).mono ((ℱ q).le k) le_rfl).aestronglyMeasurable) (B i)
    apply ae_of_all P
    intro w
    dsimp only [a]
    rw [norm_mul]
    exact mul_le_mul (hK _) (((fderiv ℝ F _).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _))) (norm_nonneg _)
      ((norm_nonneg _).trans (hK 0))
  have hbound (q k : ℕ) (i : S) (w : Ω) : ‖a q k i w‖ ≤ B i := by
    dsimp only [a]
    rw [norm_mul]
    exact mul_le_mul (hK _) (((fderiv ℝ F _).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _))) (norm_nonneg _)
      ((norm_nonneg _).trans (hK 0))
  have hmem (q k : ℕ) (i : S) : MemLp (ν q k i) 2 P :=
    (hν q k i).memLp (memLp_id_gaussianReal 2)
  have hmean (q k : ℕ) (i : S) : (∫ w, ν q k i w ∂P) = 0 :=
    (hν q k i).integral_eq.trans integral_id_gaussianReal
  have hvar (q k : ℕ) (i : S) : (∫ w, ν q k i w ^ 2 ∂P) = δ q := by
    have H := (hν q k i).variance_eq
    rwa [variance_eq_integral (hν q k i).aemeasurable, hmean q k i, variance_id_gaussianReal,
      Real.coe_toNNReal _ (hδ₀ q), show (fun w => (ν q k i w - 0) ^ 2) =
        (fun w => ν q k i w ^ 2) by simp only [sub_zero]] at H
  let Z (q : ℕ) (i : S) (w : Ω) := ∑ k ∈ range (dyadic q + 1), a q k i w * ν q k i w
  have hEnergy (q : ℕ) (i : S) :=
    ou_predictable_sum_energy (ℱ q) (fun k => a q k i) (fun k => ν q k i)
      (fun k => ha q k i) (fun k => hνM q k i) (fun k => hνInd i q k)
      (fun k => ha₂ q k i) (fun k => hmem q k i) (fun k => hmean q k i) (dyadic q + 1)
  have hZI (q : ℕ) (i : S) : MemLp (Z q i) 2 P := (hEnergy q i).1
  have hZE (q : ℕ) (i : S) : (∫ w, Z q i w ^ 2 ∂P) ≤ (B i) ^ 2 * t := by
    change (∫ w, (∑ k ∈ range (dyadic q + 1), a q k i w * ν q k i w) ^ 2 ∂P) ≤ _
    rw [(hEnergy q i).2]
    calc
      _ ≤ ∑ _k ∈ range (dyadic q + 1), B i ^ 2 * δ q := by
        apply sum_le_sum
        intro k _
        rw [hvar q k i]
        apply mul_le_mul_of_nonneg_right _ (hδ₀ q)
        simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
          integral_mono ((ha₂ q k i).integrable_sq) (integrable_const (B i ^ 2)) fun w => by
            rw [← sq_abs (a q k i w)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hbound q k i w) 2
      _ = _ := by
        simp only [sum_const, card_range, nsmul_eq_mul, δ, ouItoMesh, sub_zero]
        push_cast
        field_simp
  let C := (Fintype.card S : ℝ) * ∑ i : S, B i ^ 2 * t
  refine ⟨M, C, ?_, ?_⟩
  · intro q
    have hMI : MemLp (M q) 2 P := by
      change MemLp (fun w => ∑ i : S, Z q i w) 2 P
      exact memLp_finsetSum _ fun i _ => hZI q i
    refine ⟨hMI, ?_, ?_⟩
    · rw [show M q = fun w => ∑ i : S, Z q i w from rfl, integral_finsetSum _
        (fun i _ => (hZI q i).integrable (by norm_num))]
      apply sum_eq_zero
      intro i _
      unfold Z
      rw [integral_finsetSum (f := fun k w => a q k i w * ν q k i w) _
        (fun k _ => (ha₂ q k i).integrable_mul (hmem q k i))]
      apply sum_eq_zero
      intro k _
      have hInd : IndepFun (a q k i) (ν q k i) P :=
        indep_of_indep_of_le_left (hνInd i q k) (ha q k i).comap_le
      rw [hInd.integral_fun_mul_eq_mul_integral (ha₂ q k i).aestronglyMeasurable
        (hmem q k i).aestronglyMeasurable, hmean, mul_zero]
    · calc
        _ ≤ ∫ w, (Fintype.card S : ℝ) * ∑ i : S, Z q i w ^ 2 ∂P := by
          apply integral_mono hMI.integrable_sq
            ((integrable_finsetSum _ fun i _ => (hZI q i).integrable_sq).const_mul _)
          intro w
          simpa only [M, Z, sum_const, card_univ, nsmul_eq_mul, mul_one, one_pow, one_mul] using
            (sum_mul_sq_le_sq_mul_sq (univ : Finset S) (fun _ => (1 : ℝ)) (fun i => Z q i w))
        _ = (Fintype.card S : ℝ) * ∑ i : S, ∫ w, Z q i w ^ 2 ∂P := by
          rw [integral_const_mul, integral_finsetSum _ fun i _ => (hZI q i).integrable_sq]
        _ ≤ C := mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hZE q i) (by positivity)
  · filter_upwards [hIto, hae, ha₀, hφ.continuous] with w hw hw' h₀ hc
    let D (s : ℝ) := fderiv ℝ F (X' s w) (b s w)
    let L (s : ℝ) := ∑ i : S, fderiv ℝ (fderiv ℝ F) (X' s w)
      (EuclideanSpace.basisFun S ℝ i) (EuclideanSpace.basisFun S ℝ i)
    have hTrace (s : ℝ) :
        (∑ i : S, fderiv ℝ (fderiv ℝ F) (X' s w) (σ (EuclideanSpace.basisFun S ℝ i))
          (σ (EuclideanSpace.basisFun S ℝ i))) = 2 * L s := by
      simp only [σ, smul_apply, ContinuousLinearMap.id_apply,
        map_smul, smul_apply, smul_eq_mul, ← mul_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Finset.mul_sum, L]
    have hLi : IntervalIntegrable L volume 0 t := by
      have h := hw.2.1
      simp_rw [hTrace] at h
      simpa only [inv_mul_cancel_left₀ (by norm_num : (2 : ℝ) ≠ 0)] using h.const_mul (2 : ℝ)⁻¹
    have hSum (s : ℝ) : itoCylinderDrift S m g F (φ s w) = D s + L s := by
      simp only [itoCylinderDrift, D, L, X', b, (hw' s).1]
    simp_rw [hSum]
    refine ⟨hw.1.add hLi, ?_⟩
    have hh := hw.2.2.const_mul (G (X₀ w))
    simp_rw [hTrace] at hh
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
      one_mul, ← sub_add_eq_sub_sub, ← intervalIntegral.integral_add hw.1 hLi] at hh
    have heM (q : ℕ) : M q w = G (X₀ w) * ∑ k ∈ range (dyadic q + 1),
        fderiv ℝ F (X' (U (dyadic q) k) w)
          (σ (W' (U (dyadic q) (k + 1)) w - W' (U (dyadic q) k) w)) := by
      unfold M
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro k _
      let d := W' (U (dyadic q) (k + 1)) w - W' (U (dyadic q) k) w
      have hd : d = ∑ i : S, ν q k i w • EuclideanSpace.basisFun S ℝ i := by
        exact ((EuclideanSpace.basisFun S ℝ).sum_repr d).symm
      change (∑ i : S, a q k i w * ν q k i w) = G (X₀ w) *
        fderiv ℝ F (X' (U (dyadic q) k) w) (σ d)
      rw [hd, map_sum, map_sum, mul_sum]
      exact sum_congr rfl fun i _ => by simp only [a, map_smul, smul_eq_mul]; ring
    simp only [heM, h₀]
    simpa only [U, h₀, show X' t w = spinVec S (φ t w) by simp only [X', (hw' t).1],
      show X' 0 w = spinVec S (φ 0 w) by simp only [X', (hw' 0).1]] using hh

end Phi44.Proofs.Generator
