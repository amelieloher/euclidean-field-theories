module

public import SigmaModel.Proofs.FieldLimit.PathCoupling.Modulus
public import SigmaModel.Proofs.Bg.Laws.Wasserstein.CouplingLift
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Lift the coupled grid evaluations to the continuous path laws, L8268–L8278. -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace SigmaModel.FieldPathCoupling

/-- Uniform subdivision of the time interval. -/
noncomputable def gridTime {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    (j : Fin (N + 1)) : Icc (0 : ℝ) T :=
  ⟨(j : ℝ) * T / N, by
    constructor
    · positivity
    · apply (div_le_iff₀ (by positivity)).2
      have hj : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show j.val ≤ N by omega)
      nlinarith⟩

private theorem grid_near {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    (t : Icc (0 : ℝ) T) :
    ∃ j : Fin (N + 1), dist (gridTime hT hN j) t ≤ T / N := by
  let x := (t : ℝ) * N / T
  have hx : 0 ≤ x := by dsimp [x]; positivity [t.2.1]
  have hxN : x ≤ N := by
    dsimp [x]
    apply (div_le_iff₀ hT).2
    nlinarith [t.2.2]
  let j : Fin (N + 1) := ⟨⌊x⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hxN)⟩
  have h₁ := Nat.floor_le hx
  have h₂ := Nat.lt_floor_add_one x
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlt : (j : ℝ) * T / N ≤ (t : ℝ) := by
    apply (div_le_iff₀ hNr).2
    exact (le_div_iff₀ hT).1 h₁
  refine ⟨j, ?_⟩
  rw [dist_comm, Subtype.dist_eq, Real.dist_eq]
  change |(t : ℝ) - (j : ℝ) * T / N| ≤ T / N
  rw [abs_of_nonneg (sub_nonneg.mpr hlt), le_div_iff₀ hNr]
  have h₂' := (div_lt_iff₀ hT).1 h₂
  field_simp
  nlinarith

/-- The Euclidean sample vector, indexed by a profile and a grid time. -/
@[expose] noncomputable def gridSample {n k N : ℕ} {T : ℝ}
    (hT : 0 < T) (hN : 0 < N) (y : ProfilePath n k T) :
    EuclideanSpace ℝ (Fin (k * (N + 1)) × Fin n) :=
  WithLp.toLp 2 fun ij =>
    y (gridTime hT hN (finProdFinEquiv.symm ij.1).2)
      ((finProdFinEquiv.symm ij.1).1, ij.2)

theorem measurable_gridSample {n k N : ℕ} {T : ℝ} (hT : 0 < T) (hN : 0 < N) :
    Measurable (gridSample (n := n) (k := k) hT hN) := by
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  exact Measurable.of_eval fun ij => ((EuclideanSpace.proj
    ((finProdFinEquiv.symm ij.1).1, ij.2)).continuous.comp
      (continuous_eval_const (gridTime hT hN (finProdFinEquiv.symm ij.1).2))).measurable

private theorem euclidean_edist_sq {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    edist x y ^ 2 = ∑ i, ‖x i - y i‖ₑ ^ 2 := by
  rw [edist_eq_enorm_sub, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  congr 1
  ext i
  simp [← ofReal_norm, ← ENNReal.ofReal_pow, Real.norm_eq_abs, sq_abs, PiLp.sub_apply]

private theorem grid_slice_le {n k N : ℕ} {T : ℝ} (hT : 0 < T) (hN : 0 < N)
    (x y : ProfilePath n k T) (j : Fin (N + 1)) :
    edist (x (gridTime hT hN j)) (y (gridTime hT hN j)) ^ 2 ≤
      edist (gridSample hT hN x) (gridSample hT hN y) ^ 2 := by
  rw [euclidean_edist_sq, euclidean_edist_sq]
  classical
  let f : Fin k × Fin n → Fin (k * (N + 1)) × Fin n := fun i =>
    (finProdFinEquiv (i.1, j), i.2)
  apply Finset.sum_le_sum_of_injOn f
  · intro a _ b _ hab
    have h₁ := finProdFinEquiv.injective (congrArg Prod.fst hab)
    exact Prod.ext (congrArg (fun z : Fin k × Fin (N + 1) => z.1) h₁)
      (congrArg (fun z : Fin (k * (N + 1)) × Fin n => z.2) hab)
  · exact Finset.subset_univ _
  · intro i _
    change ‖x (gridTime hT hN j) i - y (gridTime hT hN j) i‖ₑ ^ 2 ≤
      ‖x (gridTime hT hN (finProdFinEquiv.symm (finProdFinEquiv (i.1, j))).2)
        ((finProdFinEquiv.symm (finProdFinEquiv (i.1, j))).1, i.2) -
      y (gridTime hT hN (finProdFinEquiv.symm (finProdFinEquiv (i.1, j))).2)
        ((finProdFinEquiv.symm (finProdFinEquiv (i.1, j))).1, i.2)‖ₑ ^ 2
    rw [Equiv.symm_apply_apply]
  · intros
    exact zero_le

private theorem coord_chain (a b c d : ℝ) :
    ‖a - d‖ₑ ^ 2 ≤ 3 * (‖a - b‖ₑ ^ 2 + ‖b - c‖ₑ ^ 2 + ‖c - d‖ₑ ^ 2) := by
  have he (z : ℝ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (z ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  simp_rw [he]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [sq_nonneg (a - 2 * b + c), sq_nonneg (b - 2 * c + d),
    sq_nonneg (a - b - c + d)]

/-- The summed squared coordinate moduli of a path. -/
@[expose] noncomputable def gridError {n k N : ℕ} {T : ℝ} (y : ProfilePath n k T) : ℝ≥0∞ :=
  ∑ i : Fin k × Fin n, coordModulus N i y ^ 2

theorem measurable_gridError {n k N : ℕ} {T : ℝ} :
    Measurable (gridError (n := n) (k := k) (N := N) (T := T)) :=
  Finset.measurable_sum _ fun i _ => (measurable_coordModulus N i).pow_const 2

private theorem path_dist_sq {n k N : ℕ} {T : ℝ} (hT : 0 < T) (hN : 0 < N)
    (x y : ProfilePath n k T) :
    edist x y ^ 2 ≤ 3 * (edist (gridSample hT hN x) (gridSample hT hN y) ^ 2 +
      gridError (N := N) x + gridError (N := N) y) := by
  have ht (t : Icc (0 : ℝ) T) : edist (x t) (y t) ^ 2 ≤
      3 * (edist (gridSample hT hN x) (gridSample hT hN y) ^ 2 +
        gridError (N := N) x + gridError (N := N) y) := by
    obtain ⟨j, hj⟩ := grid_near hT hN t
    let s := gridTime hT hN j
    have hc (i : Fin k × Fin n) (z : ProfilePath n k T) :
        ‖z t i - z s i‖ₑ ^ 2 ≤ coordModulus N i z ^ 2 := by
      apply pow_le_pow_left'
      unfold coordModulus
      exact le_iSup_of_le s (le_iSup_of_le t (le_iSup (fun _ => _) hj))
    calc
      edist (x t) (y t) ^ 2 = ∑ i, ‖x t i - y t i‖ₑ ^ 2 := euclidean_edist_sq _ _
      _ ≤ ∑ i, 3 * (coordModulus N i x ^ 2 +
          ‖x s i - y s i‖ₑ ^ 2 + coordModulus N i y ^ 2) := by
        refine Finset.sum_le_sum fun i _ => (coord_chain (x t i) (x s i) (y s i) (y t i)).trans ?_
        rw [enorm_sub_rev (y s i) (y t i)]
        exact mul_le_mul_right (add_le_add (add_le_add (hc i x) le_rfl) (hc i y)) _
      _ = 3 * (edist (x s) (y s) ^ 2 +
          gridError (N := N) x + gridError (N := N) y) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
          euclidean_edist_sq, gridError, gridError]
        congr 1
        ac_rfl
      _ ≤ _ := mul_le_mul_right (add_le_add (add_le_add
        (grid_slice_le hT hN x y j) le_rfl) le_rfl) _
  apply (ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 1 / 2 by norm_num)).mp
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one, ContinuousMap.edist_eq_iSup]
  refine iSup_le fun t => ?_
  have hh := ENNReal.rpow_le_rpow (ht t) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rwa [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one] at hh

/-- Lift a finite-grid coupling using the two path marginal modulus bounds. -/
theorem lift_grid {n k N : ℕ} {T : ℝ} (hT : 0 < T) (hN : 0 < N)
    (μ ν : Measure (Amb n × ProfilePath n k T)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (c C : ℝ) (e₁ e₂ : ℝ≥0∞)
    (h₁ : (∫⁻ p, gridError (N := N) p.2 ∂μ) ≤ e₁)
    (h₂ : (∫⁻ p, gridError (N := N) p.2 ∂ν) ≤ e₂)
    (hc : CoupledWithin (μ.map fun p => (p.1, gridSample hT hN p.2))
      (ν.map fun p => (p.1, gridSample hT hN p.2)) c)
    (hC : 3 * (ENNReal.ofReal (c ^ 2) + e₁ + e₂) ≤ ENNReal.ofReal (C ^ 2)) :
    CoupledWithin μ ν C := by
  let g : Amb n × ProfilePath n k T →
      Amb n × EuclideanSpace ℝ (Fin (k * (N + 1)) × Fin n) :=
    fun p => (p.1, gridSample hT hN p.2)
  have hg : Measurable g := measurable_fst.prodMk
    ((measurable_gridSample hT hN).comp measurable_snd)
  obtain ⟨π, D, hπ₁, hπ₂, hD, hle, hint⟩ := hc
  have hstd : StandardBorelSpace (Amb n × ProfilePath n k T) := inferInstance
  obtain ⟨γ, hγ, hmap⟩ := Bg.CouplingLift.proof
    (Amb n × ProfilePath n k T) (Amb n × ProfilePath n k T) _ _
    μ ν g g hg hg π ⟨hπ₁, hπ₂⟩
  let F := Prod.map g g
  have hF : Measurable F := hg.prodMap hg
  let V : (Amb n × ProfilePath n k T) × (Amb n × ProfilePath n k T) → ℝ≥0∞ :=
    fun p => 3 * (D (F p) + gridError (N := N) p.1.2 + gridError (N := N) p.2.2)
  have hE₁ : Measurable fun p : (Amb n × ProfilePath n k T) ×
      (Amb n × ProfilePath n k T) => gridError (N := N) p.1.2 :=
    measurable_gridError.comp (measurable_snd.comp measurable_fst)
  have hE₂ : Measurable fun p : (Amb n × ProfilePath n k T) ×
      (Amb n × ProfilePath n k T) => gridError (N := N) p.2.2 :=
    measurable_gridError.comp (measurable_snd.comp measurable_snd)
  have hV : Measurable V := (((hD.comp hF).add hE₁).add hE₂).const_mul _
  refine ⟨γ, V, hγ.1, hγ.2, hV, ?_, ?_⟩
  · have hh : ∀ᵐ p ∂γ, edist (F p).1.1 (F p).2.1 ^ 2 +
        edist (F p).1.2 (F p).2.2 ^ 2 ≤ D (F p) := by
      have he : ∀ᵐ p ∂γ.map F, edist p.1.1 p.2.1 ^ 2 +
          edist p.1.2 p.2.2 ^ 2 ≤ D p := by rwa [hmap]
      exact ae_of_ae_map hF.aemeasurable he
    filter_upwards [hh] with p hp
    have hdist := path_dist_sq hT hN p.1.2 p.2.2
    change edist p.1.1 p.2.1 ^ 2 +
      edist (gridSample hT hN p.1.2) (gridSample hT hN p.2.2) ^ 2 ≤ D (F p) at hp
    calc
      _ ≤ edist p.1.1 p.2.1 ^ 2 + 3 * (edist (gridSample hT hN p.1.2)
          (gridSample hT hN p.2.2) ^ 2 + gridError (N := N) p.1.2 +
          gridError (N := N) p.2.2) := add_le_add le_rfl hdist
      _ ≤ 3 * (edist p.1.1 p.2.1 ^ 2 +
          edist (gridSample hT hN p.1.2) (gridSample hT hN p.2.2) ^ 2 +
          gridError (N := N) p.1.2 + gridError (N := N) p.2.2) := by
        calc
          _ ≤ 3 * edist p.1.1 p.2.1 ^ 2 + 3 *
              (edist (gridSample hT hN p.1.2) (gridSample hT hN p.2.2) ^ 2 +
              gridError (N := N) p.1.2 + gridError (N := N) p.2.2) := by
            apply add_le_add _ le_rfl
            simpa only [mul_comm, mul_one, one_mul] using
              mul_le_mul_right (show (1 : ℝ≥0∞) ≤ 3 by norm_num) (edist p.1.1 p.2.1 ^ 2)
          _ = _ := by rw [← mul_add]; congr 1; ac_rfl
      _ ≤ V p := by dsimp [V]; gcongr
  · have hDint : (∫⁻ p, D (F p) ∂γ) ≤ ENNReal.ofReal (c ^ 2) := by
      rw [← lintegral_map hD hF, hmap]
      exact hint
    have hE₁int : (∫⁻ p, gridError (N := N) p.1.2 ∂γ) ≤ e₁ := by
      have he := lintegral_map (μ := γ)
        (f := fun p : Amb n × ProfilePath n k T => gridError (N := N) p.2)
        (measurable_gridError.comp measurable_snd) measurable_fst
      rw [hγ.1] at he
      rw [← he]
      exact h₁
    have hE₂int : (∫⁻ p, gridError (N := N) p.2.2 ∂γ) ≤ e₂ := by
      have he := lintegral_map (μ := γ)
        (f := fun p : Amb n × ProfilePath n k T => gridError (N := N) p.2)
        (measurable_gridError.comp measurable_snd) measurable_snd
      rw [hγ.2] at he
      rw [← he]
      exact h₂
    dsimp only [V]
    rw [lintegral_const_mul _ (show Measurable (fun p =>
      D (F p) + gridError (N := N) p.1.2 + gridError (N := N) p.2.2) from
        ((hD.comp hF).add hE₁).add hE₂),
      lintegral_add_left (show Measurable (fun p => D (F p) + gridError (N := N) p.1.2)
        from (hD.comp hF).add hE₁),
      lintegral_add_left (show Measurable (fun p => D (F p)) from hD.comp hF)]
    exact (mul_le_mul_right (add_le_add (add_le_add hDint hE₁int) hE₂int) _).trans hC

end SigmaModel.FieldPathCoupling
