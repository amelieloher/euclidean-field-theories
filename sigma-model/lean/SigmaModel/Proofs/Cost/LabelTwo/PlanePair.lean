module

public import SigmaModel.Proofs.Cost.LabelTwo.CopyField
public import SigmaModel.Proofs.Cost.LabelTwo.Pairing
public import SigmaModel.Proofs.Cost.LabelTwo.Averages

/-! The ordinary Cauchy–Schwarz bound for pair remainders, L4890–L4892 and L4911. -/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel.CostLabelTwo

open FormCalc

variable {n R : ℕ} [NeZero R] {β : ℝ} {Q : Finset (Site R R)} {m r : ℝ}
local notation "G" => Site R R
local notation "Ω" => Config G n
local notation "ν" => torusLaw β R R n

theorem plane_skew (τ : Bg.RotPlane n) :
    (planeGen τ.1.1 τ.1.2).transpose = -planeGen τ.1.1 τ.1.2 := by
  simp [planeGen, Matrix.transpose_sub, Matrix.transpose_single, neg_sub]

theorem plane_unit (τ : Bg.RotPlane n) :
    soNormSq (planeGen τ.1.1 τ.1.2) = 1 := by
  have hne : τ.1.1 ≠ τ.1.2 := τ.property.ne
  simp [soNormSq, planeGen, Matrix.transpose_sub, Matrix.transpose_single,
    Matrix.sub_mul, Matrix.mul_sub, hne, hne.symm]

omit [NeZero R] in
theorem plane_coord_le (τ : Bg.RotPlane n) (η : Ω) (x : G) (i : Fin n) :
    |rotField (planeGen τ.1.1 τ.1.2) η x i| ≤ 1 := by
  classical
  have hn (j : Fin n) : |(η x : Amb n) j| ≤ 1 :=
    (PiLp.norm_apply_le (η x : Amb n) j).trans (by simp)
  change |(planeGen τ.1.1 τ.1.2).mulVec (WithLp.ofLp (η x : Amb n)) i| ≤ 1
  rw [planeGen, Matrix.sub_mulVec, Matrix.single_mulVec, Matrix.single_mulVec]
  have hne : τ.1.1 ≠ τ.1.2 := τ.property.ne
  by_cases h1 : i = τ.1.1 <;> by_cases h2 : i = τ.1.2
  · exact (hne (h1.symm.trans h2)).elim
  · simpa [h1, hne] using hn τ.1.2
  · simpa [h2, hne.symm] using hn τ.1.1
  · simp [h1, h2]

omit [NeZero R] in
theorem rot_coord_measurable (A : Matrix (Fin n) (Fin n) ℝ) (x : G) (j : Fin n) :
    Measurable (fun η : Ω => rotField A η x j) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A).continuous.comp
      (continuous_subtype_val.comp (continuous_apply x)))).measurable

omit [NeZero R] in
theorem orderedPairField_measurable (A B : Matrix (Fin n) (Fin n) ℝ)
    (f : G → G → Ω → ℝ) (hf : ∀ x y, Measurable (f x y)) :
    Measurable (orderedPairField A B f) := by
  apply Measurable.of_eval
  intro I
  unfold orderedPairField
  exact (((hf _ _).mul (rot_coord_measurable A _ _)).mul
      (rot_coord_measurable B _ _)).sub
    (((hf _ _).mul (rot_coord_measurable A _ _)).mul (rot_coord_measurable B _ _))

/-- Square-integrable scalar pair coefficients give a square-integrable restricted array. -/
theorem orderedPairField_memLp (τ σ : Bg.RotPlane n)
    (f : G → G → Ω → ℝ) (hf : ∀ x y, Measurable (f x y))
    (hLp : ∀ x y, MemLp (f x y) 2 ν) :
    MemLp (localArray Q (orderedPairField (planeGen τ.1.1 τ.1.2)
      (planeGen σ.1.1 σ.1.2) f)) 2 ν := by
  have hprod (x y : G) (i j : Fin n) :
      MemLp (fun η => f x y η * rotField (planeGen τ.1.1 τ.1.2) η x i *
        rotField (planeGen σ.1.1 σ.1.2) η y j) 2 ν := by
    refine (hLp x y).of_le
      (((hf x y).mul (rot_coord_measurable _ _ _)).mul
        (rot_coord_measurable _ _ _)).aestronglyMeasurable (.of_forall fun η => ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (plane_coord_le σ η y j)).trans
      (mul_le_of_le_one_right (abs_nonneg _) (plane_coord_le τ η x i))
  apply MemLp.of_eval_piLp
  intro I
  exact ((hprod _ _ _ _).sub (hprod _ _ _ _)).const_mul _

/-- The exterior weight turns the unweighted 2m moment of a coefficient into a quadratic bound. -/
theorem weighted_square (hn : 0 < n) (hm : 1 < m) {v : Ω → ℝ}
    (hv : IsExteriorWeight ν Q m v) {f : Ω → ℝ}
    (hfmeas : Measurable f) (hf : MemLp f (ENNReal.ofReal (2 * m)) ν) :
    Integrable (fun η => v η * f η ^ 2) ν ∧
      (∫ η, v η * f η ^ 2 ∂ν) ≤ lpNorm f (ENNReal.ofReal (2 * m)) ν ^ 2 := by
  have hν : IsProbabilityMeasure ν := isProbabilityMeasure_torusLaw hn β R R
  have hve : MemLp v (ENNReal.ofReal (m / (m - 1))) ν :=
    (memLp_iff).2 (hv.norm_le.trans_lt ENNReal.one_lt_top)
  have hvn : lpNorm v (ENNReal.ofReal (m / (m - 1))) ν ≤ 1 := by
    rw [← toReal_eLpNorm]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hv.norm_le)
  have hpow :
      eLpNorm (fun η => ‖f η‖ ^ (2 : ℝ)) (ENNReal.ofReal m) ν =
        eLpNorm f (ENNReal.ofReal (2 * m)) ν ^ (2 : ℝ) := by
    rw [eLpNorm_norm_rpow f hf.aestronglyMeasurable (by norm_num),
      ← ENNReal.ofReal_mul (by linarith : 0 ≤ m), mul_comm m 2]
  have he : (fun η => f η ^ 2) = fun η => ‖f η‖ ^ (2 : ℝ) := by
    funext η
    simp [Real.norm_eq_abs, sq_abs]
  have hsq : MemLp (fun η => f η ^ 2) (ENNReal.ofReal m) ν := by
    rw [he, memLp_iff, hpow]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf.eLpNorm_ne_top
  have hsqnorm : lpNorm (fun η => f η ^ 2) (ENNReal.ofReal m) ν =
      lpNorm f (ENNReal.ofReal (2 * m)) ν ^ 2 := by
    rw [← toReal_eLpNorm, he, hpow, ← ENNReal.toReal_rpow, toReal_eLpNorm, Real.rpow_two]
  obtain ⟨h, _⟩ := Bg.LpTools.proof.2.2.1 Ω ν m (fun η => f η ^ 2)
    hm (hfmeas.pow_const 2) (.of_forall fun _ => sq_nonneg _) hsq
  exact (h v hve (.of_forall hv.nonneg) hvn).imp_right fun hh => hh.trans_eq hsqnorm

private theorem sum_indices_le (h : G → G → ℝ) (hh : ∀ x y, 0 ≤ h x y) :
    (∑ I : Idx Q n 2, h (I 0).1 (I 1).1) ≤
      (n : ℝ) ^ 2 * ∑ z : G × G, h z.1 z.2 := by
  classical
  let e := (finTwoArrowEquiv (Q × Fin n)).trans (Equiv.prodProdProdComm Q (Fin n) Q (Fin n))
  have he : (∑ I : Idx Q n 2, h (I 0).1 (I 1).1) =
      ∑ z : (Q × Q) × (Fin n × Fin n), h z.1.1 z.1.2 := by
    exact (e.sum_comp (fun z : (Q × Q) × (Fin n × Fin n) => h z.1.1 z.1.2))
  rw [he, Fintype.sum_prod_type (f := fun z : (Q × Q) × (Fin n × Fin n) => h z.1.1 z.1.2)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, ← pow_two, ← Finset.mul_sum]
  rw [Nat.cast_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  let emb : Q × Q ↪ G × G :=
    ⟨fun z => (z.1.val, z.2.val), fun x y hxy =>
      Prod.ext (Subtype.ext (congrArg Prod.fst hxy)) (Subtype.ext (congrArg Prod.snd hxy))⟩
  calc
    _ = ∑ z ∈ Finset.univ.map emb, h z.1 z.2 :=
      (Finset.sum_map Finset.univ emb (fun z : G × G => h z.1 z.2)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun z _ _ => hh z.1 z.2)

/-- The ordinary microscopic bound uses the square sum of coefficients; no volume factor
from the number of pairs is lost. -/
theorem orderedPairField_norm_sq (τ σ : Bg.RotPlane n) (f : G → G → Ω → ℝ) (η : Ω) :
    ‖localArray Q (orderedPairField (planeGen τ.1.1 τ.1.2)
      (planeGen σ.1.1 σ.1.2) f) η‖ ^ 2 ≤
      4 * (n : ℝ) ^ 2 * ∑ z : G × G, (f z.1 z.2 η) ^ 2 := by
  let W := orderedPairField (planeGen τ.1.1 τ.1.2) (planeGen σ.1.1 σ.1.2) f
  have hcoord (I : Idx Q n 2) :
      (W η (fun j => ((I j).1, (I j).2))) ^ 2 ≤
        2 * ((f (I 0).1 (I 1).1 η) ^ 2 + (f (I 1).1 (I 0).1 η) ^ 2) := by
    have hterm (x y : G) (i j : Fin n) :
        |f x y η * rotField (planeGen τ.1.1 τ.1.2) η x i *
          rotField (planeGen σ.1.1 σ.1.2) η y j| ≤ |f x y η| := by
      simp only [abs_mul]
      exact (mul_le_of_le_one_right (by positivity) (plane_coord_le σ η y j)).trans
        (mul_le_of_le_one_right (abs_nonneg _) (plane_coord_le τ η x i))
    have h := abs_sub_le
      (f (I 0).1 (I 1).1 η * rotField (planeGen τ.1.1 τ.1.2) η (I 0).1 (I 0).2 *
        rotField (planeGen σ.1.1 σ.1.2) η (I 1).1 (I 1).2) 0
      (f (I 1).1 (I 0).1 η * rotField (planeGen τ.1.1 τ.1.2) η (I 1).1 (I 1).2 *
        rotField (planeGen σ.1.1 σ.1.2) η (I 0).1 (I 0).2)
    simp only [sub_zero, zero_sub, abs_neg] at h
    have ha : |W η (fun j => ((I j).1, (I j).2))| ≤
        |f (I 0).1 (I 1).1 η| + |f (I 1).1 (I 0).1 η| :=
      h.trans (add_le_add (hterm (I 0).1 (I 1).1 (I 0).2 (I 1).2)
        (hterm (I 1).1 (I 0).1 (I 1).2 (I 0).2))
    have hb := pow_le_pow_left₀ (abs_nonneg _) ha 2
    nlinarith only [hb, sq_abs (W η (fun j => ((I j).1, (I j).2))),
      sq_abs (f (I 0).1 (I 1).1 η), sq_abs (f (I 1).1 (I 0).1 η),
      sq_nonneg (|f (I 0).1 (I 1).1 η| - |f (I 1).1 (I 0).1 η|)]
  have h0 (I : Idx Q n 2) :
      ‖localArray Q W η I‖ ^ 2 ≤ (W η (fun j => ((I j).1, (I j).2))) ^ 2 := by
    change ‖(Real.sqrt (2 : ℝ))⁻¹ * W η (fun j => ((I j).1, (I j).2))‖ ^ 2 ≤ _
    have hs : (Real.sqrt 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by norm_num)
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (Real.sqrt 2)⁻¹),
      Real.norm_eq_abs, mul_pow, sq_abs]
    apply mul_le_of_le_one_left (sq_nonneg _)
    simpa using pow_le_pow_left₀ (by positivity : 0 ≤ (Real.sqrt 2)⁻¹) hs 2
  rw [PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_sum fun I _ => (h0 I).trans (hcoord I)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hA := sum_indices_le (n := n) (Q := Q) (fun x y => (f x y η) ^ 2) (fun _ _ => sq_nonneg _)
  have hB := sum_indices_le (n := n) (Q := Q) (fun x y => (f y x η) ^ 2) (fun _ _ => sq_nonneg _)
  have hE : (∑ z : G × G, (f z.2 z.1 η) ^ 2) = ∑ z : G × G, (f z.1 z.2 η) ^ 2 :=
    (Equiv.prodComm G G).sum_comp (fun z : G × G => (f z.1 z.2 η) ^ 2)
  rw [hE] at hB
  linarith only [hA, hB]

/-- Pairing estimate for the remainders at level zero and the unseparated pairs. -/
theorem PairTest.ordinary_pair_bound (T : PairTest n R β r m Q) (hn : 0 < n) (hm : 1 < m)
    (τ σ : Bg.RotPlane n) (f : G → G → Ω → ℝ) (hf : ∀ x y, Measurable (f x y))
    (hLp : ∀ x y, MemLp (f x y) (ENNReal.ofReal (2 * m)) ν) :
    |costBoxPairing β Q T.weight
      (orderedPairField (planeGen τ.1.1 τ.1.2) (planeGen σ.1.1 σ.1.2) f) T.test| ≤
        2 * n * Real.sqrt (∑ z : G × G, (lpNorm (f z.1 z.2) (ENNReal.ofReal (2 * m)) ν) ^ 2) := by
  have : IsProbabilityMeasure ν := isProbabilityMeasure_torusLaw hn β R R
  let U := orderedPairField (planeGen τ.1.1 τ.1.2) (planeGen σ.1.1 σ.1.2) f
  have hU : MemLp (localArray Q U) 2 ν :=
    orderedPairField_memLp τ σ f hf fun x y =>
      (hLp x y).mono_exponent (by rw [← ENNReal.ofReal_ofNat]; gcongr; linarith)
  have hp := T.pairing_sq_le hn U (orderedPairField_measurable _ _ f hf) hU
  have hs (z : G × G) := weighted_square hn hm T.exterior (hf z.1 z.2) (hLp z.1 z.2)
  have hi : Integrable (fun η => 4 * (n : ℝ) ^ 2 *
      ∑ z : G × G, T.weight η * f z.1 z.2 η ^ 2) ν :=
    (integrable_finsetSum _ fun z _ => (hs z).1).const_mul _
  have hbound : (∫ η, T.weight η * ‖localArray Q U η‖ ^ 2 ∂ν) ≤
      4 * (n : ℝ) ^ 2 * ∑ z : G × G, (lpNorm (f z.1 z.2) (ENNReal.ofReal (2 * m)) ν) ^ 2 := by
    calc
      _ ≤ ∫ η, 4 * (n : ℝ) ^ 2 *
          ∑ z : G × G, T.weight η * f z.1 z.2 η ^ 2 ∂ν := by
        apply integral_mono_of_nonneg (.of_forall fun η => mul_nonneg
          (T.exterior.nonneg η) (sq_nonneg _)) hi
        filter_upwards [] with η
        rw [← Finset.mul_sum]
        calc
          _ ≤ T.weight η * (4 * (n : ℝ) ^ 2 * ∑ z : G × G, f z.1 z.2 η ^ 2) :=
            mul_le_mul_of_nonneg_left (orderedPairField_norm_sq τ σ f η) (T.exterior.nonneg η)
          _ = _ := by ring
      _ ≤ _ := by
        rw [integral_const_mul, integral_finsetSum _ (fun z _ => (hs z).1)]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => (hs z).2) (by positivity)
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  norm_num only
  exact hp.trans hbound

end SigmaModel.CostLabelTwo


