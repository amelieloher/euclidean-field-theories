module

public import SigmaModel.Proofs.Screen.PairScore.Tensor
public import SigmaModel.Proofs.Cost.TraceLow.Conditional
public import SigmaModel.Proofs.Bg.Laws.Tower.Fubini
public import SigmaModel.Statements.FormCalc.Subdivision
public import SigmaModel.Statements.FormCalc.CostForms
import SigmaModel.Proofs.Bg.Laws.Kernel.Locality
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Conditional averaging for the products in L5945–L5949. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.ScreenPairScore

open FormCalc Bg CostTraceLow

variable {n t w : ℕ}

/-- The Gibbs property is inherited by every subregion of the original conditional box. -/
theorem gibbs_subset (hn : 0 < n) (β : ℝ) {Q X : Finset (Site t w)} (hQ : Q ⊆ X)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hμ : μ.bind (condUpdate β X) = μ) : μ.bind (condUpdate β Q) = μ := by
  obtain ⟨κ, hκ, he⟩ := CondUpdateKernel.proof n t w hn β X
  obtain ⟨κ', hκ', he'⟩ := CondUpdateKernel.proof n t w hn β Q
  have h1 : condUpdate β X = ⇑κ := funext fun η => (he η).symm
  have h2 : condUpdate β Q = ⇑κ' := funext fun η => (he' η).symm
  rw [← hμ, h2, h1, Measure.bind_bind κ.measurable.aemeasurable κ'.measurable.aemeasurable]
  simp only [← h1, ← h2, fun η => (CondTower.proof n t w hn β Q X hQ η).1]

/-- The unweighted scalar inverse norm is exactly the degree-zero graph minimum. -/
theorem scalar_inverse_eq (β h : ℝ) (I : Finset (Site t w))
    (S : Config (Site t w) n → ℝ) (η : Config (Site t w) n) :
    screenScalarInverse β I η (fun _ => 1) S (fun _ => h) =
      minCost (fun _ => h / √β) (funCls (condLaw β I η) (fun q => S (glue I q η))) := by
  unfold screenScalarInverse screenWeightedLaw
  have he : (fun _ : Config I n => ENNReal.ofReal (1 : ℝ)) = 1 := by
    funext q
    exact ENNReal.ofReal_one
  rw [he, withDensity_one]

/-- An unweighted scalar inverse is measurable and bounded over exterior configurations. -/
theorem scalar_inverse_bounded (hn : 0 < n) (β h : ℝ) (I : Finset (Site t w))
    (S : Config (Site t w) n → ℝ) (hS : Continuous S) :
    let F (η : Config (Site t w) n) := screenScalarInverse β I η (fun _ => 1) S (fun _ => h)
    Measurable F ∧ (∀ η, 0 ≤ F η) ∧ ∃ C : ℝ, ∀ η, F η ≤ C := by
  intro F
  let W (q : Config (Site t w) n) (_ : Idx (Site t w) n 0) := S q
  have he (η : Config (Site t w) n) : F η = ‖boxPair β h I W η‖ ^ 2 := by
    dsimp only [F]
    rw [scalar_inverse_eq]
    rfl
  refine ⟨?_, fun η => by rw [he]; exact sq_nonneg _, ?_⟩
  · rw [funext he]
    exact ((boxPair_measurable hn β h I W
      (Measurable.of_eval fun _ => hS.measurable)).1).pow_const 2
  obtain ⟨C, hc⟩ := isCompact_univ.exists_bound_of_continuousOn hS.continuousOn
  refine ⟨C ^ 2, fun η => ?_⟩
  let ν := condLaw β I η
  have : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw hn β I η
  have hcont : Continuous fun q : Config I n => S (glue I q η) :=
    hS.comp (continuous_glue _ _)
  have hLp : MemLp (fun q : Config I n => S (glue I q η)) 2 ν :=
    hcont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm := FormCalc.Subdivision.class_memLp (FormLinks.fun_isClass hLp)
  dsimp only [F]
  rw [scalar_inverse_eq]
  refine (FormCalc.Subdivision.minCost_le_integral _ hm).trans ?_
  have hi := hm.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hi' : Integrable (fun q : Config I n =>
      ‖arr (funArr (ι := I) (n := n) (S (glue I q η)))‖ ^ 2) ν := by
    simpa using hi
  calc
    _ ≤ ∫ _ : Config I n, C ^ 2 ∂ν := by
      apply integral_mono hi' (integrable_const _)
      intro q
      dsimp only
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_unique]
      simp only [arr, funArr, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, inv_one,
        WithLp.ofLp_toLp, RCLike.ofReal_real_eq_id, id_eq, one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (hc _ (Set.mem_univ _)) 2
    _ = _ := by simp

/-- The scalar inverse on a region is determined by its exterior. -/
theorem scalar_inverse_locality (β h : ℝ) (I : Finset (Site t w))
    (S : Config (Site t w) n → ℝ) (η η' : Config (Site t w) n)
    (hη : Set.EqOn η η' (exteriorNeighbours I))
    (hS : ∀ q : Config I n, S (glue I q η) = S (glue I q η')) :
    screenScalarInverse β I η (fun _ => 1) S (fun _ => h) =
      screenScalarInverse β I η' (fun _ => 1) S (fun _ => h) := by
  rw [scalar_inverse_eq, scalar_inverse_eq,
    CondLawLocality.proof n t w β I η η' hη, funext hS]

private theorem rotCost_nonneg {ι : Type} [Fintype ι] (ν : Measure (Config ι n))
    {α : ℝ} (hα : 0 ≤ α) (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ rotCost ν α A := by
  unfold rotCost
  apply Real.sInf_nonneg
  rintro c ⟨V, W, _, rfl⟩
  have h₁ : 0 ≤ oneFormSq ν (fun q x => rotField A q x - W q x) :=
    integral_nonneg fun q => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₂ : 0 ≤ twoFormSq ν V := integral_nonneg fun q => by
    apply div_nonneg _ (by norm_num)
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  positivity

/-- One coordinate-plane cost is bounded by the trace. -/
theorem plane_cost_le_trace (hn : 3 ≤ n) {β r : ℝ} (hβ : 0 < β)
    (a : Site t w) (s : ℕ) (η : Config (Site t w) n)
    (A : Fin n × Fin n) (hA : A ∈ planes n) :
    rotCost (condLaw β (square a s) η) (β / r ^ 2) (planeGen A.1 A.2) ≤
      ((n : ℝ) - 1) * traceRatio β r a s η := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  let ν := condLaw β (square a s) η
  let K (p : Fin n × Fin n) := rotCost ν (β / r ^ 2) (planeGen p.1 p.2)
  change K A ≤ ((n : ℝ) - 1) * (traceCost ν (β / r ^ 2) / ((n : ℝ) - 1))
  rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hn'.ne')]
  exact Finset.single_le_sum (f := K) (fun p _ => rotCost_nonneg ν (by positivity) _) hA

/-- Conditional averaging of a trace against an exterior multiplier. -/
theorem exterior_product (hn : 0 < n) (β : ℝ) (Y : Finset (Site t w))
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hμ : μ.bind (condUpdate β Y) = μ)
    (G Z : Config (Site t w) n → ℝ) (hG : ∀ η q, G (glue Y q η) = G η)
    (hm : Integrable (fun η => G η * Z η) μ) :
    Integrable (fun η => G η * ∫ q, Z (glue Y q η) ∂condLaw β Y η) μ ∧
    (∫ η, G η * ∫ q, Z (glue Y q η) ∂condLaw β Y η ∂μ) =
      ∫ η, G η * Z η ∂μ := by
  have h := (CondLawFubini.proof n t w hn β μ Y hμ ℝ _ hm).2
  have he (η : Config (Site t w) n) : (∫ q, G (glue Y q η) * Z (glue Y q η)
      ∂condLaw β Y η) = G η * ∫ q, Z (glue Y q η) ∂condLaw β Y η := by
    simp_rw [hG, integral_const_mul]
  simpa only [he] using h

/-- The trace subdivision in a larger rotation region, paired with a scalar inverse on its
exterior. The scalar multiplier is kept throughout conditional averaging. -/
theorem averaged_rotation_product (hSub : CostSub.Stmt) (hTrace : TraceRatioBounds.Stmt)
    (hn : 3 ≤ n) {β h B : ℝ} (hβ : 0 < β) (hh : 0 < h) (hB : 1 ≤ B)
    {D Y : Finset (Site t w)} {s : ℕ} (hs : 0 < s)
    (I : Type) [Fintype I] (a : I → Site t w)
    (hdis : ∀ i j, i ≠ j → Disjoint (square (a i) s) (square (a j) s))
    (hsub : ∀ i, square (a i) s ⊆ Y)
    (hcover : ∀ x, x ∈ D ↔ ∃ i, x ∈ square (a i) s)
    (A : Fin n × Fin n) (hA : A ∈ planes n)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hμ : μ.bind (condUpdate β Y) = μ)
    (G : Config (Site t w) n → ℝ) (hG : ∀ η q, G (glue Y q η) = G η)
    (hGm : Measurable G) (hG₀ : ∀ η, 0 ≤ G η) (C : ℝ) (hGC : ∀ η, G η ≤ C)
    (M : ℝ)
    (hbound : ∀ i, (∫ η, G η * (β * traceRatio β (h / B) (a i) s η) ∂μ) ≤ M) :
    let R (η : Config (Site t w) n) :=
      minCost (fun _ => h / √β) (boxCls β Y (rotation D (planeGen A.1 A.2)) η)
    Integrable (fun η => R η * G η) μ ∧
      (∫ η, R η * G η ∂μ) ≤ ((n : ℝ) - 1) / β * M * ∑ i, ((square (a i) s).card : ℝ) := by
  classical
  intro R
  let Z (i : I) (η : Config (Site t w) n) := traceRatio β (h / B) (a i) s η
  have hB' : 0 < B := by linarith
  have hnh : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hZ (i : I) := (hTrace n t w (by omega) β hβ (a i) s hs).1 (h / B) (by positivity)
  have hZa (i : I) (η : Config (Site t w) n) : 0 ≤ Z i η ∧ Z i η ≤ 1 := (hZ i).2.1 η
  have hA' : (planeGen A.1 A.2).transpose = -planeGen A.1 A.2 := by
    simp [planeGen, Matrix.transpose_sub, Matrix.transpose_single, neg_sub]
  have htile (i : I) : (square (a i) s).Nonempty := by
    refine ⟨a i, Finset.mem_image.mpr ⟨(0,0), ?_, by simp⟩⟩
    simp [hs]
  have hR (η : Config (Site t w) n) :
      R η ≤ ((n : ℝ) - 1) * ∑ i, ((square (a i) s).card : ℝ) *
        ∫ q, Z i (glue Y q η) ∂condLaw β Y η := by
    let ν := condLaw β Y η
    have : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw (by omega) β Y η
    let r := fun _ : I => h / B
    let c := fun _ : I => (1 : ℝ)
    let f := fun x : Site t w => if x ∈ D then (1 : ℝ) else 0
    have hf (i : I) (x : Site t w) (hx : x ∈ square (a i) s) : f x = 1 := by
      simp [f, (hcover x).2 ⟨i,hx⟩]
    have hzero (x : Site t w) (hx : ∀ i, x ∉ square (a i) s) : f x = 0 := by
      simp [f, hcover, hx]
    have hsubcost := hSub n t w (by omega) β h hβ hh Y η I (fun i => square (a i) s)
      hdis (fun i => ⟨hsub i, htile i⟩) r c
      (fun _ => ⟨by positivity, div_le_self hh.le hB⟩) f hf hzero _ hA'
    have hcost (i : I) (q : Config Y n) :=
      plane_cost_le_trace hn hβ (a i) s (glue Y q η) A hA (r := h / B)
    have hint (i : I) : Integrable (fun q => Z i (glue Y q η)) ν := by
      apply Integrable.of_bound
        ((hZ i).1.comp (continuous_glue _ _).measurable).aestronglyMeasurable 1
      exact .of_forall fun q => by
        change ‖Z i (glue Y q η)‖ ≤ 1
        rw [Real.norm_of_nonneg (hZa i _).1]
        exact (hZa i _).2
    have hpoint (i : I) := integral_mono (hsubcost.1 i) ((hint i).const_mul _) (hcost i)
    dsimp only [r,c] at hsubcost
    simp only [one_pow, one_mul] at hsubcost
    refine hsubcost.2.trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hp := hpoint i
    rw [integral_const_mul] at hp
    calc
      _ ≤ ((square (a i) s).card : ℝ) * (((n : ℝ) - 1) * ∫ q, Z i (glue Y q η) ∂ν) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
  have hR₀ (η : Config (Site t w) n) : 0 ≤ R η := sq_nonneg _
  have hRmeas : Measurable R :=
    ((boxPair_measurable (by omega) β h Y _ (rotation_continuous D _).measurable).1).pow_const 2
  have hRbd (η : Config (Site t w) n) : R η ≤ ((n : ℝ) - 1) * ∑ i, ((square (a i) s).card : ℝ) := by
    let ν := condLaw β Y η
    have : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw (by omega) β Y η
    refine (hR η).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hnh)
    have hzi : Integrable (fun q => Z i (glue Y q η)) ν :=
      Integrable.of_bound ((hZ i).1.comp (continuous_glue _ _).measurable).aestronglyMeasurable 1
        (.of_forall fun q => by
        change ‖Z i (glue Y q η)‖ ≤ 1
        rw [Real.norm_of_nonneg (hZa i _).1]
        exact (hZa i _).2)
    have hb := integral_mono hzi (integrable_const 1) (fun q => (hZa i (glue Y q η)).2)
    have hba : (∫ q, Z i (glue Y q η) ∂ν) ≤ 1 := by simpa using hb
    simpa using mul_le_mul_of_nonneg_left hba (show 0 ≤ ((square (a i) s).card : ℝ) by positivity)
  have hi : Integrable (fun η => R η * G η) μ :=
    Integrable.of_bound (hRmeas.mul hGm).aestronglyMeasurable
      (((n : ℝ) - 1) * (∑ i, ((square (a i) s).card : ℝ)) * C)
      (.of_forall fun η => by
        rw [Real.norm_of_nonneg (mul_nonneg (hR₀ η) (hG₀ η))]
        exact mul_le_mul (hRbd η) (hGC η) (hG₀ η) (by positivity))
  have hzInt (i : I) : Integrable (fun η => G η * Z i η) μ :=
    Integrable.of_bound (hGm.mul (hZ i).1).aestronglyMeasurable C
      (.of_forall fun η => by
        rw [Real.norm_of_nonneg (mul_nonneg (hG₀ η) (hZa i η).1)]
        exact (mul_le_of_le_one_right (hG₀ η) (hZa i η).2).trans (hGC η))
  have hfub (i : I) := exterior_product (by omega) β Y μ hμ G (Z i) hG (hzInt i)
  have hBnd (i : I) : (∫ η, G η * Z i η ∂μ) ≤ M / β := by
    have h := hbound i
    change (∫ η, G η * (β * Z i η) ∂μ) ≤ M at h
    simp_rw [mul_left_comm _ β, integral_const_mul] at h
    exact (le_div_iff₀ hβ).2 (by linarith)
  refine ⟨hi, ?_⟩
  let g (i : I) (η : Config (Site t w) n) := G η * ∫ q, Z i (glue Y q η) ∂condLaw β Y η
  calc
    _ ≤ ∫ η, ((n : ℝ) - 1) * ∑ i, ((square (a i) s).card : ℝ) * g i η ∂μ := by
      apply integral_mono hi ((integrable_finsetSum _ (fun i _ =>
        (hfub i).1.const_mul _)).const_mul _)
      intro η
      have h := mul_le_mul_of_nonneg_right (hR η) (hG₀ η)
      convert h using 1
      dsimp only
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = ((n : ℝ) - 1) * ∑ i, ((square (a i) s).card : ℝ) * ∫ η, G η * Z i η ∂μ := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hfub i).1.const_mul _)]
      simp only [integral_const_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (hfub i).2
    _ ≤ _ := by
      calc
        _ ≤ ((n : ℝ) - 1) * ∑ i, ((square (a i) s).card : ℝ) * (M / β) := by
          apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hnh
          exact mul_le_mul_of_nonneg_left (hBnd i) (by positivity)
        _ = _ := by rw [← Finset.sum_mul]; ring

end SigmaModel.ScreenPairScore




