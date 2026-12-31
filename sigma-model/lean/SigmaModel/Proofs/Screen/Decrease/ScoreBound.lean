module
public import SigmaModel.Proofs.Screen.Decrease.Sources
public import SigmaModel.Proofs.Screen.Decrease.Geometry
public import SigmaModel.Proofs.Tools.SphereBasics.Box
public import SigmaModel.Proofs.Screen.PairScore.VarianceBound
public import SigmaModel.Proofs.Screen.CommTwo.ProfileBounds

/-! Uniform pointwise score bounds for the discarded strip in L6069–L6072. -/

public section
open MeasureTheory
open scoped InnerProductSpace
namespace SigmaModel.ScreenDecrease
open FormCalc Bg

variable {n t w : ℕ}

/-- The lattice score is bounded in terms of the sum of the absolute profile weights. -/
theorem score_abs_le (β : ℝ) (hβ : 0 ≤ β) (X : Finset (Site t w))
    (A : Fin n × Fin n) (hA : A ∈ planes n) (f : Site t w → ℝ)
    (q : Config (Site t w) n) :
    |screenBoxScore β X (planeGen A.1 A.2) f q| ≤ 8*β*∑ x : X, |f x| := by
  let c := bondCount (Subtype.val : X → Site t w)
  let g := exteriorField X q
  let a (x : X) := Matrix.toEuclideanLin (planeGen A.1 A.2) (q x.val : Amb n)
  have ha (x : X) : ‖a x‖ ≤ 1 := ScreenPairScore.plane_rotation_norm A hA (q x)
  have ht (x y : X) : |⟪a x, (q y.val : Amb n)⟫_ℝ| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    have h := norm_inner_le_norm (𝕜 := ℝ) (a x) (q y.val : Amb n)
    rw [mem_sphere_zero_iff_norm.mp (q y.val).property, mul_one] at h
    exact h.trans (ha x)
  have hg (x : X) : |⟪a x, g x⟫_ℝ| ≤ 4 := by
    rw [← Real.norm_eq_abs]
    refine (norm_inner_le_norm _ _).trans ?_
    have h := mul_le_mul (ha x) (Tools.exteriorField_norm_le_four X q x)
      (norm_nonneg (g x)) zero_le_one
    simpa [g] using h
  have hc (x y : X) : 0 ≤ c x y := Tools.bondCount_nonneg Subtype.val x y
  have hrow (x : X) : ∑ y : X, c x y ≤ 4 := ScreenInterior.boxBond_row x
  have hcol (y : X) : ∑ x : X, c x y ≤ 4 := by
    calc
      _ = ∑ x : X, c y x := Finset.sum_congr rfl (fun x _ => Tools.bondCount_symm _ x y)
      _ ≤ _ := hrow y
  let N := ∑ x : X, |f x|
  have hs : |∑ x : X, ∑ y : X, c x y*(f x-f y)*⟪a x,(q y.val : Amb n)⟫_ℝ| ≤
      8*N := by
    calc
      _ ≤ ∑ x : X, ∑ y : X, c x y*(|f x|+|f y|) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg (hc x y)]
        exact mul_le_of_le_one_right (mul_nonneg (hc x y) (abs_nonneg _)) (ht x y) |>.trans
          (mul_le_mul_of_nonneg_left (abs_sub _ _) (hc x y))
      _ = (∑ x : X, (∑ y : X, c x y)*|f x|) +
          (∑ y : X, (∑ x : X, c x y)*|f y|) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [show (∑ x : X, ∑ y : X, c x y * |f y|) =
          ∑ y : X, ∑ x : X, c x y * |f y| from Finset.sum_comm]
        simp_rw [← Finset.sum_mul]
      _ ≤ 8*N := by
        have h₁ : (∑ x : X, (∑ y : X, c x y)*|f x|) ≤ 4*N := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hrow x) (abs_nonneg _)
        have h₂ : (∑ y : X, (∑ x : X, c x y)*|f y|) ≤ 4*N := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hcol y) (abs_nonneg _)
        linarith
  have he : |∑ x : X, f x*⟪a x,g x⟫_ℝ| ≤ 4*N := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => by
      rw [abs_mul, mul_comm 4]
      exact mul_le_mul_of_nonneg_left (hg x) (abs_nonneg _)
  change |-(β*((∑ x : X, ∑ y : X, c x y*(f x-f y)*⟪a x,(q y.val : Amb n)⟫_ℝ)/2 +
    ∑ x : X, f x*⟪a x,g x⟫_ℝ))| ≤ _
  rw [abs_neg, abs_mul, abs_of_nonneg hβ]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hβ).trans ?_
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h := mul_le_mul_of_nonneg_left (add_le_add
    (div_le_div_of_nonneg_right hs (by norm_num : (0 : ℝ) ≤ 2)) he) hβ
  exact h.trans_eq (by dsimp [N]; ring)

/-- Each profile supported in a ball of Euclidean radius 2v has O(v²) total amplitude. -/
theorem profile_mass_le (X : Finset (Site t w)) (y : Site t w)
    (F : Amb 2 → ℝ) {v C : ℝ} (hv : 1 ≤ v) (hC : 0 ≤ C)
    (hF : ∀ z, |F z| ≤ C) (hzero : ∀ z, 2*v ≤ ‖z‖ → F z = 0) :
    (∑ x : X, |screenProfileAt F y x|) ≤ 49*C*v^2 := by
  classical
  let R := ⌈2*v⌉₊
  let D := X.filter fun x => screenProfileAt F y x ≠ 0
  have hdist (x : Site t w) (hx : x ∈ D) : siteMaxDist x y ≤ R := by
    have he := (Finset.mem_filter.mp hx).2
    let z : Amb 2 := WithLp.toLp 2
      ![((x.1-y.1).valMinAbs : ℝ), ((x.2-y.2).valMinAbs : ℝ)]
    have h : ‖z‖ < 2*v := lt_of_not_ge fun hz => he (hzero z hz)
    have h₁ := PiLp.norm_apply_le z (0 : Fin 2)
    have h₂ := PiLp.norm_apply_le z (1 : Fin 2)
    have hd : (siteMaxDist x y : ℝ) ≤ ‖z‖ := by
      unfold siteMaxDist
      simp only [Nat.cast_max]
      apply max_le
      · have h' : |((x.1-y.1).valMinAbs : ℝ)| ≤ ‖z‖ := by
          simpa only [z, Matrix.cons_val_zero, Real.norm_eq_abs] using h₁
        rw [← Int.cast_abs, Int.abs_eq_natAbs] at h'
        exact h'
      · have h' : |((x.2-y.2).valMinAbs : ℝ)| ≤ ‖z‖ := by
          simpa only [z, Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs] using h₂
        rw [← Int.cast_abs, Int.abs_eq_natAbs] at h'
        exact h'
    have hd' : (siteMaxDist x y : ℝ) ≤ R := hd.trans (h.le.trans (Nat.le_ceil _))
    exact_mod_cast hd'
  have hcard : D.card ≤ (2*R+1)^2 := by
    have h := ScreenCommTwo.pairCardLEOfDist {y} D (fun _ => True) R
      (fun x hx z hz _ => by
        rw [Finset.mem_singleton.mp hx, ScreenCommTwo.maxDist_symm]
        exact hdist z hz)
    simpa only [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_product,
      Finset.card_singleton, one_mul, mul_one] using h
  have hsum : (∑ x : X, |screenProfileAt F y x|) =
      ∑ x ∈ D, |screenProfileAt F y x| := by
    calc
      _ = ∑ x ∈ X, |screenProfileAt F y x| :=
        (Finset.sum_subtype X (fun _ => Iff.rfl) (fun x => |screenProfileAt F y x|)).symm
      _ = _ := by
        unfold D
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : screenProfileAt F y x = 0 <;> simp [hx]
  have hR : (R : ℝ) ≤ 2*v+1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*v)).le
  rw [hsum]
  calc
    _ ≤ D.card*C := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun x _ => hF _
    _ ≤ (2*(R : ℝ)+1)^2*C := by
      gcongr
      exact_mod_cast hcard
    _ ≤ _ := by
      have h' : (2*(R : ℝ)+1)^2 ≤ (7*v)^2 := by
        apply pow_le_pow_left₀ (by positivity)
        linarith
      nlinarith [mul_le_mul_of_nonneg_right h' hC]


/-- The discarded score has a norm bounded by βv² times the square root of the box area. -/
theorem discarded_score_norm (n : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ {t w : ℕ} (β v : ℝ), 0 ≤ β → 1 ≤ v →
      ∀ (F : Amb 2 → ℝ), (∀ z, |F z| ≤ C) → (∀ z, 2*v ≤ ‖z‖ → F z = 0) →
      ∀ (X : Finset (Site t w)) (P : Set (Site t w))
      (A : Fin n × Fin n), A ∈ planes n → ∀ (η : Config (Site t w) n),
      0 < n →
      ‖boxCls β X (fun q I => (commOneSource β X
        (fun x y => screenProfileAt F y x) A P q I : ℂ)) η‖ ≤ D*β*v^2*√(X.card : ℝ) := by
  classical
  let matrix (A B : Fin n × Fin n) := Matrix.toEuclideanCLM (𝕜 := ℝ)
    (screenComm (planeGen A.1 A.2) (planeGen B.1 B.2))
  let K := 1 + ∑ A ∈ planes n, ∑ B ∈ planes n, ‖matrix A B‖
  have hK : 0 < K := by dsimp [K]; positivity
  let B := 8*49*C*K*(planes n).card
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨1+B*√n, by positivity, ?_⟩
  intro t w β v hβ hv F hF hzero X P A hA η hn
  let V : Config (Site t w) n → Idx (Site t w) n 1 → ℂ :=
    fun q I => (commOneSource β X (fun x y => screenProfileAt F y x) A P q I : ℂ)
  have hcoord (q : Config (Site t w) n) (I : Idx (Site t w) n 1) :
      ‖V q I‖ ≤ B*β*v^2 := by
    rw [show V q I = (commOneSource β X (fun x y => screenProfileAt F y x) A P q I : ℂ)
      from rfl, Complex.norm_real, Real.norm_eq_abs]
    unfold commOneSource
    split_ifs
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hbi (b : Fin n × Fin n) (hb : b ∈ planes n) :
          |rotField (screenComm (planeGen A.1 A.2) (planeGen b.1 b.2))
            q (I 0).1 (I 0).2| ≤ K := by
        have h : ‖matrix A b‖ ≤ K := by
          have h₁ := Finset.single_le_sum (fun b _ => norm_nonneg (matrix A b)) hb
          have h₂ : ∑ b ∈ planes n, ‖matrix A b‖ ≤
              ∑ a ∈ planes n, ∑ b ∈ planes n, ‖matrix a b‖ :=
            Finset.single_le_sum (fun a _ => Finset.sum_nonneg
              fun b _ => norm_nonneg (matrix a b)) hA
          dsimp [K]
          linarith
        have he := (matrix A b).le_opNorm (q (I 0).1 : Amb n)
        rw [mem_sphere_zero_iff_norm.mp (q (I 0).1).property, mul_one] at he
        exact (PiLp.norm_apply_le (rotField _ q (I 0).1) (I 0).2).trans
          (he.trans h)
      have hp (b : Fin n × Fin n) (hb : b ∈ planes n) :
          |screenBoxScore β X (planeGen b.1 b.2) (fun x => screenProfileAt F (I 0).1 x) q| ≤
            8*β*(49*C*v^2) :=
        (score_abs_le β hβ X b hb _ q).trans
          (mul_le_mul_of_nonneg_left (profile_mass_le X (I 0).1 F hv hC hF hzero) (by positivity))
      calc
        _ ≤ ∑ b ∈ planes n, (8*β*(49*C*v^2))*K := by
          apply Finset.sum_le_sum
          intro b hb
          rw [abs_mul]
          exact mul_le_mul (hp b hb) (hbi b hb) (abs_nonneg _) (by positivity)
        _ = _ := by simp [B]; ring
    · rw [abs_zero]
      positivity
  let ν := condLaw β X η
  let := isProbabilityMeasure_condLaw hn β X η
  have hV I : Continuous fun q => V q I :=
    Complex.continuous_ofReal.comp (commOneSource_continuous _ X _ A P I)
  have hmem : MemLp (fun q => arr (boxArr X V η q)) 2 ν :=
    continuous_array_memLp _ (fun I => (hV _).comp (continuous_glue X η))
  have hbound (q : Config X n) :
      ‖arr (boxArr X V η q)‖ ≤ (B*√n)*β*v^2*√(X.card : ℝ) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ I : Idx X n 1, ‖arr (boxArr X V η q) I‖^2 ≤
        (X.card : ℝ)*n*(B*β*v^2)^2 := by
      calc
        _ ≤ ∑ I : Idx X n 1, (B*β*v^2)^2 := by
          apply Finset.sum_le_sum
          intro I _
          apply pow_le_pow_left₀ (norm_nonneg _) _ 2
          simpa [arr, boxArr] using hcoord (glue X q η) (fun i => ((I i).1.val,(I i).2))
        _ = _ := by simp [Idx, Fintype.card_coe]
    refine hsum.trans_eq ?_
    simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
      Real.sq_sqrt (Nat.cast_nonneg X.card)]
    ring
  change ‖cls ν (boxArr X V η)‖ ≤ _
  exact (cls_norm_le _ hmem (by positivity) hbound).trans (by
    calc
      _ ≤ (1+B*√n)*β*v^2*√(X.card : ℝ) := by gcongr; linarith)


end SigmaModel.ScreenDecrease
