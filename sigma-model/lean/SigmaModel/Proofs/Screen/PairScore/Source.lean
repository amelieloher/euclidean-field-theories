module

public import SigmaModel.Proofs.Screen.PairScore.Geometry
public import SigmaModel.Proofs.Cluster.Profile.Support
public import SigmaModel.Proofs.Cost.ExteriorTwo.RotationFields
public import SigmaModel.Statements.Screen.Hole
import SigmaModel.Proofs.Tools.SphereBasics.Box
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Score fields and their support, L5909–L5927. -/

public section

open MeasureTheory

namespace SigmaModel.ScreenPairScore

open FormCalc Bg ScreenRouting PathGeometry CostExteriorTwo

variable {n t w : ℕ}

/-- On the collar of the hole both translates are constant; on the box boundary both vanish. -/
theorem profile_support {χ : Amb 2 → ℝ} (hχ : IsScreenCutoff χ)
    {r : ℕ} (hr : 0 < r) {v : ℝ} (hv : Real.exp 1 * screenProfileInner r (1/100) ≤ v)
    (ht : t = 0 ∨ 3 ≤ t) (hw : w = 0 ∨ 3 ≤ w)
    {X : Finset (Site t w)} {y : Site t w} {f : Site t w → ℝ} {d : ℝ}
    (hf : IsScreenScoreProfile X r (screenProfileInner r (1/100)) v χ y f d) :
    (∀ x z, siteMaxDist y x ≤ 8 * r + 1 → siteMaxDist y z ≤ 8 * r + 1 → f x = f z) ∧
    (∀ x, (∃ x' ∉ X, siteDist x x' ≤ 1) → f x = 0) := by
  have hrev (x : Site t w) (hx : siteMaxDist y x ≤ 8 * r + 1) :
      max (x.1 - y.1).valMinAbs.natAbs (x.2 - y.2).valMinAbs.natAbs ≤ 8 * r + 1 := by
    rw [maxDist_comm y x] at hx
    exact hx
  obtain ⟨hm, hprof⟩ := hf
  dsimp only at hprof
  rcases hprof with ⟨rfl, rfl⟩ | ⟨z, hz, rfl, rfl⟩
  · have h := ScreenProfileSupport.proof χ hχ (1/100) (by norm_num) (by norm_num) r hr
      v hv t w ht hw X y y hm (by simp)
    exact ⟨fun x z hx hz => (h.1 x (hrev x hx)).1.trans (h.1 z (hrev z hz)).1.symm,
      fun x hx => (h.2 x hx).1⟩
  · have hnorm : (↑((z.1 - y.1).valMinAbs.natAbs) : ℝ) ^ 2 +
        (↑((z.2 - y.2).valMinAbs.natAbs) : ℝ) ^ 2 ≤ (3 * (r : ℝ)) ^ 2 := by
      have he := pow_le_pow_left₀ (norm_nonneg _) hz 2
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at he
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs] at he
      simpa only [Nat.cast_natAbs, Int.cast_abs, sq_abs] using he
    have h := ScreenProfileSupport.proof χ hχ (1/100) (by norm_num) (by norm_num) r hr
      v hv t w ht hw X y z hm hnorm
    refine ⟨fun x x' hx hx' => ?_, fun x hx => ?_⟩
    · dsimp only
      rw [(h.1 x (hrev x hx)).1, (h.1 x (hrev x hx)).2,
        (h.1 x' (hrev x' hx')).1, (h.1 x' (hrev x' hx')).2]
    · dsimp only
      rw [(h.2 x hx).1, (h.2 x hx).2, sub_self]

/-- Continuity of the box score on the entire product of spins. -/
theorem box_score_continuous (β : ℝ) (X : Finset (Site t w))
    (A : Matrix (Fin n) (Fin n) ℝ) (f : Site t w → ℝ) :
    Continuous (screenBoxScore β X A f) := by
  unfold screenBoxScore rotScore exteriorField ambient
  have h (x : Site t w) : Continuous (fun η : Config (Site t w) n => (η x : Amb n)) :=
    continuous_subtype_val.comp (continuous_apply x)
  have hA (x : Site t w) :
      Continuous (fun η : Config (Site t w) n => Matrix.toEuclideanLin A (η x : Amb n)) :=
    (Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp (h x)
  have he (x : X) : Continuous (fun η : Config (Site t w) n =>
      ∑ i : Fin 2, ((if x.val + step t w i ∈ X then 0 else (η (x.val + step t w i) : Amb n)) +
        (if x.val - step t w i ∈ X then 0 else (η (x.val - step t w i) : Amb n)))) := by
    apply continuous_finsetSum
    intro i _
    apply Continuous.add <;> split <;> first | exact continuous_const | exact h _
  simp only [Finset.restrict, RCLike.ofReal_real_eq_id, id_eq]
  fun_prop

/-- The field supported on the rotation labels in the chosen tile. -/
@[expose] noncomputable def scoreField (D X : Finset (Site t w)) (β : ℝ)
    (A A' : Matrix (Fin n) (Fin n) ℝ) (f : Site t w → ℝ) :
    Config (Site t w) n → Idx (Site t w) n 1 → ℂ :=
  fun q I => ↑(if (I 0).1 ∈ D then
    screenBoxScore β X A f q * rotField A' q (I 0).1 (I 0).2 else 0)

theorem scoreField_continuous (D X : Finset (Site t w)) (β : ℝ)
    (A A' : Matrix (Fin n) (Fin n) ℝ) (f : Site t w → ℝ) (I : Idx (Site t w) n 1) :
    Continuous (fun q => scoreField D X β A A' f q I) := by
  apply Complex.continuous_ofReal.comp
  by_cases h : (I 0).1 ∈ D
  · simp only [h, ite_true]
    have hc : Continuous fun q : Config (Site t w) n =>
        rotField A' q (I 0).1 (I 0).2 := by
      simpa only [supportedRotation, h, ite_true] using
        supportedRotation_continuous D A' (I 0)
    exact (box_score_continuous β X A f).mul hc
  · simp only [h, ite_false]
    exact continuous_const

theorem scoreField_fibre (D X Z : Finset (Site t w)) (β : ℝ)
    (A A' : Matrix (Fin n) (Fin n) ℝ) (hA' : A'.transpose = -A') (f : Site t w → ℝ)
    (η : Config (Site t w) n) (q : Config Z n) :
    arr (boxArr Z (scoreField D X β A A' f) η q) ∈ fibre ℂ q 1 := by
  constructor
  · intro I k l hkl
    exact False.elim (hkl (Subsingleton.elim _ _))
  · intro I k z
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    by_cases hz : z.val ∈ D
    · simp only [arr, boxArr, scoreField, Function.update_self, hz, ite_true,
        WithLp.ofLp_toLp, Nat.factorial_one, Nat.cast_one, Real.sqrt_one, inv_one,
        RCLike.ofReal_one, one_mul, Complex.ofReal_mul]
      unfold rotField
      rw [glue_of_mem q η z.property]
      have ht := rotation_tangent A' hA' q z
      have ht' := congrArg Complex.ofReal ht
      push_cast at ht'
      unfold rotField at ht'
      simp only [mul_left_comm _ (↑(screenBoxScore β X A f (glue Z q η)) : ℂ),
        ← Finset.mul_sum]
      exact (congrArg (fun a : ℂ => ↑(screenBoxScore β X A f (glue Z q η)) * a) ht').trans
        (mul_zero _)
    · simp [arr, boxArr, scoreField, hz]

private theorem bond_dist {X : Finset (Site t w)} {x y : X}
    (h : bondCount (Subtype.val : X → Site t w) x y ≠ 0) :
    siteDist x.val y.val ≤ 1 := by
  by_contra! h'
  apply h
  unfold bondCount
  apply Finset.sum_eq_zero
  intro i _
  have hx : y.val ≠ x.val + step t w i := by
    intro e
    exact h'.not_ge (e ▸ dist_step_le (x.val, i))
  have hy : x.val ≠ y.val + step t w i := by
    intro e
    exact h'.not_ge ((dist_comm x.val y.val).trans_le (e ▸ dist_step_le (y.val, i)))
  simp [hx, hy]

/-- The boundary terms of the original score vanish for a profile with interior support. -/
theorem score_internal (β : ℝ) (X : Finset (Site t w))
    (A : Matrix (Fin n) (Fin n) ℝ) (f : Site t w → ℝ)
    (hf : ∀ x, (∃ x' ∉ X, siteDist x x' ≤ 1) → f x = 0)
    (q : Config (Site t w) n) :
    screenBoxScore β X A f q =
      -(β * ((∑ x : X, ∑ y : X, bondCount Subtype.val x y * (f x - f y) *
          inner ℝ (Matrix.toEuclideanLin A (q x : Amb n)) (q y : Amb n)) / 2)) := by
  unfold screenBoxScore rotScore
  simp only [RCLike.ofReal_real_eq_id, id_eq, ambient, Finset.restrict]
  have he (x : X) : f x * inner ℝ (Matrix.toEuclideanLin A (q x : Amb n))
      (exteriorField X q x) = 0 := by
    by_cases h : f x = 0
    · simp [h]
    have hp (i : Fin 2) : x.val + step t w i ∈ X := by
      by_contra hn
      exact h (hf x ⟨_, hn, dist_step_le (x.val, i)⟩)
    have hm (i : Fin 2) : x.val - step t w i ∈ X := by
      by_contra hn
      have ht := dist_step_le (x.val - step t w i, i)
      simp only [sub_add_cancel] at ht
      exact h (hf x ⟨_, hn, (dist_comm _ _).trans_le ht⟩)
    simp [exteriorField, hp, hm]
  simp [he]

/-- The score is determined by the spins of the complement of its constant-profile hole. -/
theorem score_only_region (β : ℝ) (X E : Finset (Site t w))
    (A : Matrix (Fin n) (Fin n) ℝ) (f : Site t w → ℝ)
    (hf : ∀ x, (∃ x' ∉ X, siteDist x x' ≤ 1) → f x = 0)
    (hc : ∀ x ∈ E, ∀ y, siteDist x y ≤ 1 → f x = f y)
    (q q' : Config (Site t w) n) (hqq : ∀ x ∈ X \ E, q x = q' x) :
    screenBoxScore β X A f q = screenBoxScore β X A f q' := by
  rw [score_internal β X A f hf, score_internal β X A f hf]
  congr 3
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases hb : bondCount (Subtype.val : X → Site t w) x y = 0
  · simp [hb]
  have hd := bond_dist hb
  by_cases hx : x.val ∈ E
  · simp [hc _ hx _ hd]
  by_cases hy : y.val ∈ E
  · simp [(hc _ hy _ ((dist_comm _ _).trans_le hd)).symm]
  rw [hqq _ (Finset.mem_sdiff.mpr ⟨x.property, hx⟩),
    hqq _ (Finset.mem_sdiff.mpr ⟨y.property, hy⟩)]

end SigmaModel.ScreenPairScore

