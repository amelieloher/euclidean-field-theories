module

public import SigmaModel.Proofs.Compact.Minimum.Array
public import SigmaModel.Proofs.Compact.Minimum.Composition
public import SigmaModel.Defs.Geom.Implicit
public import SigmaModel.Proofs.Compact.Minimum.Geometry

/-!
# Linear array changes for implicit derivatives and the final spin jets,
P2:L1053.
-/

public section

open scoped ENat Topology
namespace SigmaModel.CompactMinimumTools

open Compact

noncomputable section

theorem iteratedFDeriv_comp_linear_at {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F) (f : F → G) (p : E) (m : ℕ)
    (hf : ContDiffAt ℝ m f (L p)) (d : Fin m → E) :
    iteratedFDeriv ℝ m (f ∘ L) p d = iteratedFDeriv ℝ m f (L p) (L ∘ d) := by
  obtain ⟨s, hs, h⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨t, hts, ht, hp⟩ := mem_nhds_iff.mp hs
  have hf' := h.mono hts
  have hp' : p ∈ L ⁻¹' t := hp
  have hpre := ht.preimage L.continuous
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hpre.uniqueDiffOn
      (hf.comp p L.contDiff.contDiffAt) hp',
    L.iteratedFDerivWithin_comp_right hf' ht.uniqueDiffOn hpre.uniqueDiffOn hp le_rfl,
    iteratedFDerivWithin_eq_iteratedFDeriv ht.uniqueDiffOn hf hp]
  rfl

variable {X Y : Type} [Fintype X] [Fintype Y]

@[expose] def joinArray : ((X → ℝ) × (Y → ℝ)) →L[ℝ] (X ⊕ Y → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => Sum.elim w.1 w.2
      map_add' := by intros; funext z; cases z <;> rfl
      map_smul' := by intros; funext z; cases z <;> rfl }

@[expose] def splitArray : (X ⊕ Y → ℝ) →L[ℝ] ((X → ℝ) × (Y → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (w ∘ Sum.inl, w ∘ Sum.inr)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

@[simp] theorem split_join (w : (X → ℝ) × (Y → ℝ)) : splitArray (joinArray w) = w := by
  rcases w with ⟨u, v⟩
  rfl

theorem split_single [DecidableEq X] [DecidableEq Y] (i : X ⊕ Y) :
    splitArray (Pi.single i (1 : ℝ)) = implicitDirection i := by
  rcases i with x | y
  · ext a <;> simp [splitArray, implicitDirection, Pi.single_apply]
  · ext a <;> simp [splitArray, implicitDirection, Pi.single_apply]

theorem flatten_single_sum {n : ℕ} [DecidableEq X] (x : X) (v : Amb n) :
    flattenArray (Pi.single x v) = ∑ i : Fin n, v i • Pi.single (x, i) (1 : ℝ) := by
  ext ⟨y, j⟩
  by_cases h : y = x
  · subst y
    simp [flattenArray_apply, Pi.single_apply]
  · simp [flattenArray_apply, h]

theorem anchored_diameter_bound {R k : ℕ} {a B t : ℝ} (hk : 0 < k)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (x : Site R R) (I : Fin k → Site R R)
    (h : ∀ j, t ≤ B * Real.exp (-a * siteDist x (I j))) :
    t ≤ B * Real.exp (-(a / 2) * diameter (Fin.cons x I)) := by
  let J : Fin (k + 1) → Site R R := Fin.cons x I
  have hpair (i j : Fin (k + 1)) : t ≤ B * Real.exp (-(a / 2) * siteDist (J i) (J j)) := by
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · have h' := h ⟨0, hk⟩
      apply h'.trans
      simp only [J, Fin.cons_zero, siteDist, sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero,
        add_zero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
      exact mul_le_of_le_one_right hB (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (by positivity)))
    · apply (h j).trans
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hB
      simp only [J, Fin.cons_zero, Fin.cons_succ]
      nlinarith [mul_nonneg ha (Nat.cast_nonneg (α := ℝ) (siteDist x (I j)))]
    · apply (h i).trans
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hB
      simp only [J, Fin.cons_zero, Fin.cons_succ, Bg.PathGeometry.dist_comm (I i)]
      nlinarith [mul_nonneg ha (Nat.cast_nonneg (α := ℝ) (siteDist x (I i)))]
    · have h' := average_exponential_bound (k := 2) (t := t) (by decide) ha hB
        ![(siteDist x (I i) : ℝ), siteDist x (I j)] (fun l => by
          fin_cases l
          · exact h i
          · exact h j)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat] at h'
      apply h'.trans
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hB
      have ht := Bg.PathGeometry.dist_triangle (I i) x (I j)
      rw [Bg.PathGeometry.dist_comm (I i) x] at ht
      have ht' : (siteDist (I i) (I j) : ℝ) ≤ siteDist x (I i) + siteDist x (I j) :=
        by exact_mod_cast ht
      simp only [J, Fin.cons_succ]
      nlinarith [mul_le_mul_of_nonneg_left ht' ha]
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => ⨆ j, siteDist (J i) (J j))
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => siteDist (J i) (J j))
  rw [diameter, ← hi, ← hj]
  exact hpair i j

end

end SigmaModel.CompactMinimumTools

