module

public import SigmaModel.Statements.Pred.Lift
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
public import SigmaModel.Proofs.Obs.Loads.Distance

/-! CutShortestLift: shortest representatives on square periods, P2:L2355–2360. -/

public section

namespace SigmaModel.Pred.ShortestLift

open Bg.PathGeometry

theorem norm_centered {R : ℕ} (z : Site R R) :
    stepNorm ((Periods.square R R).lift z) = siteDist 0 z := by
  rw [dist_centered, sub_zero]
  rfl

theorem norm_le_side {R : ℕ} [NeZero R] (z : Site R R) : siteDist 0 z ≤ R := by
  rw [dist_centered, sub_zero]
  change z.1.valMinAbs.natAbs + z.2.valMinAbs.natAbs ≤ R
  have h₁ := ZMod.natAbs_valMinAbs_le z.1
  have h₂ := ZMod.natAbs_valMinAbs_le z.2
  omega

noncomputable def reps (R : ℕ) (z : Site R R) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(R : ℤ)) R).product (Finset.Icc (-(R : ℤ)) R)).filter
    (fun a => (Periods.square R R).proj ![a.1, a.2] = z ∧
      stepNorm ![a.1, a.2] = siteDist 0 z)

theorem mem_reps {R : ℕ} [NeZero R] {z : Site R R} {a : ℤ × ℤ} :
    a ∈ reps R z ↔
      (Periods.square R R).proj ![a.1, a.2] = z ∧
      stepNorm ![a.1, a.2] = siteDist 0 z := by
  classical
  unfold reps
  rw [Finset.mem_filter]
  constructor
  · exact And.right
  · intro h
    have hb := norm_le_side z
    have hl := h.2
    simp only [stepNorm, Matrix.cons_val_zero, Matrix.cons_val_one] at hl
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
      Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩, h⟩ <;> omega

theorem count_pos {R : ℕ} [NeZero R] (z : Site R R) : 0 < shortestCount R z := by
  classical
  change 0 < (reps R z).card
  apply Finset.card_pos.mpr
  refine ⟨(z.1.valMinAbs, z.2.valMinAbs), mem_reps.mpr ⟨?_, ?_⟩⟩
  · exact (Periods.square R R).proj_lift z
  · exact norm_centered z

private theorem vector_coords (v : Lattice) : ![v 0, v 1] = v := by
  funext j
  fin_cases j <;> rfl

private theorem dist_neg {R : ℕ} (z : Site R R) :
    siteDist 0 (-z) = siteDist 0 z := by
  simp [siteDist, ZMod.natAbs_valMinAbs_neg]

private theorem dist_reflect {R : ℕ} (z : Site R R) :
    siteDist 0 (-z.1, z.2) = siteDist 0 z := by
  simp [siteDist, ZMod.natAbs_valMinAbs_neg]

private theorem dist_swap {R : ℕ} (z : Site R R) :
    siteDist 0 (z.2, z.1) = siteDist 0 z := by
  simp [siteDist, Nat.add_comm]

private theorem count_invariant {R : ℕ} [NeZero R] (z z' : Site R R)
    (e : ℤ × ℤ ≃ ℤ × ℤ)
    (he : ∀ a, a ∈ reps R z ↔ e a ∈ reps R z') :
    shortestCount R z = shortestCount R z' := by
  classical
  change (reps R z).card = (reps R z').card
  apply Finset.card_bij (fun a _ => e a)
  · exact fun a ha => (he a).mp ha
  · exact fun a _ b _ hab => e.injective hab
  · intro b hb
    exact ⟨e.symm b, (he _).mpr (by simpa using hb), e.apply_symm_apply b⟩

private theorem count_neg {R : ℕ} [NeZero R] (z : Site R R) :
    shortestCount R (-z) = shortestCount R z := by
  symm
  apply count_invariant z (-z) (Equiv.neg (ℤ × ℤ))
  intro a
  rw [mem_reps, mem_reps, dist_neg]
  rcases a with ⟨a, b⟩
  rcases z with ⟨z₁, z₂⟩
  simp [Periods.square, stepNorm, Prod.ext_iff]

private theorem count_reflect {R : ℕ} [NeZero R] (z : Site R R) :
    shortestCount R (-z.1, z.2) = shortestCount R z := by
  symm
  apply count_invariant z (-z.1, z.2) (Equiv.prodCongr (Equiv.neg ℤ) (Equiv.refl ℤ))
  intro a
  rw [mem_reps, mem_reps, dist_reflect]
  rcases a with ⟨a, b⟩
  simp [Periods.square, stepNorm, Prod.ext_iff]

private theorem count_swap {R : ℕ} [NeZero R] (z : Site R R) :
    shortestCount R (z.2, z.1) = shortestCount R z := by
  symm
  apply count_invariant z (z.2, z.1) (Equiv.prodComm ℤ ℤ)
  intro a
  rw [mem_reps, mem_reps, dist_swap]
  rcases a with ⟨a,b⟩
  simp [Periods.square, stepNorm, Nat.add_comm, Prod.ext_iff, and_comm]

private theorem support_finite {R : ℕ} [NeZero R] (D : Matrix (Site R R) (Site R R) ℝ)
    (x : Lattice) : (Function.support (shortestLift R D x)).Finite := by
  classical
  let box := (Finset.Icc (-(R : ℤ)) R).product (Finset.Icc (-(R : ℤ)) R)
  apply (box.finite_toSet.image (fun a => x + ![a.1, a.2])).subset
  intro y hy
  have hn : stepNorm (y - x) = siteDist 0 ((Periods.square R R).proj (y - x)) := by
    by_contra h
    exact hy (by rw [shortestLift]; simp only [h, ↓reduceIte])
  have hm := (mem_reps (z := (Periods.square R R).proj (y - x))
    (a := ((y - x) 0, (y - x) 1))).mpr (by rw [vector_coords]; exact ⟨rfl, hn⟩)
  refine ⟨((y - x) 0, (y - x) 1), ?_, ?_⟩
  · exact (Finset.mem_filter.mp hm).1
  · change x + ![(y - x) 0, (y - x) 1] = y
    rw [vector_coords]
    abel

private theorem fold_at {R : ℕ} [NeZero R] (D : Matrix (Site R R) (Site R R) ℝ)
    (x : Lattice) (y : Site R R) :
    (∑' w : {w : Lattice // (Periods.square R R).proj w = y},
      shortestLift R D x w) = D ((Periods.square R R).proj x) y := by
  classical
  let T := Periods.square R R
  let z := y - T.proj x
  let S := {w : {w : Lattice // T.proj w = y} |
    stepNorm (w.val - x) = siteDist 0 z}
  have hproj (w : {w : Lattice // T.proj w = y}) : T.proj (w.val - x) = z := by
    rw [map_sub, w.property]
  let e : ↥(reps R z) ≃ S :=
    { toFun := fun a => ⟨⟨x + ![a.val.1,a.val.2], by
          rw [map_add, (mem_reps.mp a.property).1]
          dsimp [z]
          abel⟩, by
          change stepNorm (x + ![a.val.1,a.val.2] - x) = _
          rw [add_sub_cancel_left]
          exact (mem_reps.mp a.property).2⟩
      invFun := fun w => ⟨((w.val.val - x) 0, (w.val.val - x) 1),
        mem_reps.mpr (by rw [vector_coords]; exact ⟨hproj w.val, w.property⟩)⟩
      left_inv := by
        intro a
        apply Subtype.ext
        apply Prod.ext
        · change (x + ![a.val.1, a.val.2] - x) 0 = a.val.1
          rw [add_sub_cancel_left]
          rfl
        · change (x + ![a.val.1, a.val.2] - x) 1 = a.val.2
          rw [add_sub_cancel_left]
          rfl
      right_inv := by
        intro w
        apply Subtype.ext
        apply Subtype.ext
        change x + ![(w.val.val - x) 0, (w.val.val - x) 1] = _
        rw [vector_coords]
        abel }
  have hs : Function.support (fun w : {w : Lattice // T.proj w = y} =>
      shortestLift R D x w) ⊆ S := by
    intro w hw
    by_contra h
    apply hw
    have hn : stepNorm (w.val - x) ≠ siteDist 0 z := h
    unfold shortestLift
    dsimp only
    change (if stepNorm (w.val - x) = siteDist 0 (T.proj (w.val - x)) then _ else 0) = 0
    rw [hproj w]
    simp only [hn, ↓reduceIte]
  rw [← tsum_subtype_eq_of_support_subset hs, ← e.tsum_eq]
  have he (a : ↥(reps R z)) :
      shortestLift R D x ((e a).val.val) = D (T.proj x) y / shortestCount R z := by
    have hn := (e a).property
    change stepNorm ((e a).val.val - x) = siteDist 0 z at hn
    unfold shortestLift
    dsimp only
    change (if stepNorm ((e a).val.val - x) = siteDist 0 (T.proj ((e a).val.val - x))
      then D (T.proj x) (T.proj (e a).val.val) / shortestCount R
        (T.proj ((e a).val.val - x)) else 0) = _
    rw [hproj (e a).val, (e a).val.property]
    simp only [hn, ↓reduceIte]
  simp only [he, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  change (shortestCount R z : ℝ) * (D (T.proj x) y / shortestCount R z) = _
  have hc : (shortestCount R z : ℝ) ≠ 0 := by exact_mod_cast (count_pos z).ne'
  field_simp
  rfl

private theorem lift_periodic {R : ℕ} [NeZero R] (D : Matrix (Site R R) (Site R R) ℝ)
    (x y z : Lattice) :
    shortestLift R D (x + R • z) (y + R • z) = shortestLift R D x y := by
  have hz : (Periods.square R R).proj (R • z) = 0 := by
    rw [map_nsmul]
    apply Prod.ext
    · change R • ((Periods.square R R).proj z).1 = 0
      simp [nsmul_eq_mul]
    · change R • ((Periods.square R R).proj z).2 = 0
      simp [nsmul_eq_mul]
  simp only [shortestLift, add_sub_add_right_eq_sub, map_add, hz, add_zero]

private theorem lift_symm {R : ℕ} [NeZero R] (D : Matrix (Site R R) (Site R R) ℝ)
    (hD : D.transpose = D) (x y : Lattice) : shortestLift R D x y = shortestLift R D y x := by
  have he : x - y = -(y - x) := by abel
  rw [shortestLift, shortestLift, he, ObsLoads.stepNorm_neg, map_neg, dist_neg, count_neg]
  have h := congrFun (congrFun hD ((Periods.square R R).proj x))
    ((Periods.square R R).proj y)
  simp only [Matrix.transpose_apply] at h
  rw [h]

private theorem lift_zero_sum {R : ℕ} [NeZero R] (D : Matrix (Site R R) (Site R R) ℝ)
    (hD : ∀ x, ∑ y, D x y = 0) (x : Lattice) : HasSum (shortestLift R D x) 0 := by
  classical
  have hs : Summable (shortestLift R D x) := summable_of_hasFiniteSupport (support_finite D x)
  have he := hs.hasSum.tsum_fiberwise (Periods.square R R).proj
  have h := he.tsum_eq
  change (∑' y : Site R R, ∑' w : {w : Lattice // (Periods.square R R).proj w = y},
    shortestLift R D x w) = _ at h
  simp only [fold_at, tsum_fintype, hD] at h
  rw [h]
  exact hs.hasSum

private theorem lift_translate {R : ℕ} (D : Matrix (Site R R) (Site R R) ℝ)
    (hD : ∀ x y z, D (x + z) (y + z) = D x y) (x y : Lattice) :
    shortestLift R D x y = shortestLift R D 0 (y - x) := by
  have he := hD 0 ((Periods.square R R).proj (y - x)) ((Periods.square R R).proj x)
  rw [zero_add, map_sub, sub_add_cancel] at he
  simp only [shortestLift, map_zero, sub_zero, he, map_sub]

private theorem lift_reflect {R : ℕ} [NeZero R] (D : Matrix (Site R R) (Site R R) ℝ)
    (hD : ∀ x y, D (-x.1, x.2) (-y.1, y.2) = D x y) (x y : Lattice) :
    shortestLift R D (fun j => if j = 0 then -x j else x j)
      (fun j => if j = 0 then -y j else y j) = shortestLift R D x y := by
  let f : Lattice → Lattice := fun v j => if j = 0 then -v j else v j
  have hf (v : Lattice) : (Periods.square R R).proj (f v) =
      (-((Periods.square R R).proj v).1, ((Periods.square R R).proj v).2) := by
    simp [f, Periods.square]
  have hn (v : Lattice) : stepNorm (f v) = stepNorm v := by simp [stepNorm, f]
  have hd : f y - f x = f (y - x) := by
    funext j
    fin_cases j <;> simp [f, sub_eq_add_neg, add_comm]
  change shortestLift R D (f x) (f y) = _
  simp only [shortestLift, hd, hn, hf, dist_reflect, count_reflect, hD]

private theorem lift_swap {R : ℕ} [NeZero R] (D : Matrix (Site R R) (Site R R) ℝ)
    (hD : ∀ x y, D (x.2, x.1) (y.2, y.1) = D x y) (x y : Lattice) :
    shortestLift R D (swapAxes x) (swapAxes y) = shortestLift R D x y := by
  have hf (v : Lattice) : (Periods.square R R).proj (swapAxes v) =
      (((Periods.square R R).proj v).2, ((Periods.square R R).proj v).1) := by
    simp [swapAxes, Periods.square]
  have hn (v : Lattice) : stepNorm (swapAxes v) = stepNorm v := by
    simp [stepNorm, swapAxes, Nat.add_comm]
  have hd : swapAxes y - swapAxes x = swapAxes (y - x) := by
    funext j
    fin_cases j <;> rfl
  simp only [shortestLift, hd, hn, hf, dist_swap, count_swap, hD]

end SigmaModel.Pred.ShortestLift

namespace SigmaModel

open SigmaModel.Pred SigmaModel.Pred.ShortestLift

theorem CutShortestLift.proof : CutShortestLift.Stmt := by
  intro R _ _ D
  refine ⟨count_pos, support_finite D, ?_, lift_periodic D, lift_symm D,
    lift_zero_sum D, lift_translate D, lift_reflect D, lift_swap D⟩
  ext x y
  unfold planeFold foldKernel
  rw [fold_at, (Periods.square R R).proj_lift]

end SigmaModel

