module

public import SigmaModel.Statements.Stiff.Reference
public import SigmaModel.Proofs.Obs.Loads.Distance
public import SigmaModel.Proofs.Pred.ShortestLift.Geometry

/-!
# `FiniteTensorLift`: the shortest lift of the finite higher differences

Target `FiniteTensorLift.Stmt`, P2:L2993–3014. The first slot is the anchor, and each other slot
takes all its shortest representatives relative to it, independently. Folding over the lifts then
counts exactly the product of the numbers of representatives, which recovers the finite tensor.
On the support of the lift the Euclidean diameter is at most twice the diameter on the torus, so
the rate `h/4` costs nothing in the entry norm.
-/

public section

open SigmaModel.Pred SigmaModel.Pred.ShortestLift
open scoped ENNReal

namespace SigmaModel.FiniteTensorLift

variable {d m R : ℕ}

/-- The lattice points at shortest position from `x` with projected displacement `z`. -/
private noncomputable def near (R : ℕ) (x : Lattice) (z : Site R R) : Finset Lattice :=
  (reps R z).image fun c => x + ![c.1, c.2]

private theorem mem_near [NeZero R] {x v : Lattice} {z : Site R R} :
    v ∈ near R x z ↔
      (Periods.square R R).proj (v - x) = z ∧ stepNorm (v - x) = siteDist 0 z := by
  have hc (u : Lattice) : ![u 0, u 1] = u := by
    funext j
    fin_cases j <;> rfl
  unfold near
  rw [Finset.mem_image]
  constructor
  · rintro ⟨c, hc', rfl⟩
    rw [add_sub_cancel_left]
    exact mem_reps.mp hc'
  · intro h
    refine ⟨((v - x) 0, (v - x) 1), mem_reps.mpr ?_, ?_⟩
    · rw [hc]
      exact h
    · rw [hc]
      abel

private theorem card_near [NeZero R] (x : Lattice) (z : Site R R) :
    (near R x z).card = shortestCount R z := by
  classical
  unfold near
  rw [Finset.card_image_of_injective]
  · unfold shortestCount
    congr 1
    ext a
    rw [mem_reps, Finset.mem_filter]
    refine ⟨fun h => ⟨?_, h⟩, And.right⟩
    have hb := norm_le_side z
    have hl := h.2
    simp only [stepNorm, Matrix.cons_val_zero, Matrix.cons_val_one] at hl
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
      Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩ <;> omega
  · intro a b h
    have h' : ![a.1, a.2] = ![b.1, b.2] := add_left_cancel h
    exact Prod.ext (congrFun h' 0) (congrFun h' 1)

private theorem lift_apply (T : DriftTensor d (Site R R) (m+1)) (I : Fin (m+1) → Lattice)
    (w : Fin (m+1) → Amb d) :
    shortestTensorLift T I w =
      if ∀ j : Fin m, stepNorm (I j.succ - I 0) =
          siteDist 0 ((Periods.square R R).proj (I j.succ - I 0)) then
        T (fun j => (Periods.square R R).proj (I j)) w /
          ∏ j : Fin m, (shortestCount R ((Periods.square R R).proj (I j.succ - I 0)) : ℝ)
      else 0 := rfl

/-- Folding the lift over the periods gives back the finite tensor. -/
private theorem fold_lift [NeZero R] (T : DriftTensor d (Site R R) (m+1)) :
    driftFoldTensor (Periods.square R R) (shortestTensorLift T) = T := by
  classical
  funext I w
  let P := Periods.square R R
  let x : Lattice := P.lift (I 0)
  have hx : P.proj x = I 0 := P.proj_lift _
  let F (j : Fin m) : Finset {v : Lattice // P.proj v = I j.succ} :=
    (near R x (I j.succ - I 0)).subtype _
  have hF (j : Fin m) : (F j).card = shortestCount R (I j.succ - I 0) := by
    rw [← card_near x (I j.succ - I 0), Finset.card_subtype, Finset.filter_true_of_mem]
    intro v hv
    have h := (mem_near.mp hv).1
    change P.proj (v - x) = _ at h
    rwa [map_sub, hx, sub_left_inj] at h
  -- the value of one term
  have hterm (z : (j : Fin m) → {v : Lattice // P.proj v = I j.succ}) :
      shortestTensorLift T (Fin.cons x fun j => (z j : Lattice)) w =
        if z ∈ Fintype.piFinset F then
          T I w / ∏ j : Fin m, (shortestCount R (I j.succ - I 0) : ℝ)
        else 0 := by
    have hd (j : Fin m) : P.proj ((z j : Lattice) - x) = I j.succ - I 0 := by
      rw [map_sub, (z j).property, hx]
    have hI : (fun a => P.proj ((Fin.cons x fun j => (z j : Lattice) :
        Fin (m+1) → Lattice) a)) = I := by
      funext a
      refine Fin.cases ?_ (fun j => ?_) a
      · exact hx
      · exact (z j).property
    have hiff : (∀ j : Fin m, stepNorm ((z j : Lattice) - x) =
        siteDist 0 (I j.succ - I 0)) ↔ z ∈ Fintype.piFinset F := by
      rw [Fintype.mem_piFinset]
      refine forall_congr' fun j => ?_
      rw [Finset.mem_subtype, mem_near]
      exact (and_iff_right (hd j)).symm
    rw [lift_apply]
    simp only [Fin.cons_zero, Fin.cons_succ]
    change (if ∀ j : Fin m, stepNorm ((z j : Lattice) - x) =
        siteDist 0 (P.proj ((z j : Lattice) - x)) then
      T (fun a => P.proj ((Fin.cons x fun j => (z j : Lattice) : Fin (m+1) → Lattice) a)) w /
        ∏ j : Fin m, (shortestCount R (P.proj ((z j : Lattice) - x)) : ℝ) else 0) = _
    simp only [hI, hd, hiff]
  unfold driftFoldTensor
  change (∑' z : (j : Fin m) → {v : Lattice // P.proj v = I j.succ},
    shortestTensorLift T (Fin.cons x fun j => (z j : Lattice)) w) = _
  simp only [hterm]
  rw [tsum_eq_sum (s := Fintype.piFinset F) (fun z hz => ite_eq_right hz),
    Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, Fintype.card_piFinset, nsmul_eq_mul]
  simp only [hF, Nat.cast_prod]
  refine mul_div_cancel₀ _ (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
  exact_mod_cast (count_pos (I j.succ - I 0)).ne'

/-- On the support of the lift the Euclidean diameter is at most twice the torus diameter. -/
private theorem diam_le (I : Fin (m+1) → Lattice)
    (hI : ∀ j : Fin m, stepNorm (I j.succ - I 0) =
      siteDist 0 ((Periods.square R R).proj (I j.succ - I 0))) :
    (⨆ (a : Fin (m+1)) (b : Fin (m+1)), euclNorm (I a - I b)) ≤
      2 * ⨆ (a : Fin (m+1)) (b : Fin (m+1)),
        (siteDist ((Periods.square R R).proj (I a)) ((Periods.square R R).proj (I b)) : ℝ) := by
  let P := Periods.square R R
  let f (a b : Fin (m+1)) : ℝ := siteDist (P.proj (I a)) (P.proj (I b))
  change _ ≤ 2 * ⨆ (a : Fin (m+1)) (b : Fin (m+1)), f a b
  let D := ⨆ (a : Fin (m+1)) (b : Fin (m+1)), f a b
  have hle (a b : Fin (m+1)) : f a b ≤ D :=
    (le_ciSup (Finite.bddAbove_range (f a)) b).trans
      (le_ciSup (Finite.bddAbove_range fun a => ⨆ b, f a b) a)
  have h₀ (a : Fin (m+1)) : (stepNorm (I a - I 0) : ℝ) ≤ D := by
    refine Fin.cases ?_ (fun j => ?_) a
    · rw [sub_self, ObsLoads.stepNorm_zero, Nat.cast_zero]
      exact le_trans (Nat.cast_nonneg _) (hle 0 0)
    · have h : siteDist 0 (P.proj (I j.succ - I 0)) =
          siteDist (P.proj (I 0)) (P.proj (I j.succ)) := by
        rw [map_sub]
        simp [siteDist]
      rw [hI j, h]
      exact hle 0 j.succ
  refine ciSup_le fun a => ciSup_le fun b => ?_
  have h : stepNorm (I a - I b) ≤ stepNorm (I a - I 0) + stepNorm (I b - I 0) := by
    have := ObsLoads.stepNorm_add_le (I a - I 0) (-(I b - I 0))
    rwa [ObsLoads.stepNorm_neg, ← sub_eq_add_neg, sub_sub_sub_cancel_right] at this
  calc euclNorm (I a - I b) ≤ (stepNorm (I a - I b) : ℝ) := ObsLoads.euclNorm_le_stepNorm _
    _ ≤ (stepNorm (I a - I 0) : ℝ) + stepNorm (I b - I 0) := by exact_mod_cast h
    _ ≤ 2 * D := by linarith [h₀ a, h₀ b]

/-- The entry norm of the lift at rate `h/4` is at most the finite entry norm at rate `h`. -/
private theorem norm_lift_le [NeZero R] {h : ℝ} (hh : 0 < h)
    (T : DriftTensor d (Site R R) (m+1)) :
    driftTensorNorm (fun x y => euclNorm (x - y)) (h/4) (shortestTensorLift T) ≤
      driftTensorNorm (fun x y => siteDist x y) h T := by
  refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ?_
  refine le_iSup_of_le (fun j => (Periods.square R R).proj (I j)) <|
    le_iSup_of_le w <| le_iSup_of_le hw <| ENNReal.ofReal_le_ofReal ?_
  rw [lift_apply]
  split
  next hI =>
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) ?_ (abs_nonneg _) (Real.exp_nonneg _)
    · have hD : 0 ≤ ⨆ (a : Fin (m+1)) (b : Fin (m+1)),
          (siteDist ((Periods.square R R).proj (I a)) ((Periods.square R R).proj (I b)) : ℝ) :=
        Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left (diam_le I hI) (by positivity : (0 : ℝ) ≤ h/4)
      linarith [mul_nonneg hh.le hD]
    · rw [abs_div]
      refine div_le_self (abs_nonneg _) ?_
      rw [← Nat.cast_prod, Nat.abs_cast]
      exact_mod_cast Finset.prod_pos fun (j : Fin m) _ =>
        count_pos ((Periods.square R R).proj (I j.succ - I 0))
  next => simp [mul_nonneg, Real.exp_nonneg]

end SigmaModel.FiniteTensorLift

namespace SigmaModel

open SigmaModel.FiniteTensorLift

theorem FiniteTensorLift.proof : FiniteTensorLift.Stmt := by
  intro d m R hR h hh T hmul htr hfin
  have : NeZero R := ⟨by omega⟩
  intro U
  have hnorm := norm_lift_le hh T
  refine ⟨fold_lift T, ⟨?_, fun I => ?_, fun x I w => ?_⟩, hnorm⟩
  · have he : (fun x y : Lattice => euclNorm (y - x)) = fun x y => euclNorm (x - y) := by
      funext x y
      rw [← ObsLoads.euclNorm_neg, neg_sub]
    rw [he]
    exact hnorm.trans_lt hfin
  · by_cases hI : ∀ j : Fin m, stepNorm (I j.succ - I 0) =
        siteDist 0 ((Periods.square R R).proj (I j.succ - I 0))
    · obtain ⟨A, hA⟩ := hmul fun j => (Periods.square R R).proj (I j)
      refine ⟨(∏ j : Fin m,
        (shortestCount R ((Periods.square R R).proj (I j.succ - I 0)) : ℝ))⁻¹ • A, fun w => ?_⟩
      change shortestTensorLift T I w = _
      rw [lift_apply, ite_eq_left hI, smul_apply, smul_eq_mul, hA, div_eq_inv_mul]
    · refine ⟨0, fun w => ?_⟩
      change shortestTensorLift T I w = _
      rw [lift_apply, ite_eq_right hI]
      rfl
  · change shortestTensorLift T (fun k => x + I k) w = shortestTensorLift T I w
    simp only [lift_apply, add_sub_add_left_eq_sub, map_add]
    rw [htr ((Periods.square R R).proj x) fun j => (Periods.square R R).proj (I j)]

end SigmaModel
