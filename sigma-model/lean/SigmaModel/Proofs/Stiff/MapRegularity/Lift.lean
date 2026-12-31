module

public import SigmaModel.Statements.Stiff.Reference
public import SigmaModel.Proofs.Pred.ShortestLift.Geometry
public import SigmaModel.Proofs.Obs.TorusStep.Distance
public import SigmaModel.Proofs.Obs.Loads.Distance

/-!
# The shortest lift of a finite tensor

For CompactFiniteMapRegularity (Paper 1 L2341–2348, Paper 2 P2:L2985–2991): the plane lift
`shortestTensorLift` of a tensor on a square torus folds back to the tensor, keeps multilinearity
and translation invariance, and is bounded in the Euclidean plane norm at a quarter of the rate
by the quotient norm of the tensor.
-/

public section

open scoped ENNReal

namespace SigmaModel.CompactFiniteMapRegularity

open SigmaModel.Pred

/-- The graph length of a projected displacement is at most twice the Euclidean distance of the
quotient. -/
theorem siteDist_proj_le_two_dist (R : ℕ) (x y : Lattice) :
    (siteDist 0 ((Periods.square R R).proj (y - x)) : ℝ) ≤
      2 * (Periods.square R R).dist ((Periods.square R R).proj x)
        ((Periods.square R R).proj y) := by
  obtain ⟨z, hz, he⟩ := ObsTorus.exists_shortest (Periods.square R R)
    ((Periods.square R R).proj x) ((Periods.square R R).proj y)
  have hxy : (Periods.square R R).proj (y - x) = (Periods.square R R).proj z := by
    rw [hz, map_sub]
  have hle : siteDist 0 ((Periods.square R R).proj z) ≤ (z 0).natAbs + (z 1).natAbs :=
    Bg.PathGeometry.dist_le_of_reduce (t := R) (w := R) 0 _ z (sub_zero _).symm
  have hcoord (i : Fin 2) : ((z i).natAbs : ℝ) ≤ euclNorm z := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    refine Real.abs_le_sqrt ?_
    fin_cases i
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  rw [hxy, ← he, two_mul]
  exact (Nat.cast_le.mpr hle).trans
    (by rw [Nat.cast_add]; exact add_le_add (hcoord 0) (hcoord 1))

/-- The lift weights of one displacement sum to one over every fibre. -/
theorem tsum_fibre_shortestLift_one {R : ℕ} [NeZero R] (hR : 3 ≤ R) (x y : Site R R) :
    (∑' z : {z : Lattice // (Periods.square R R).proj z = y},
      shortestLift R (Matrix.of fun _ _ => 1) ((Periods.square R R).lift x) z) = 1 :=
  congrFun (congrFun (CutShortestLift.proof R hR (Matrix.of fun _ _ => 1)).2.2.1 x) y

/-- Folding the shortest lift returns the finite tensor. -/
theorem fold_shortestTensorLift {d m R : ℕ} [NeZero R] (hR : 3 ≤ R)
    (T : DriftTensor d (Site R R) (m+1)) :
    driftFoldTensor (Periods.square R R) (shortestTensorLift T) = T := by
  classical
  funext I w
  let P := Periods.square R R
  let x₀ := P.lift (I 0)
  let D : Matrix (Site R R) (Site R R) ℝ := Matrix.of fun _ _ => 1
  let f (j : Fin m) (z : {z : Lattice // P.proj z = I j.succ}) : ℝ := shortestLift R D x₀ z
  have hterm (z : ∀ j : Fin m, {z : Lattice // P.proj z = I j.succ}) :
      shortestTensorLift T (Fin.cons x₀ fun j => (z j : Lattice)) w =
        T I w * ∏ j, f j (z j) := by
    have hI : (fun j => P.proj ((Fin.cons x₀ fun k => (z k : Lattice) :
        Fin (m+1) → Lattice) j)) = I := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j
      · exact P.proj_lift _
      · exact (z k).property
    unfold shortestTensorLift
    dsimp only [f, shortestLift, D]
    simp only [Fin.cons_succ, Fin.cons_zero, Matrix.of_apply]
    split_ifs with h
    · have hc : (∏ j : Fin m, if stepNorm ((z j : Lattice) - x₀) =
            siteDist 0 (P.proj ((z j : Lattice) - x₀)) then
            1 / (shortestCount R (P.proj ((z j : Lattice) - x₀)) : ℝ) else 0) =
          (∏ j : Fin m, (shortestCount R (P.proj ((z j : Lattice) - x₀)) : ℝ))⁻¹ := by
        rw [← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl fun j _ => by rw [ite_eq_left (h j), one_div]
      rw [hc, ← div_eq_mul_inv]
      exact congrArg (fun J => T J w / _) hI
    · obtain ⟨j, hj⟩ := not_forall.mp h
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj), mul_zero]
  have hfin (j : Fin m) : (Function.support (f j)).Finite :=
    ((CutShortestLift.proof R hR D).2.1 x₀).preimage Subtype.val_injective.injOn
  let S (j : Fin m) := (hfin j).toFinset
  have hS (j : Fin m) (z) (hz : z ∉ S j) : f j z = 0 := by
    simpa [S] using hz
  have hsum (j : Fin m) : ∑ z ∈ S j, f j z = 1 :=
    (tsum_eq_sum (L := SummationFilter.unconditional _) (hS j)).symm.trans
      (tsum_fibre_shortestLift_one hR (I 0) (I j.succ))
  change (∑' z : ∀ j : Fin m, {z : Lattice // P.proj z = I j.succ},
    shortestTensorLift T (Fin.cons x₀ fun j => (z j : Lattice)) w) = T I w
  rw [tsum_congr hterm, tsum_mul_left, tsum_eq_sum (s := Fintype.piFinset S),
    ← Finset.prod_univ_sum]
  · simp only [hsum, Finset.prod_const_one, mul_one]
  · intro z hz
    rw [Fintype.mem_piFinset] at hz
    obtain ⟨j, hj⟩ := not_forall.mp hz
    exact Finset.prod_eq_zero (Finset.mem_univ j) (hS j _ hj)

/-- The lift of a multilinear entry family is multilinear. -/
theorem shortestTensorLift_multilinear {d m R : ℕ} (T : DriftTensor d (Site R R) (m+1))
    (hT : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin (m+1) => Amb d) ℝ,
      ∀ w, T I w = A w)
    (I : Fin (m+1) → Lattice) :
    ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin (m+1) => Amb d) ℝ,
      ∀ w, shortestTensorLift T I w = A w := by
  classical
  obtain ⟨A, hA⟩ := hT fun j => (Periods.square R R).proj (I j)
  unfold shortestTensorLift
  dsimp only
  split_ifs
  · refine ⟨(∏ j : Fin m, (shortestCount R
      ((Periods.square R R).proj (I j.succ - I 0)) : ℝ))⁻¹ • A, fun w => ?_⟩
    rw [hA, div_eq_inv_mul]
    rfl
  · exact ⟨0, fun _ => rfl⟩

/-- The lift of a translation invariant tensor is translation invariant. -/
theorem shortestTensorLift_translate {d m R : ℕ} (T : DriftTensor d (Site R R) (m+1))
    (hT : ∀ x I w, T (fun j => x + I j) w = T I w)
    (x : Lattice) (I : Fin (m+1) → Lattice) (w : Fin (m+1) → Amb d) :
    shortestTensorLift T (fun k => x + I k) w = shortestTensorLift T I w := by
  have h : T (fun j => (Periods.square R R).proj (x + I j)) w =
      T (fun j => (Periods.square R R).proj (I j)) w := by
    simp only [map_add]
    exact hT ((Periods.square R R).proj x) _ w
  unfold shortestTensorLift
  simp only [add_sub_add_left_eq_sub, h]

/-- The Euclidean plane norm of the lift at a quarter of the rate is at most the quotient norm. -/
theorem shortestTensorLift_norm_le {d m R : ℕ} (T : DriftTensor d (Site R R) (m+1))
    {h : ℝ} (hh : 0 ≤ h) :
    driftTensorNorm (fun x y => euclNorm (y - x)) (h/4) (shortestTensorLift T) ≤
      driftTensorNorm (Periods.square R R).dist h T := by
  classical
  let P := Periods.square R R
  refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ?_
  by_cases hs : ∀ j : Fin m, stepNorm (I j.succ - I 0) =
      siteDist 0 (P.proj (I j.succ - I 0))
  swap
  · have h0 : shortestTensorLift T I w = 0 := by
      unfold shortestTensorLift
      exact ite_eq_right hs
    simp [h0]
  let J : Fin (m+1) → Site R R := fun j => P.proj (I j)
  let D := ⨆ (a : Fin (m+1)) (b : Fin (m+1)), P.dist (J a) (J b)
  have hD (a b : Fin (m+1)) : P.dist (J a) (J b) ≤ D :=
    (le_ciSup (Finite.bddAbove_range fun b => P.dist (J a) (J b)) b).trans
      (le_ciSup (Finite.bddAbove_range fun a => ⨆ b, P.dist (J a) (J b)) a)
  have hD₀ : 0 ≤ D := by
    obtain ⟨z, _, hz⟩ := ObsTorus.exists_shortest P (J 0) (J 0)
    exact (hz ▸ ObsTorus.euclNorm_nonneg z).trans (hD 0 0)
  have hanchor (a : Fin (m+1)) : euclNorm (I a - I 0) ≤ 2 * D := by
    refine Fin.cases ?_ (fun j => ?_) a
    · simpa [euclNorm] using hD₀
    · refine (ObsLoads.euclNorm_le_stepNorm _).trans ?_
      rw [hs j]
      exact (siteDist_proj_le_two_dist R _ _).trans
        (mul_le_mul_of_nonneg_left (hD 0 j.succ) zero_le_two)
  have hdiam : (⨆ (a : Fin (m+1)) (b : Fin (m+1)), euclNorm (I b - I a)) ≤ 4 * D := by
    refine ciSup_le fun a => ciSup_le fun b => ?_
    have htri := ObsTorus.euclNorm_add_le (I b - I 0) (-(I a - I 0))
    rw [ObsTorus.euclNorm_neg, ← sub_eq_add_neg, sub_sub_sub_cancel_right] at htri
    linarith [hanchor a, hanchor b]
  have hval : |shortestTensorLift T I w| ≤ |T J w| := by
    let c : ℕ := ∏ j : Fin m, shortestCount R (P.proj (I j.succ - I 0))
    have h2 : shortestTensorLift T I w = T J w / (c : ℝ) := by
      unfold shortestTensorLift
      rw [Nat.cast_prod]
      exact ite_eq_left hs
    rw [h2, abs_div, Nat.abs_cast]
    rcases Nat.eq_zero_or_pos c with hc | hc
    · simp [hc]
    · exact div_le_self (abs_nonneg _) (Nat.one_le_cast.mpr hc)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_iSup_of_le J (le_iSup_of_le w
    (le_iSup_of_le hw le_rfl)))
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) hval (abs_nonneg _) (Real.exp_nonneg _)
  calc _ ≤ h/4 * (4 * D) := mul_le_mul_of_nonneg_left hdiam (by positivity)
    _ = h * D := by ring

end SigmaModel.CompactFiniteMapRegularity
