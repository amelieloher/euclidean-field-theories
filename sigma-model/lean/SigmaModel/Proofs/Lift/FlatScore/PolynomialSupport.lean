module

public import SigmaModel.Statements.Lift.Chart
import SigmaModel.Proofs.Obs.TorusStep.Distance

/-!
# Finite polynomial sums for the flat score

The displacement restriction of L3869–L3870 makes the local polynomials in
L3892–L3896 finite, and L1065 and L1072 bound their absolute coefficient sums.
-/

@[expose] public section

namespace SigmaModel.LiftFlatScore

noncomputable section

/-- The displacements retained by the action in L3870. -/
def retained (h : ℕ) (R : ℝ) : Finset (Fin h → Site 0 0 × Site 0 0) := by
  classical
  let B := (Finset.Icc (-⌈|R|⌉) ⌈|R|⌉ ×ˢ Finset.Icc (-⌈|R|⌉) ⌈|R|⌉).image
    (fun z : ℤ × ℤ => ((z.1 : ZMod 0), (z.2 : ZMod 0)))
  exact ((Finset.univ : Finset (Fin h)).pi (fun _ => B ×ˢ B)).image
    (fun f i => f i (Finset.mem_univ i)) |>.filter
      (fun v => (∑ i, (euclNorm (toLattice (v i).1) + euclNorm (toLattice (v i).2))) ≤ R)

theorem mem_retained {h : ℕ} {R : ℝ} {v : Fin h → Site 0 0 × Site 0 0} :
    v ∈ retained h R ↔
      (∑ i, (euclNorm (toLattice (v i).1) + euclNorm (toLattice (v i).2))) ≤ R := by
  classical
  unfold retained
  simp only [Finset.mem_filter]
  refine ⟨And.right, fun hv => ⟨?_, hv⟩⟩
  refine Finset.mem_image.mpr ⟨fun i _ => v i, Finset.mem_pi.mpr fun i _ => ?_, rfl⟩
  have hterm := (Finset.single_le_sum (f := fun i =>
    euclNorm (toLattice (v i).1) + euclNorm (toLattice (v i).2))
    (fun j _ => add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Finset.mem_univ i)).trans hv
  have hB (z : Site 0 0) (hz : euclNorm (toLattice z) ≤ R) :
      z ∈ (Finset.Icc (-⌈|R|⌉) ⌈|R|⌉ ×ˢ Finset.Icc (-⌈|R|⌉) ⌈|R|⌉).image
        (fun x : ℤ × ℤ => ((x.1 : ZMod 0), (x.2 : ZMod 0))) := by
    have hcoord (j : Fin 2) : -⌈|R|⌉ ≤ toLattice z j ∧ toLattice z j ≤ ⌈|R|⌉ := by
      have hab := abs_le.mp ((ObsTorus.coord_abs_le (toLattice z) j).trans
        (hz.trans ((le_abs_self R).trans (Int.le_ceil _))))
      exact_mod_cast hab
    refine Finset.mem_image.mpr ⟨(toLattice z 0, toLattice z 1),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (hcoord 0),
        Finset.mem_Icc.mpr (hcoord 1)⟩, ?_⟩
    change toPlane (toLattice z) = z
    rfl
  exact Finset.mem_product.mpr ⟨hB _ (by linarith [ObsTorus.euclNorm_nonneg (toLattice (v i).2)]),
    hB _ (by linarith [ObsTorus.euclNorm_nonneg (toLattice (v i).1)])⟩

private theorem polyWeight_one_le {σ : ℝ} (hσ : 0 ≤ σ) (z : Site 0 0) :
    1 ≤ polyWeight σ z := by
  unfold polyWeight
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
    (Real.one_le_exp (by positivity))

theorem poly_coef_sum_le {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {B : ℝ}
    (h : CoefBound a σ B) {p : ℕ × ℕ} (hp : p ∈ polyOrders)
    (S : Finset (Fin p.2 → Site 0 0 × Site 0 0)) :
    ∑ d ∈ S, |a p.1 p.2 d| * (1 + if p.2 = 1 then
      ∑ i, |dispInner (d i).1 (d i).2| else 0) ≤ B := by
  have hs := (h p hp).1.le
  refine (Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (add_le_add ?_ ?_)
    (abs_nonneg (a p.1 p.2 d))).trans ((h p hp).2 S)
  · have H (i : Fin p.2) :
        1 ≤ polyWeight (σ p.1 p.2) (d i).1 * polyWeight (σ p.1 p.2) (d i).2 :=
      one_le_mul_of_one_le_of_one_le (polyWeight_one_le hs _) (polyWeight_one_le hs _)
    have H' (s : Finset (Fin p.2)) :
        1 ≤ ∏ i ∈ s, polyWeight (σ p.1 p.2) (d i).1 * polyWeight (σ p.1 p.2) (d i).2 := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.prod_insert hi]
        exact one_le_mul_of_one_le_of_one_le (H i) ih
    exact H' Finset.univ
  · split_ifs
    · exact le_mul_of_one_le_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (one_le_pow₀ (polyWeight_one_le hs _))
    · rfl

end

end SigmaModel.LiftFlatScore
