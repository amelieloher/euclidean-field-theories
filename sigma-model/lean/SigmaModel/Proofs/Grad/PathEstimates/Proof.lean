module

public import SigmaModel.Statements.Grad.Velocity
import SigmaModel.Proofs.Grad.PathEstimates.Sums
import SigmaModel.Proofs.Compact.LocalCentres.Decay

/-!
# GradPathEstimates
The path estimates of P2:L3333–3355, with the distance factor of L3329: the squared difference of
two velocities seen from the block of a site, the sum of the squared convolutions, and the sum of
the velocities weighted by powers of the edge averages.
-/

public section

namespace SigmaModel

open Grad Compact Stiff GradPathEstimates

theorem GradPathEstimates.proof : GradPathEstimates.Stmt := by
  intro α ε m hα hε hm
  obtain ⟨A, hA1, hA⟩ := CompactLocalCentres.exp_siteDist_sum hα
  obtain ⟨B₂, hB₂1, hB₂⟩ :=
    CompactLocalCentres.exp_siteDist_sum (a := α / 2) (by linarith)
  obtain ⟨Bs, hBs1, hBs⟩ :=
    CompactLocalCentres.exp_siteDist_sum (a := α / 8) (by linarith)
  obtain ⟨B₁, hB₁1, hB₁⟩ := CompactLocalCentres.exp_siteDist_sum (a := 1) one_pos
  set κ := Real.sqrt (Real.exp 1 * B₁) with hκdef
  have hκ : 0 ≤ κ := Real.sqrt_nonneg _
  set K := A ^ (m - 1) * (2 * B₂) * (κ ^ (m - 5 / 2) + κ ^ m * Bs ^ 2) with hKdef
  have hA0 : 0 ≤ A := by linarith
  have hB₂0 : 0 ≤ B₂ := by linarith
  have hK : 0 ≤ K := by
    have := Real.rpow_nonneg hA0 (m - 1)
    have := Real.rpow_nonneg hκ (m - 5 / 2)
    have := Real.rpow_nonneg hκ m
    positivity
  refine ⟨96 + 4 * A ^ 2 + 4 * K, by positivity, ?_⟩
  intro g d τ g₀ hg hτ hτα hg₀ V hV w hw t l hl
  have h1 (y z : g.Y) (h : siteDist y z = 1) :
      ‖(V y : Amb (d + 1)) - V z‖ ≤ 1 := by
    obtain ⟨x, hx⟩ := index_surj g hg y
    have h2 : edgeVariation (Bg.ambientConfig V) y ≤
        edgeAverage α (Bg.ambientConfig V) y := by
      refine le_of_eq_of_le ?_ (Finset.single_le_sum
        (f := fun z => Real.exp (-α * siteDist y z) * edgeVariation (Bg.ambientConfig V) z)
        (fun z _ => mul_nonneg (Real.exp_nonneg _) (edgeVar_nonneg z)) (Finset.mem_univ y))
      simp [siteDist]
    have h3 : g₀ + edgeAverage α (Bg.ambientConfig V) y ≤ 1 := hx ▸ hl x
    have h4 := norm_sub_le_edgeVar (V := V) h
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro x Y Z u r
    set X := g.index x with hX
    have ht : 0 ≤ edgeAverage α (Bg.ambientConfig V) X :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (edgeVar_nonneg _)
    have hT : edgeAverage α (Bg.ambientConfig V) X ≤ l x :=
      le_add_of_nonneg_left hg₀
    have hl0 : 0 ≤ l x := ht.trans hT
    set G := Real.exp ((3 * α + τ) * r) with hG
    have hB : 0 ≤ bvar α V w X := bvar_nonneg _ _
    have hsite (y : g.Y) (hy : siteDist X y ≤ r) :
        ‖Bg.spinProj (V X : Amb (d + 1)) (w y - w X)‖ ≤
            2 * G * (bvar α V w X + l x ^ 2 * ‖w X‖) ∧
          |inner ℝ (V X : Amb (d + 1)) (w y) + inner ℝ (w X) (V y : Amb (d + 1))| ≤
            2 * G * l x * (bvar α V w X + l x * ‖w X‖) ∧
          ‖(V y : Amb (d + 1)) - V X‖ ≤ G * l x := by
      obtain ⟨p, a, c⟩ := local_bounds hτ.le hw hV h1 hα.le X y hT (hl x)
      have hGy : Real.exp ((3 * α + τ) * siteDist X y) ≤ G :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hy) (by linarith))
      exact ⟨p.trans (by gcongr), a.trans (by gcongr), c.trans (by gcongr)⟩
    obtain ⟨p₁, a₁, c₁⟩ := hsite Y (le_max_left _ _)
    obtain ⟨p₂, a₂, c₂⟩ := hsite Z (le_max_right _ _)
    have h := pair_bound (norm_eq_of_mem_sphere (V X)) (Real.exp_nonneg _) hB hl0 (hl x)
      p₁ p₂ a₁ a₂ c₁ c₂
    refine h.trans ?_
    have hG2 : G ^ 2 ≤ Real.exp (ε * r) := by
      rw [hG, sq, ← Real.exp_add, Real.exp_le_exp]
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      nlinarith [mul_nonneg (by linarith : 0 ≤ ε - 6 * α - 2 * τ) hr]
    change 96 * G ^ 2 * (bvar α V w X ^ 2 + l x ^ 3 * ‖w X‖ ^ 2) ≤
      (96 + 4 * A ^ 2 + 4 * K) * Real.exp (ε * r) *
        (bvar α V w X ^ 2 + l x ^ 3 * ‖w X‖ ^ 2)
    refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ hG2 (sq_nonneg _) (by positivity))
      (add_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg hl0 _) (sq_nonneg _)))
    linarith [sq_nonneg A]
  · have hG : 0 ≤ edgeForm V w :=
      Finset.sum_nonneg fun y _ => projectedEdge_nonneg y
    have h := sum_index_le_sq g hg (fun y => bvar α V w y ^ 2) fun _ => sq_nonneg _
    refine h.trans ?_
    refine (mul_le_mul_of_nonneg_left (sum_bvar_sq_le (hA g.coarse)) (by positivity)).trans ?_
    have h0 : 0 ≤ (96 + 4 * K) * (g.L : ℝ) ^ 2 * edgeForm V w := by positivity
    linear_combination h0
  · have hG : 0 ≤ edgeForm V w :=
      Finset.sum_nonneg fun y _ => projectedEdge_nonneg y
    have hS : 0 ≤ chordForm V w := Finset.sum_nonneg fun y _ =>
      mul_nonneg (Real.rpow_nonneg (edgeVar_nonneg y) _) (sq_nonneg _)
    set f := fun y => edgeAverage α (Bg.ambientConfig V) y ^ m * ‖w y‖ ^ 2 with hf
    have hf0 (y : g.Y) : 0 ≤ f y := mul_nonneg (Real.rpow_nonneg
      (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (edgeVar_nonneg _)) _)
      (sq_nonneg _)
    refine (sum_index_le_sq g hg f hf0).trans ?_
    have h := sum_average_rpow_le hτ.le hw hV h1 hα.le hτα.le hm hκ (hA g.coarse)
      (hB₂ g.coarse) (hBs g.coarse) (edgeVar_le hτ.le hV (hB₁ g.coarse))
    set P := τ ^ (m - 5 / 2) * chordForm V w + τ ^ m * edgeForm V w with hP
    have h5 := Real.rpow_nonneg hτ.le (m - 5 / 2)
    have hm0 := Real.rpow_nonneg hτ.le m
    have hP0 : 0 ≤ P := by positivity
    have h' : ∑ y, f y ≤ K * P := by
      refine h.trans ?_
      rw [hKdef, mul_assoc (A ^ (m - 1) * (2 * B₂))]
      refine mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (Real.rpow_nonneg hA0 _) (by positivity))
      rw [Real.mul_rpow hκ hτ.le, Real.mul_rpow hκ hτ.le, hP]
      have k1 := Real.rpow_nonneg hκ (m - 5 / 2)
      have k2 := Real.rpow_nonneg hκ m
      have c1 : 0 ≤ κ ^ (m - 5 / 2) * (τ ^ m * edgeForm V w) := by positivity
      have c2 : 0 ≤ κ ^ m * Bs ^ 2 * (τ ^ (m - 5 / 2) * chordForm V w) := by positivity
      linear_combination c1 + c2
    refine (mul_le_mul_of_nonneg_left h' (by positivity)).trans ?_
    have h0 : 0 ≤ (96 + 4 * A ^ 2) * (g.L : ℝ) ^ 2 * P := by positivity
    linear_combination h0

end SigmaModel
