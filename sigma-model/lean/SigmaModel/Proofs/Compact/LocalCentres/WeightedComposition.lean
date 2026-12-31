module

public import SigmaModel.Proofs.Compact.LocalCentres.Pullback
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Product-weighted site jets under composition (P2:L1082)

The partition form of the Fréchet chain rule puts every direction
in exactly one inner derivative. Consequently all site weights survive.
-/

public section

open SigmaModel.Compact
open Filter Set
open scoped Topology

namespace SigmaModel.CompactLocalCentres

variable {X E F : Type*} [Fintype X] [DecidableEq X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- A product of site weights is preserved by smooth composition. -/
theorem weighted_site_comp
    (U : (X → Amb n) → E) (f : E → F) (q : X → Amb n)
    {m : ℕ} (hm : 0 < m)
    (hU : ContDiffAt ℝ m U q) (hf : ContDiffAt ℝ m f (U q))
    (C B : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B) (W : X → ℝ)
    (hW : ∀ x, 0 ≤ W x)
    (hinner : ∀ k : ℕ, 1 ≤ k → k ≤ m → ∀ (I : Fin k → X) (v : Fin k → Amb n),
      (∀ i, ‖v i‖ ≤ 1) →
      ‖iteratedFDeriv ℝ k U q (fun j => Pi.single (I j) (v j))‖ ≤
        C * ∏ j, W (I j))
    (houter : ∀ k : ℕ, 1 ≤ k → k ≤ m → ‖iteratedFDeriv ℝ k f (U q)‖ ≤ B)
    (I : Fin m → X) (v : Fin m → Amb n) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ‖iteratedFDeriv ℝ m (f ∘ U) q (fun j => Pi.single (I j) (v j))‖ ≤
      Fintype.card (OrderedFinpartition m) * B * (max 1 C) ^ m * ∏ j, W (I j) := by
  classical
  rw [iteratedFDeriv_comp hf hU le_rfl]
  let z (j : Fin m) : X → Amb n := Pi.single (I j) (v j)
  change ‖((ftaylorSeries ℝ f (U q)).taylorComp (ftaylorSeries ℝ U q) m) z‖ ≤ _
  rw [FormalMultilinearSeries.taylorComp, sum_apply]
  have hterm (p : OrderedFinpartition m) :
      ‖((ftaylorSeries ℝ f (U q)).compAlongOrderedFinpartition
        (ftaylorSeries ℝ U q) p) z‖ ≤ B * (max 1 C) ^ m * ∏ j, W (I j) := by
    rw [FormalMultilinearSeries.compAlongOrderedFinpartition_apply]
    change ‖iteratedFDeriv ℝ p.length f (U q)
      (fun i => iteratedFDeriv ℝ (p.partSize i) U q (fun j => z (p.emb i j)))‖ ≤ _
    refine (ContinuousMultilinearMap.le_of_opNorm_le
      (houter p.length (p.length_pos hm) p.length_le) _).trans ?_
    calc
      _ ≤ B * ∏ i : Fin p.length, C * ∏ j : Fin (p.partSize i), W (I (p.emb i j)) := by
        apply mul_le_mul_of_nonneg_left _ hB
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro i _
        exact hinner (p.partSize i) (p.partSize_pos i) (p.partSize_le i)
          (I ∘ p.emb i) (v ∘ p.emb i) (fun j => hv (p.emb i j))
      _ = B * C ^ p.length * ∏ j, W (I j) := by
        rw [Finset.prod_mul_distrib, p.prod_sigma_eq_prod (fun j => W (I j))]
        simp [mul_assoc]
      _ ≤ _ := by
        have hpow : C ^ p.length ≤ (max 1 C) ^ m :=
          (pow_le_pow_left₀ hC (le_max_right 1 C) _).trans
            (pow_le_pow_right₀ (le_max_left 1 C) p.length_le)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hB)
          (Finset.prod_nonneg fun _ _ => hW _)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _p : OrderedFinpartition m, B * (max 1 C) ^ m * ∏ j, W (I j) :=
      Finset.sum_le_sum fun p _ => hterm p
    _ = _ := by simp [mul_assoc]

/-- Expand arbitrary field directions into single-site directions and sum
their product weights. -/
theorem weighted_multilinear_eval {m : ℕ}
    (L : (X → Amb n) [×m]→L[ℝ] E) (C : ℝ)
    (W : X → ℝ)
    (h : ∀ (I : Fin m → X) (v : Fin m → Amb n), (∀ j, ‖v j‖ ≤ 1) →
      ‖L (fun j => Pi.single (I j) (v j))‖ ≤ C * ∏ j, W (I j))
    (v : Fin m → X → Amb n) :
    ‖L v‖ ≤ C * ∏ j, ∑ x, W x * ‖v j x‖ := by
  classical
  have hr : v = fun j => ∑ x, Pi.single x (v j x) := by
    funext j x
    simp [Finset.sum_apply, Finset.sum_pi_single]
  have hterm (I : Fin m → X) :
      ‖L (fun j => Pi.single (I j) (v j (I j)))‖ ≤
        C * ∏ j, W (I j) * ‖v j (I j)‖ := by
    let u (j : Fin m) := ‖v j (I j)‖⁻¹ • v j (I j)
    have hu (j : Fin m) : ‖u j‖ ≤ 1 := by
      by_cases hzero : v j (I j) = 0
      · simp [u, hzero]
      · simp [u, norm_smul, norm_ne_zero_iff.mpr hzero]
    have he (j : Fin m) : (Pi.single (I j) (v j (I j)) : X → Amb n) =
        ‖v j (I j)‖ • (Pi.single (I j) (u j) : X → Amb n) := by
      ext x
      by_cases hx : x = I j
      · subst x
        by_cases hz : v j (I j) = 0
        · simp [u, hz]
        · simp [u, smul_smul, norm_ne_zero_iff.mpr hz]
      · simp [hx]
    simp_rw [he, L.map_smul_univ, norm_smul, Real.norm_of_nonneg
      (Finset.prod_nonneg fun _ _ => norm_nonneg _), Finset.prod_mul_distrib]
    calc
      _ ≤ (∏ j, ‖v j (I j)‖) * (C * ∏ j, W (I j)) :=
        mul_le_mul_of_nonneg_left (h I u hu) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      _ = _ := by ring
  conv_lhs => rw [hr, L.map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ I : Fin m → X, C * ∏ j, W (I j) * ‖v j (I j)‖ :=
      Finset.sum_le_sum fun I _ => hterm I
    _ = _ := by
      rw [← Finset.mul_sum, Fintype.prod_sum]

end SigmaModel.CompactLocalCentres
