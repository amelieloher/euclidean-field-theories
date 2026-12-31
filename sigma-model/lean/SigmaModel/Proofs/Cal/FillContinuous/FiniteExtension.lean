module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.Lattice

/-! Jointly continuous finite-data extension for the boundary step of CalFillContinuous,
P2:L4596–4597. -/

public section

namespace SigmaModel.CalFillContinuous

open scoped BigOperators
noncomputable section

theorem euclidean_norm_le {ι : Type*} [Fintype ι] (z : EuclideanSpace ℝ ι) {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ i, ‖z i‖ ≤ b) :
    ‖z‖ ≤ Real.sqrt (Fintype.card ι) * b := by
  rw [EuclideanSpace.norm_eq]
  calc
    _ ≤ Real.sqrt (∑ _ : ι, b ^ 2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => by
        exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2)
    _ = _ := by simp [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hb]

/-- Coordinatewise McShane extension of finite Euclidean-valued data. The extension
is jointly continuous in the data and evaluation point. -/
theorem exists_finset_euclidean_extension {I X J : Type*}
    [Fintype I] [Nonempty I] [MetricSpace X] [Fintype J]
    (z : I → X) {L : ℝ} (hL : 0 ≤ L) :
    ∃ G : (I → EuclideanSpace ℝ J) × X → EuclideanSpace ℝ J, Continuous G ∧
      (∀ v i, (∀ j k, dist (v j) (v k) ≤ L * dist (z j) (z k)) → G (v, z i) = v i) ∧
      ∀ v x y, dist (G (v, x)) (G (v, y)) ≤ (Real.sqrt (Fintype.card J) * L) * dist x y := by
  classical
  let s : Finset I := Finset.univ
  have hs : s.Nonempty := Finset.univ_nonempty
  let g (v : I → EuclideanSpace ℝ J) (x : X) (i : J) : ℝ :=
    s.inf' hs (fun j => v j i + L * dist x (z j))
  let G (p : (I → EuclideanSpace ℝ J) × X) : EuclideanSpace ℝ J :=
    WithLp.toLp 2 (g p.1 p.2)
  refine ⟨G, ?_, ?_, ?_⟩
  · apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    apply Continuous.finset_inf'_apply hs
    intro j _
    have h : Continuous (fun p : (I → EuclideanSpace ℝ J) × X => p.1 j i) :=
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp
        ((continuous_apply j).comp continuous_fst)
    exact h.add (continuous_const.mul (continuous_snd.dist continuous_const))
  · intro v i hv
    ext k
    change g v (z i) k = v i k
    refine le_antisymm ?_ (Finset.le_inf' hs _ fun j _ => ?_)
    · simpa using (Finset.inf'_le (fun j => v j k + L * dist (z i) (z j))
        (show i ∈ s from Finset.mem_univ i))
    have hd : |v i k - v j k| ≤ dist (v i) (v j) := by
      have hh := PiLp.norm_apply_le (v i - v j) k
      change ‖v i k - v j k‖ ≤ ‖v i - v j‖ at hh
      simpa only [dist_eq_norm, Real.norm_eq_abs] using hh
    linarith [(le_abs_self _).trans (hd.trans (hv i j))]
  · intro v x y
    have hdiff (p q : X) (i : J) : g v p i - g v q i ≤ L * dist p q := by
      obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_inf' hs
        (fun j => v j i + L * dist q (z j))
      change g v q i = _ at he
      have hmin : g v p i ≤ v j i + L * dist p (z j) := Finset.inf'_le _ hj
      linarith [mul_le_mul_of_nonneg_left (dist_triangle p q (z j)) hL]
    rw [dist_eq_norm]
    have h := euclidean_norm_le (G (v, x) - G (v, y)) (mul_nonneg hL (dist_nonneg (x := x)))
      (fun i => by
        change |g v x i - g v y i| ≤ L * dist x y
        have hh := hdiff y x i
        rw [dist_comm y x] at hh
        exact abs_le.mpr ⟨by linarith, hdiff x y i⟩)
    exact h.trans_eq (mul_assoc _ _ _).symm

end
end SigmaModel.CalFillContinuous
