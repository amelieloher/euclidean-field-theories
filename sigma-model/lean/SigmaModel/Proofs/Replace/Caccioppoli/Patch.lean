module

public import SigmaModel.Proofs.Replace.Caccioppoli.Geometry
public import SigmaModel.Proofs.Replace.Caccioppoli.Weights
public import SigmaModel.Proofs.Replace.Caccioppoli.Euler

/-! Local energy accounting for CompactReplaceCaccioppoli (P2:L1320–1351). -/

public section

namespace SigmaModel.ReplaceCaccioppoli

open Compact Replace Bg.PathGeometry

noncomputable section

structure Patch (R : ℕ) [NeZero R] where
  P : Problem R
  l : ℝ
  v : Site R R → Amb 3
  hlocal : P.Local
  hu : P.u ≤ 1
  hl : 64 ≤ l
  hlu : l ≤ 1/P.u
  outside : ∀ x ∉ ball P.x (radius (l/2)), v x = SigmaModel.ambient P.q x

variable {R : ℕ} [NeZero R]

namespace Patch

variable (Q : Patch R)

@[expose] def η (x : Site R R) : ℝ := cutoff Q.P.x x Q.l
@[expose] def ξ (i : Fin 2) : Site R R → Amb 3 := forward Q.v i
@[expose] def En : ℝ := E (lambda Q.P.d) Q.v Q.P.x Q.l
@[expose] def A (i j : Fin 2) (x : Site R R) : ℝ :=
  scale (lambda Q.P.d) (‖Q.ξ j x‖ + ‖Q.ξ j (x+step R R i)‖)
@[expose] def test (i : Fin 2) (x : Site R R) : Amb 3 := Q.η x ^ 2 • Q.ξ i x
@[expose] def weighted (i : Fin 2) (x : Site R R) : Amb 3 :=
  Q.η x • weightedGradient (lambda Q.P.d) (Q.ξ i x)

theorem lpos : 0 < Q.l := by linarith [Q.hl]

theorem upos : 0 < Q.P.u := by
  have hd := Q.hlocal.1
  exact hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans_le Q.hlocal.2.2.1

theorem lam_nonneg : 0 ≤ lambda Q.P.d := by
  have hζ := Q.hlocal.1.2.2.1
  unfold lambda
  have hd := Q.hlocal.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact mul_nonneg hζ.le (Real.rpow_nonneg hd.le _)

theorem η_bounds (x : Site R R) : 0 ≤ Q.η x ∧ Q.η x ≤ 1 :=
  cutoff_bounds _ _ _

theorem η_dist {x : Site R R} (h : Q.η x ≠ 0) :
    (siteMaxDist Q.P.x x : ℝ) < Q.l/4 :=
  cutoff_pos_dist Q.lpos (lt_of_le_of_ne (Q.η_bounds x).1 (Ne.symm h))

theorem η_lip (x y : Site R R) : |Q.η x - Q.η y| ≤ 8/Q.l * siteDist x y :=
  cutoff_lipschitz _ _ _ Q.lpos

theorem η_step_lip (x : Site R R) (j : Fin 2) :
    |Q.η (x+step R R j) - Q.η x| ≤ 8/Q.l := by
  have h := Q.η_lip x (x+step R R j)
  rw [abs_sub_comm] at h
  have hd : (siteDist x (x+step R R j) : ℝ) ≤ 1 := by
    exact_mod_cast dist_step_le (x,j)
  exact h.trans (by simpa using mul_le_mul_of_nonneg_left hd (div_nonneg (by norm_num) Q.lpos.le))

theorem test_support (i : Fin 2) :
    ∀ x ∉ ball Q.P.x (radius (Q.l/2)), Q.test i x = 0 := by
  intro x hx
  by_cases h : Q.η x = 0
  · simp [test, h]
  · exact (hx ((ball_mem_real (div_nonneg Q.lpos.le (by norm_num))).2
      (by linarith [Q.η_dist h, Q.lpos]))).elim

theorem shifted_test_support (i : Fin 2) :
    ∀ x ∉ ball Q.P.x (radius (Q.l/2)), Q.test i (x-step R R i) = 0 := by
  intro x hx
  by_cases h : Q.η (x-step R R i) = 0
  · simp [test, h]
  · have hd := Q.η_dist h
    have ht := maxDist_step Q.P.x (x-step R R i) i
    rw [sub_add_cancel] at ht
    have ht' : (siteMaxDist Q.P.x x : ℝ) ≤ siteMaxDist Q.P.x (x-step R R i) + 1 := by
      exact_mod_cast ht
    exact (hx ((ball_mem_real (div_nonneg Q.lpos.le (by norm_num))).2
      (by linarith [Q.hl]))).elim

theorem En_nonneg : 0 ≤ Q.En := by
  unfold En E energy
  exact Finset.sum_nonneg fun e _ => W_nonneg Q.lam_nonneg (norm_nonneg _)

theorem ξ_inside {x : Site R R} {i : Fin 2}
    (h : (siteMaxDist Q.P.x x : ℝ) + 1 ≤ Q.l) :
    (x,i) ∈ insideBonds (ball Q.P.x (radius Q.l)) := by
  classical
  unfold insideBonds
  apply Finset.mem_filter.mpr
  constructor
  · exact Finset.mem_product.mpr ⟨(ball_mem_real Q.lpos.le).2 (by linarith),
      Finset.mem_univ _⟩
  · change x+step R R i ∈ ball Q.P.x (radius Q.l)
    apply (ball_mem_real Q.lpos.le).2
    have hh := maxDist_step Q.P.x x i
    have hh' : (siteMaxDist Q.P.x (x+step R R i) : ℝ) ≤
        siteMaxDist Q.P.x x + 1 := by exact_mod_cast hh
    linarith


theorem sum_W_le (s : Finset (Site R R)) (a : Site R R) (i : Fin 2)
    (h : ∀ x ∈ s, (siteMaxDist Q.P.x (x+a) : ℝ)+1 ≤ Q.l) :
    ∑ x ∈ s, W (lambda Q.P.d) ‖Q.ξ i (x+a)‖ ≤ Q.En := by
  let f (x : Site R R) : Bond R := (x+a,i)
  have hf : Function.Injective f := fun x y hh =>
    add_right_cancel (congrArg Prod.fst hh)
  have hs : s.image f ⊆ insideBonds (ball Q.P.x (radius Q.l)) := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    exact Q.ξ_inside (h x hx)
  unfold En E energy
  have he := Finset.sum_le_sum_of_subset_of_nonneg hs
    (f := fun e => W (lambda Q.P.d) ‖diff Q.v e‖)
    (fun e _ _ => W_nonneg Q.lam_nonneg (norm_nonneg _))
  rw [Finset.sum_image (fun x _ y _ hxy => hf hxy)] at he
  simpa only [f, ξ, forward_diff] using he

theorem sum_norm_sq_le (s : Finset (Site R R)) (i : Fin 2)
    (h : ∀ x ∈ s, (siteMaxDist Q.P.x x : ℝ)+1 ≤ Q.l) :
    ∑ x ∈ s, ‖Q.ξ i x‖^2 ≤ Q.En := by
  calc
    _ ≤ ∑ x ∈ s, W (lambda Q.P.d) ‖Q.ξ i x‖ := by
      apply Finset.sum_le_sum
      intro x _
      unfold W
      exact le_add_of_nonneg_right (by
        exact mul_nonneg Q.lam_nonneg (Real.rpow_nonneg (norm_nonneg _) _))
    _ ≤ _ := by simpa only [add_zero] using Q.sum_W_le s 0 i (by simpa using h)

theorem cutoff_L2 (i : Fin 2) : (∑ x, ‖Q.weighted i x‖^2) ≤ Q.En := by
  let s := (Finset.univ : Finset (Site R R)).filter (fun x => Q.η x ≠ 0)
  calc
    _ = ∑ x ∈ s, ‖Q.weighted i x‖^2 := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ => by
        by_cases h : Q.η x = 0 <;> simp [h, weighted]
    _ ≤ ∑ x ∈ s, W (lambda Q.P.d) ‖Q.ξ i x‖ := by
      apply Finset.sum_le_sum
      intro x _
      rw [weighted, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Q.η_bounds x).1,
        mul_pow, weightedGradient_norm_sq Q.lam_nonneg]
      have h := pow_le_pow_left₀ (Q.η_bounds x).1 (Q.η_bounds x).2 2
      rw [one_pow] at h
      exact mul_le_of_le_one_left (W_nonneg Q.lam_nonneg (norm_nonneg _)) h
    _ ≤ _ := by
      have h (x) (hx : x ∈ s) : (siteMaxDist Q.P.x (x+0) : ℝ)+1 ≤ Q.l := by
        simp only [add_zero]
        have hd := Q.η_dist (Finset.mem_filter.mp hx).2
        linarith [Q.hl]
      simpa only [add_zero] using Q.sum_W_le s 0 i h

end Patch
end
end SigmaModel.ReplaceCaccioppoli
