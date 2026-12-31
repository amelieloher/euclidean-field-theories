module

public import YMFlow.M3.Proofs.Graphs.Inverse
public import YMFlow.Lib.Graphs.RAA3

/-!
# x.graphs, stage 3f: the inverse of `𝔨_U𝒟_U(0)` for the tree gauge
-/

@[expose] public section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow
open scoped Classical ENNReal

variable {N : ℕ} {R : Type} [CommRing R]
variable {coarse : Pt R → Prop} {tree : Link R → Prop} {D : ℕ} (c : Cel R coarse tree D)

variable [Nontrivial (CV N)]

theorem Cel.invT_left (U : Field R (SU N)) (φ φ' : Pt R × LieIdx N) (hφ' : ¬ coarse φ'.1) :
    HasSum (fun τ : Link R × LieIdx N => if tree τ.1 then c.invT U φ τ * gaugeDKer U 0 τ φ' else 0)
      (if φ = φ' then 1 else 0) := by
  obtain ⟨x, α⟩ := φ
  obtain ⟨y, β⟩ := φ'
  set s : XF R (CV N) := ptX y ((c.g y)⁻¹ • bs β) with hs
  set G : XF R (CV N) →L[ℝ] ℝ := c.g x • (evX (coC α) x).comp (RA c.walkT (repC N) U 0) with hG
  have hT : TA c.walkT (repC N) U 0 s = ∑ μ, if tree (y, μ) then
      ptX (y + unit μ) ((c.g (y + unit μ))⁻¹ • (repC N).Ad (U (y, μ))⁻¹ (bs β)) else 0 := by
    apply lp.ext
    funext z
    rw [TA_zero_apply, c.stepT_eq, lp.coeFn_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hs, ptX_apply]
    by_cases hz : z - unit μ = y
    · have hz' : z = y + unit μ := by rw [← hz, sub_add_cancel]
      subst hz'
      rw [if_pos hz, hz]
      split_ifs with ht
      · rw [ptX_apply, if_pos rfl, map_smul, smul_smul, c.g_tree ht, mul_inv]; norm_num
      · rfl
    · rw [if_neg hz, map_zero, smul_zero, ite_self]
      split_ifs with ht
      · rw [ptX_apply, if_neg fun h => hz (by rw [h, add_sub_cancel_right])]
      · rfl
  have e1 : G (s - TA c.walkT (repC N) U 0 s) = if ((x, α) : Pt R × LieIdx N) = (y, β) then 1 else 0 := by
    have e2 : ∀ w, G w = c.g x * coC α (RA c.walkT (repC N) U 0 w x) := fun _ => rfl
    rw [e2, RA_right, hs, ptX_apply]
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl, map_smul, show coC α (bs β : CV N) = (bs β : CV N) α from rfl, bs_apply, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ (c.g_pos x).ne', one_mul]
      simp
    · rw [if_neg hxy, if_neg fun h => hxy (Prod.ext_iff.1 h).1]; simp
  have h := hasSum_Dstar U y β fun i => if tree i.1 then G (c.srcT U i) else 0
  have e3 : ∑ μ, (∑ γ, adSUMat (U (y - unit μ, μ)) γ β *
        (if tree (y - unit μ, μ) then G (c.srcT U ((y - unit μ, μ), γ)) else 0) -
      if tree (y, μ) then G (c.srcT U ((y, μ), β)) else 0) = G (s - TA c.walkT (repC N) U 0 s) := by
    rw [Finset.sum_sub_distrib, map_sub, hT, map_sum]
    congr 1
    · have e4 : ∀ μ, ∑ γ, adSUMat (U (y - unit μ, μ)) γ β *
          (if tree (y - unit μ, μ) then G (c.srcT U ((y - unit μ, μ), γ)) else 0) =
          if tree (y - unit μ, μ) then G s else 0 := by
        intro μ
        split_ifs with ht
        · have e5 : s = ∑ γ, adSUMat (U (y - unit μ, μ)) γ β • c.srcT U ((y - unit μ, μ), γ) := by
            have e6 : ∀ γ, adSUMat (U (y - unit μ, μ)) γ β • c.srcT U ((y - unit μ, μ), γ) =
                ptX y (adSUMat (U (y - unit μ, μ)) γ β • (c.g y)⁻¹ • (repC N).Ad (U (y - unit μ, μ))⁻¹ (bs γ)) := by
              intro γ
              unfold Cel.srcT
              rw [show Link.tgt ((y - unit μ, μ) : Link R) = y from sub_add_cancel _ _, ← ptX_smul]
            rw [Finset.sum_congr rfl fun γ _ => e6 γ, ← ptX_sum, hs]
            congr 1
            simp only [smul_comm _ (c.g y)⁻¹]
            rw [← Finset.smul_sum]
            congr 1
            have e7 : (repC N).Ad (U (y - unit μ, μ)) (bs β) = ∑ γ, adSUMat (U (y - unit μ, μ)) γ β • bs γ := by
              ext δ
              rw [repC_bs, sum_coord]
              simp [bs_apply]
            conv_lhs => rw [← repC_inv_mul (U (y - unit μ, μ)) (bs β), e7, map_sum]
            simp only [map_smul]
          conv_rhs => rw [e5, map_sum]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [map_smul, smul_eq_mul]
        · simp
      rw [Finset.sum_congr rfl fun μ _ => e4 μ, c.tree_sum, if_neg hφ']
    · refine Finset.sum_congr rfl fun μ _ => ?_
      split_ifs
      · rfl
      · rw [map_zero]
  rw [e3, e1] at h
  refine h.congr_fun fun τ => ?_
  by_cases ht : tree τ.1
  · rw [if_pos ht, if_pos ht, mul_comm]; rfl
  · rw [if_neg ht, if_neg ht, mul_zero]

end YMFlow.M3.Proofs.Graphs
