module

public import SigmaModel.Proofs.Replace.Boundary.Geometry

/-! Boundary averaging for CompactReplaceBoundary (P2:L1406–1410). -/

public section

namespace SigmaModel
open Compact Replace CompactPass Bg.PathGeometry
open scoped BigOperators

noncomputable section

namespace ReplaceBoundary

private def depth {R : ℕ} (x : Site R R) (e : Bond R) : ℕ :=
  max (siteMaxDist x e.1) (siteMaxDist x e.tip)

private theorem inside_iff {R : ℕ} [NeZero R] (x : Site R R) (m : ℕ) (e : Bond R) :
    e ∈ insideBonds (ball x m) ↔ depth x e ≤ m := by
  simp [mem_insideBonds, mem_ball_iff, depth]

private theorem boundary_depth {R : ℕ} [NeZero R] {x : Site R R} {m : ℕ}
    {e : Bond R} (hm : 0 < m) (he : e ∈ boundaryBonds x m) : depth x e = m := by
  simp only [boundaryBonds, mem_insideBonds, Finset.mem_sdiff, mem_ball_iff] at he
  unfold depth
  omega

private theorem depth_dist {R : ℕ} (x : Site R R) (e : Bond R) :
    siteDist x e.1 ≤ 2 * depth x e := by
  unfold depth siteDist siteMaxDist
  omega

private theorem chord_le_two {R : ℕ} (q : Config (Site R R) 3) (e : Bond R) :
    chord q e ≤ 2 := by
  have h (y : Site R R) : ‖(q y : Amb 3)‖ = 1 := by
    simp
  unfold chord
  calc
    _ ≤ ‖(q e.1 : Amb 3)‖ + ‖(q e.tip : Amb 3)‖ := norm_sub_le _ _
    _ = 2 := by rw [h, h]; norm_num

private theorem sum_weights {R : ℕ} [NeZero R] (η : ℝ) (hη : 0 < η)
    (x : Site R R) (e : Bond R) (S : Finset ℕ) :
    (∑ m ∈ S, if depth x e > m then Real.exp (-η * edgeBoxDistance x m e) else 0)
      ≤ (1 - Real.exp (-η))⁻¹ := by
  classical
  let T := S.filter (fun m => m < depth x e)
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ m ∈ T, Real.exp (-η * (depth x e - m - 1 : ℕ)) := by
      apply Finset.sum_le_sum
      intro m hm
      apply Real.exp_le_exp.mpr
      have h := edgeBoxDistance_lower x m e
      have hd : depth x e - m - 1 ≤ edgeBoxDistance x m e := by
        dsimp [depth]
        omega
      exact mul_le_mul_of_nonpos_left (by exact_mod_cast hd) (by linarith)
    _ ≤ ∑' k : ℕ, Real.exp (-η * k) := by
      have hinj : Set.InjOn (fun m : ℕ => depth x e - m - 1) ↑T := by
        intro a ha b hb hab
        simp only [Finset.mem_coe, T, Finset.mem_filter] at ha hb
        dsimp only at hab
        omega
      rw [← Finset.sum_image (f := fun k : ℕ => Real.exp (-η * k)) hinj]
      have he : Real.exp (-η) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hs : Summable (fun k : ℕ => Real.exp (-η * k)) := by
        have heq (k : ℕ) : Real.exp (-η * k) = Real.exp (-η) ^ k := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        simp_rw [heq]
        exact
          summable_geometric_of_lt_one (Real.exp_nonneg (-η)) he
      exact hs.sum_le_tsum _ (fun _ _ => Real.exp_nonneg _)
    _ = _ := by
      have heq (k : ℕ) : Real.exp (-η * k) = Real.exp (-η) ^ k := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      simp_rw [heq]
      rw [tsum_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by linarith))]

private theorem boundary_sum_le {R : ℕ} [NeZero R] (q : Config (Site R R) 3)
    (x : Site R R) (m : ℕ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam) :
    boundaryPower q x m 2 + lam * boundaryPower q x m p ≤
      ∑ e : Bond R, if depth x e = m then W lam (chord q e) else 0 := by
  unfold boundaryPower W
  simp only [Real.rpow_two]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg (f := fun e : Bond R =>
    chord q e ^ (2 : ℕ) + lam * chord q e ^ p)
  · intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, boundary_depth hm he⟩
  · intro e _ _
    exact add_nonneg (sq_nonneg _) (mul_nonneg hlam (Real.rpow_nonneg (norm_nonneg _) _))

private theorem far_weight {R : ℕ} [NeZero R] {η l : ℝ} (hη : 0 < η)
    (hl : 8 ≤ l) (x : Site R R) (m : ℕ) (hm : (m : ℝ) ≤ 3*l)
    (e : Bond R) (he : 4*l < (depth x e : ℝ)) :
    Real.exp (-η * edgeBoxDistance x m e) ≤
      Real.exp (-η*l/4) * Real.exp (-(η/16) * siteDist x e.1) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hd : (depth x e : ℝ) ≤ m + (edgeBoxDistance x m e : ℝ) + 1 := by
    exact_mod_cast edgeBoxDistance_lower x m e
  have hdist : (siteDist x e.1 : ℝ) ≤ 2 * depth x e := by exact_mod_cast depth_dist x e
  have h : l/4 + (siteDist x e.1 : ℝ)/16 ≤ edgeBoxDistance x m e := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h hη.le]

private theorem candidate_count (l : ℝ) (hl : 8 ≤ l) :
    let S := Finset.Icc ⌈2*l⌉₊ (3*radius l)
    l / 2 ≤ (S.card : ℝ) := by
  dsimp only
  rw [Nat.card_Icc]
  have hf := Nat.lt_floor_add_one l
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 2*l by linarith)
  have h : ⌈2*l⌉₊ ≤ 3*radius l + 1 := by
    have h' : (⌈2*l⌉₊ : ℝ) ≤ (3*radius l + 1 : ℕ) := by
      simp only [radius, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      linarith
    exact_mod_cast h'
  rw [Nat.cast_sub h]
  simp only [radius, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  linarith

private theorem energy_annulus {R : ℕ} [NeZero R] (P : Problem R)
    (hlam : 0 ≤ lambda P.d) {l : ℝ} (hl : 0 ≤ l) :
    scale (lambda P.d) P.u * (P.F (4*l) - P.F l) =
      ∑ e : Bond R, if radius l < depth P.x e ∧ depth P.x e ≤ radius (4*l)
        then W (lambda P.d) (chord P.q e) else 0 := by
  have hs : 0 < scale (lambda P.d) P.u := by unfold scale; positivity
  unfold Problem.F Replace.F
  rw [← sub_div, mul_div_cancel₀ _ hs.ne']
  unfold E energy
  have hsub : insideBonds (ball P.x (radius l)) ⊆
      insideBonds (ball P.x (radius (4*l))) := by
    apply insideBonds_mono
    intro y hy
    rw [mem_ball_iff] at hy ⊢
    exact hy.trans (Nat.floor_mono (by linarith))
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  -- Convert the annulus to a depth condition.
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext e
    simp [inside_iff, and_comm]
  · intro e _
    simp [diff, Replace.ambient, chord, norm_sub_rev]

private theorem average_bound {R : ℕ} [NeZero R] (η : ℝ) (hη : 0 < η)
    (P : Problem R) (hlam : 0 ≤ lambda P.d) (l : ℝ) (hl : 8 ≤ l) :
    let S := Finset.Icc ⌈2*l⌉₊ (3*radius l)
    (∑ m ∈ S, (boundaryPower P.q P.x m 2 + lambda P.d * boundaryPower P.q P.x m p +
        exteriorTail η P.q P.x m)) ≤
      (1 + (1 - Real.exp (-η))⁻¹) *
        (scale (lambda P.d) P.u * (P.F (4*l) - P.F l)) +
      S.card * (8 * CompactMargins.expMass (η/16) * Real.exp (-η*l/4)) := by
  classical
  let S := Finset.Icc ⌈2*l⌉₊ (3*radius l)
  let d := depth P.x
  let w := fun e : Bond R => W (lambda P.d) (chord P.q e)
  let b := (1 - Real.exp (-η))⁻¹
  have hb : 0 ≤ b := inv_nonneg.mpr (sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (by linarith)))
  have hm (m : ℕ) (h : m ∈ S) : 2*l ≤ (m : ℝ) ∧ (m : ℝ) ≤ 3*l := by
    have hh := Finset.mem_Icc.mp h
    constructor
    · exact (Nat.le_ceil _).trans (by exact_mod_cast hh.1)
    · have h₁ : (m : ℝ) ≤ 3*(radius l : ℝ) := by exact_mod_cast hh.2
      have h₂ := Nat.floor_le (show 0 ≤ l by linarith)
      unfold radius at h₁
      linarith
  have hw (e : Bond R) : 0 ≤ w e := by
    exact add_nonneg (sq_nonneg _) (mul_nonneg hlam (Real.rpow_nonneg (norm_nonneg _) _))
  have hw2 (e : Bond R) : chord P.q e ^ 2 ≤ w e := by
    exact le_add_of_nonneg_right (mul_nonneg hlam (Real.rpow_nonneg (norm_nonneg _) _))
  have htail (m : ℕ) : exteriorTail η P.q P.x m =
      ∑ e : Bond R, if d e > m then
        Real.exp (-η * edgeBoxDistance P.x m e) * chord P.q e ^ 2 else 0 := by
    unfold exteriorTail
    rw [← Finset.sum_filter]
    congr 1
    ext e
    simp [d, inside_iff]
  have hedge (e : Bond R) :
      (∑ m ∈ S, ((if d e = m then w e else 0) +
        (if d e > m then Real.exp (-η * edgeBoxDistance P.x m e) * chord P.q e ^ 2
          else 0))) ≤
      (1+b) * (if radius l < d e ∧ d e ≤ radius (4*l) then w e else 0) +
        S.card * (4 * Real.exp (-η*l/4) * Real.exp (-(η/16) * siteDist P.x e.1)) := by
    have hfar0 : 0 ≤ (S.card : ℝ) *
        (4 * Real.exp (-η*l/4) * Real.exp (-(η/16) * siteDist P.x e.1)) := by positivity
    by_cases hlo : d e ≤ radius l
    · have hz (m : ℕ) (h : m ∈ S) : d e < m := by
        have hd : (d e : ℝ) ≤ l := (by exact_mod_cast hlo : (d e : ℝ) ≤ radius l).trans
          (Nat.floor_le (by linarith))
        exact_mod_cast (show (d e : ℝ) < m by linarith [(hm m h).1])
      rw [ite_eq_right (show ¬(radius l < d e ∧ d e ≤ radius (4*l)) by omega)]
      simp only [mul_zero, zero_add]
      refine (Finset.sum_eq_zero fun m h => ?_).le.trans hfar0
      simp [ne_of_lt (hz m h), not_lt_of_ge (hz m h).le]
    · by_cases hhi : d e ≤ radius (4*l)
      · rw [ite_eq_left (show radius l < d e ∧ d e ≤ radius (4*l) from ⟨by omega, hhi⟩)]
        rw [Finset.sum_add_distrib]
        have htrace : (∑ m ∈ S, if d e = m then w e else 0) ≤ w e := by
          by_cases hmem : d e ∈ S
          · rw [Finset.sum_eq_single (d e)]
            · simp
            · intro m _ hne
              simp [Ne.symm hne]
            · exact fun h => (h hmem).elim
          · have hz : (∑ m ∈ S, if d e = m then w e else 0) = 0 := by
              apply Finset.sum_eq_zero
              intro m hm'
              have hne : d e ≠ m := fun he => hmem (he.symm ▸ hm')
              exact ite_eq_right hne
            rw [hz]
            exact hw e
        have ht : (∑ m ∈ S, if d e > m then
              Real.exp (-η * edgeBoxDistance P.x m e) * chord P.q e ^ 2 else 0) ≤
            b * w e := by
          calc
            _ ≤ ∑ m ∈ S, (if d e > m then
                Real.exp (-η * edgeBoxDistance P.x m e) else 0) * w e := by
              apply Finset.sum_le_sum
              intro m _
              split_ifs
              · exact mul_le_mul_of_nonneg_left (hw2 e) (Real.exp_nonneg _)
              · simp
            _ = _ * w e := by rw [Finset.sum_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_right (sum_weights η hη P.x e S) (hw e)
        linarith
      · have hd : 4*l < (d e : ℝ) := by
          have hn := Nat.lt_floor_add_one (4*l)
          have hn' : (radius (4*l) + 1 : ℕ) ≤ d e := by omega
          exact hn.trans_le (by exact_mod_cast hn')
        rw [ite_eq_right (show ¬(radius l < d e ∧ d e ≤ radius (4*l)) by omega),
          mul_zero, zero_add]
        calc
          _ ≤ ∑ _m ∈ S, 4 * Real.exp (-η*l/4) *
              Real.exp (-(η/16) * siteDist P.x e.1) := by
            apply Finset.sum_le_sum
            intro m h
            have hd' : (m : ℝ) < d e := by linarith [(hm m h).2]
            have hd'' : m < d e := by exact_mod_cast hd'
            rw [ite_eq_right (ne_of_gt hd''), ite_eq_left hd'', zero_add]
            have hch : chord P.q e ^ 2 ≤ 4 :=
              (pow_le_pow_left₀ (norm_nonneg _) (chord_le_two P.q e) 2).trans_eq (by norm_num)
            calc
              _ ≤ Real.exp (-η * edgeBoxDistance P.x m e) * 4 := by gcongr
              _ ≤ _ := by
                have hh := far_weight hη hl P.x m (hm m h).2 e hd
                linarith
          _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ ∑ m ∈ S, ∑ e : Bond R, ((if d e = m then w e else 0) +
        (if d e > m then Real.exp (-η * edgeBoxDistance P.x m e) * chord P.q e ^ 2
          else 0)) := by
      apply Finset.sum_le_sum
      intro m h
      rw [htail, Finset.sum_add_distrib]
      apply add_le_add_left
      exact boundary_sum_le P.q P.x m (by
        have := (hm m h).1
        exact_mod_cast (show (0 : ℝ) < m by linarith)) _ hlam
    _ = ∑ e : Bond R, ∑ m ∈ S, ((if d e = m then w e else 0) +
        (if d e > m then Real.exp (-η * edgeBoxDistance P.x m e) * chord P.q e ^ 2
          else 0)) := Finset.sum_comm
    _ ≤ _ := by
      calc
        _ ≤ ∑ e : Bond R, ((1+b) *
          (if radius l < d e ∧ d e ≤ radius (4*l) then w e else 0) +
          S.card * (4 * Real.exp (-η*l/4) * Real.exp (-(η/16) * siteDist P.x e.1))) :=
            Finset.sum_le_sum fun e _ => hedge e
        _ ≤ _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum,
            ← energy_annulus P hlam (by linarith : 0 ≤ l)]
          apply add_le_add_right
          simp only [← mul_assoc]
          rw [← Finset.mul_sum, Fintype.sum_prod_type]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← Finset.mul_sum]
          have hmass := CompactMargins.site_exp_sum (show 0 < η/16 by positivity) P.x
          have hc : 0 ≤ (S.card : ℝ) * 4 * Real.exp (-η*l/4) := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hmass (show 0 ≤ 2 * _ by positivity)]

end ReplaceBoundary

theorem CompactReplaceBoundary.proof : CompactReplaceBoundary.Stmt := by
  intro η hη
  let b := (1 - Real.exp (-η))⁻¹
  have hb : 0 ≤ b := inv_nonneg.mpr (sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (by linarith)))
  let B := max (2*(1+b)) (8*CompactMargins.expMass (η/16))
  have hB : 0 < B := (show 0 < 2*(1+b) by linarith).trans_le (le_max_left _ _)
  refine ⟨B, η/4, hB, by positivity, ?_⟩
  intro R inst P hlocal hu l hl _
  have hδ : 0 < P.d.δ := hlocal.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hup : 0 < P.u := hδ.trans_le hlocal.2.2.1
  have hlad : 0 ≤ lambda P.d := by
    unfold lambda
    exact mul_nonneg hlocal.1.2.2.1.le (Real.rpow_nonneg hδ.le _)
  have hl8 : 8 ≤ l := by
    have hh : 8 ≤ 8 / P.u := (le_div_iff₀ hup).mpr (by linarith)
    exact hh.trans hl
  let S := Finset.Icc ⌈2*l⌉₊ (3*radius l)
  have hc : l/2 ≤ (S.card : ℝ) := ReplaceBoundary.candidate_count l hl8
  have hcp : 0 < (S.card : ℝ) := (by linarith : 0 < l/2).trans_le hc
  have hS : S.Nonempty := Finset.card_pos.mp (by exact_mod_cast hcp)
  let A := scale (lambda P.d) P.u * (P.F (4*l)-P.F l)
  have hA : 0 ≤ A := by
    dsimp [A]
    rw [ReplaceBoundary.energy_annulus P hlad (by linarith : 0 ≤ l)]
    apply Finset.sum_nonneg
    intro e _
    split_ifs
    · exact add_nonneg (sq_nonneg _)
        (mul_nonneg hlad (Real.rpow_nonneg (norm_nonneg _) _))
    · exact le_rfl
  let f := fun m : ℕ => boundaryPower P.q P.x m 2 +
    lambda P.d * boundaryPower P.q P.x m p + exteriorTail η P.q P.x m
  let T := B*A/l + B*Real.exp (-(η/4)*l)
  have hsum : ∑ m ∈ S, f m ≤ S.card * T := by
    have hav := ReplaceBoundary.average_bound η hη P hlad l hl8
    change ∑ m ∈ S, f m ≤ (1+b)*A +
      S.card * (8*CompactMargins.expMass (η/16)*Real.exp (-η*l/4)) at hav
    refine hav.trans ?_
    have h₁ : (1+b)*A ≤ (S.card : ℝ)*(B*A/l) := by
      have hBl : 2*(1+b) ≤ B := le_max_left _ _
      have he : (1+b)*l ≤ (S.card : ℝ)*B := by
        nlinarith [mul_le_mul_of_nonneg_right hBl hcp.le,
          mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*(1+b) by linarith)]
      rw [← mul_div_assoc]
      apply (le_div_iff₀ (by linarith : 0 < l)).mpr
      nlinarith [mul_le_mul_of_nonneg_right he hA]
    have h₂ : (S.card : ℝ)*(8*CompactMargins.expMass (η/16)*Real.exp (-η*l/4))
        ≤ S.card*(B*Real.exp (-(η/4)*l)) := by
      rw [show -η*l/4 = -(η/4)*l by ring]
      gcongr
      exact le_max_right _ _
    dsimp [T]
    rw [mul_add]
    exact add_le_add h₁ h₂
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image S f hS
  have hf : f m ≤ T := by
    have h := Finset.sum_le_sum (s := S) (fun j hj => hmin j hj)
    simp only [Finset.sum_const, nsmul_eq_mul] at h
    exact le_of_mul_le_mul_left (h.trans hsum) hcp
  refine ⟨m, (Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Icc.mp hm).1),
    (Finset.mem_Icc.mp hm).2, ?_⟩
  dsimp [f, T, A] at hf
  convert hf using 1
  ring

end
end SigmaModel

