module

public import KPZ.Proofs.Sec11.Window.TimeGrid

/-!
# Chaining a superadditive function along a straight line

At each finer grid the inward approximation extends by at most one new
cell at either end. A geometric reserve pays for these extensions.
-/

open Filter Set
open scoped Topology

namespace KPZ.WindowProof

/-- A gap of at most the specified number of cells follows from the time difference. -/
public theorem timeGrid_gap {a d : ℝ} (hd : 0 < d) {n i j N : ℕ}
    (h : timeGrid a d n j - timeGrid a d n i ≤ (N : ℝ) * timeStep d n) :
    j ≤ i + N := by
  rw [timeGrid_sub] at h
  have hh := (mul_le_mul_iff_left₀ (timeStep_pos hd n)).mp h
  exact_mod_cast (show (j : ℝ) ≤ (i : ℝ) + N by linarith)

private theorem chain_step {F : ℝ → ℝ → ℝ} {a s t u v : ℝ}
    (hF : ∀ s u t, s ≤ u → u ≤ t → F s u + F u t ≤ F s t)
    (hu : s ≤ u) (hv : u ≤ v) (ht : v ≤ t)
    (h₁ : -a ≤ F s u) (h₂ : -a ≤ F v t) :
    F u v - 2 * a ≤ F s t := by
  linarith only [hF s u t hu (hv.trans ht), hF u v t hv ht, h₁, h₂]

private theorem inward_edge_bounds {F : ℝ → ℝ → ℝ} {a d β D s t : ℝ}
    (hd : 0 < d) (hD : 0 ≤ D) (hs : a ≤ s) (ht : a ≤ t)
    (hzero : ∀ u, F u u = 0)
    (hgrid : ∀ n i j : ℕ, i < j → j ≤ i + 10 →
      s ≤ timeGrid a d n i → timeGrid a d n j ≤ t →
      -D * timeStep d n ^ β ≤ F (timeGrid a d n i) (timeGrid a d n j))
    (m : ℕ) :
    let l := fun n => timeGrid a d n (timeCeil a d s n)
    let r := fun n => timeGrid a d n (timeFloor a d t n)
    l m < r m →
    -D * timeStep d (m + 1) ^ β ≤ F (l (m + 1)) (l m) ∧
    -D * timeStep d (m + 1) ^ β ≤ F (r m) (r (m + 1)) := by
  intro l r hm
  have hl (n : ℕ) := timeCeil_bounds hd hs n
  have hr (n : ℕ) := timeFloor_bounds hd ht n
  have hnextl : l (m + 1) ≤ l m := by
    dsimp only [l]
    rw [← timeGrid_twice a d m (timeCeil a d s m)]
    exact (timeGrid_strictMono a d hd (m+1)).monotone (timeCeil_next hd hs m).1
  have hnextr : r m ≤ r (m + 1) := by
    dsimp only [r]
    rw [← timeGrid_twice a d m (timeFloor a d t m)]
    exact (timeGrid_strictMono a d hd (m+1)).monotone (timeFloor_next hd ht m).1
  have hleft : -D * timeStep d (m + 1) ^ β ≤ F (l (m + 1)) (l m) := by
        by_cases he : l (m + 1) = l m
        · rw [he, hzero]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hD) (Real.rpow_nonneg (timeStep_pos hd _).le _)
        · have hh := (timeGrid_strictMono a d hd (m+1)).lt_iff_lt.mp
            (show timeGrid a d (m+1) (timeCeil a d s (m+1)) <
              timeGrid a d (m+1) (2 * timeCeil a d s m) by
              rw [timeGrid_twice]; exact lt_of_le_of_ne hnextl he)
          have hh' : 2 * timeCeil a d s m ≤ timeCeil a d s (m+1) + 10 :=
            (timeCeil_next hd hs m).2.trans (by omega)
          have ht' : timeGrid a d (m+1) (2 * timeCeil a d s m) ≤ t := by
            rw [timeGrid_twice]
            exact hm.le.trans (hr m).1
          simpa only [timeGrid_twice] using hgrid (m+1) _ _ hh hh' (hl (m+1)).1 ht'
  have hright : -D * timeStep d (m + 1) ^ β ≤ F (r m) (r (m + 1)) := by
        by_cases he : r m = r (m + 1)
        · rw [he, hzero]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hD) (Real.rpow_nonneg (timeStep_pos hd _).le _)
        · have hh := (timeGrid_strictMono a d hd (m+1)).lt_iff_lt.mp
            (show timeGrid a d (m+1) (2 * timeFloor a d t m) <
              timeGrid a d (m+1) (timeFloor a d t (m+1)) by
              rw [timeGrid_twice]; exact lt_of_le_of_ne hnextr he)
          have hh' : timeFloor a d t (m+1) ≤ 2 * timeFloor a d t m + 10 :=
            (timeFloor_next hd ht m).2.trans (by omega)
          have hs' : s ≤ timeGrid a d (m+1) (2 * timeFloor a d t m) := by
            rw [timeGrid_twice]
            exact (hl m).1.trans hm.le
          simpa only [timeGrid_twice] using hgrid (m+1) _ _ hh hh' hs' (hr (m+1)).1
  exact ⟨hleft, hright⟩

private theorem reserve_decrease {d D β : ℝ} (hd : 0 < d) (hD : 0 ≤ D) (hβ : 0 < β) (m : ℕ) :
    let K := 2 / (1 - (2 : ℝ) ^ (-β))
    D * K * timeStep d (m+1) ^ β + 2 * (D * timeStep d (m+1) ^ β) ≤
      D * K * timeStep d m ^ β := by
  intro K
  let ρ := (2 : ℝ) ^ (-β)
  have hρ : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hK : K * (1 - ρ) = 2 := div_mul_cancel₀ _ (sub_pos.mpr hρ).ne'
  rw [timeStep_rpow_succ d β hd m]
  have hKρ : K * ρ + 2 = K := by linarith only [hK, mul_sub K 1 ρ, mul_one K]
  have he : (K + 2) * ρ ≤ K := by linarith only [hKρ, hρ]
  nlinarith only [mul_le_mul_of_nonneg_left he
    (mul_nonneg hD (Real.rpow_nonneg (timeStep_pos hd m).le β))]

/-- The lower bound from inward dyadic approximations. The hypotheses on grid values
are only needed inside the interval whose endpoints are being estimated. -/
public theorem chain_lower {F : ℝ → ℝ → ℝ} {a d β D s t : ℝ}
    (hd : 0 < d) (hβ : 0 < β) (hD : 0 ≤ D)
    (hs : s ∈ Icc a (a + d)) (ht : t ∈ Icc a (a + d)) (hst : s < t)
    (hF : ∀ s u t, s ≤ u → u ≤ t → F s u + F u t ≤ F s t)
    (hzero : ∀ u, F u u = 0)
    (hcont : ContinuousAt (fun p : ℝ × ℝ => F p.1 p.2) (s,t))
    (hgrid : ∀ n i j : ℕ, i < j → j ≤ i + 10 →
      s ≤ timeGrid a d n i → timeGrid a d n j ≤ t →
      -D * timeStep d n ^ β ≤ F (timeGrid a d n i) (timeGrid a d n j)) :
    -D * (1 + 2 / (1 - (2 : ℝ) ^ (-β))) * (t - s) ^ β ≤ F s t := by
  obtain ⟨n, hn₁, hn₂⟩ := exists_timeStep d (t - s) hd (sub_pos.mpr hst)
    (by linarith [hs.1, ht.2])
  let l := fun m => timeGrid a d m (timeCeil a d s m)
  let r := fun m => timeGrid a d m (timeFloor a d t m)
  have hl (m : ℕ) := timeCeil_bounds hd hs.1 m
  have hr (m : ℕ) := timeFloor_bounds hd ht.1 m
  have hl' (m : ℕ) : l (m + 1) ≤ l m := by
    dsimp only [l]
    rw [← timeGrid_twice a d m (timeCeil a d s m)]
    exact (timeGrid_strictMono a d hd (m+1)).monotone (timeCeil_next hd hs.1 m).1
  have hr' (m : ℕ) : r m ≤ r (m + 1) := by
    dsimp only [r]
    rw [← timeGrid_twice a d m (timeFloor a d t m)]
    exact (timeGrid_strictMono a d hd (m+1)).monotone (timeFloor_next hd ht.1 m).1
  have hlr : l n < r n := by linarith [(hl n).2, (hr n).2]
  have hi : timeCeil a d s n < timeFloor a d t n :=
    (timeGrid_strictMono a d hd n).lt_iff_lt.mp hlr
  have hj : timeFloor a d t n ≤ timeCeil a d s n + 10 := by
    apply timeGrid_gap (a := a) (n := n) hd
    push_cast
    linarith [(hl n).1, (hr n).1, timeStep_pos hd n]
  have hbase := hgrid n _ _ hi hj (hl n).1 (hr n).1
  let ρ := (2 : ℝ) ^ (-β)
  have hρ : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let K := 2 / (1 - ρ)
  have hK : 0 < K := by dsimp [K]; positivity
  have hbound (k : ℕ) :
      l (n + k) < r (n + k) ∧
        -D * (1 + K) * timeStep d n ^ β + D * K * timeStep d (n + k) ^ β ≤
          F (l (n + k)) (r (n + k)) := by
    induction k with
    | zero =>
      rw [Nat.add_zero]
      refine ⟨hlr, ?_⟩
      convert hbase using 1
      ring
    | succ k ih =>
      rw [Nat.add_succ]
      let m := n + k
      have hnextl := hl' m
      have hnextr := hr' m
      obtain ⟨hleft, hright⟩ := inward_edge_bounds hd hD hs.1 ht.1 hzero hgrid m ih.1
      refine ⟨hnextl.trans_lt (ih.1.trans_le hnextr), ?_⟩
      have hcomp := chain_step hF hnextl ih.1.le hnextr
        (by simpa only [neg_mul] using hleft)
        (by simpa only [neg_mul] using hright)
      have hh := reserve_decrease hd hD hβ m
      change D * K * timeStep d (m+1) ^ β + 2 * (D * timeStep d (m+1) ^ β) ≤
        D * K * timeStep d m ^ β at hh
      linarith only [hcomp, ih.2, hh]
  have hseq : Tendsto (fun k : ℕ => F (l (n+k)) (r (n+k))) atTop (𝓝 (F s t)) :=
    hcont.tendsto.comp (((timeCeil_tendsto hd hs.1).prodMk_nhds (timeFloor_tendsto hd ht.1)).comp
      (by
        change Tendsto (fun k : ℕ => n + k) atTop atTop
        simpa only [Nat.add_comm n] using tendsto_add_atTop_nat n))
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds hseq fun k => ?_
  have hpow : timeStep d n ^ β ≤ (t - s) ^ β :=
    Real.rpow_le_rpow (timeStep_pos hd n).le (by linarith) hβ.le
  calc
    _ ≤ -D * (1 + K) * timeStep d n ^ β :=
      mul_le_mul_of_nonpos_left hpow (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hD) (by positivity))
    _ ≤ _ := (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg hD hK.le) (Real.rpow_nonneg (timeStep_pos hd _).le β))).trans (hbound k).2

end KPZ.WindowProof
