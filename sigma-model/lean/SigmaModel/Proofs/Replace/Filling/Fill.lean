module

public import SigmaModel.Proofs.Replace.Filling.IndexedFill

/-! CompactReplaceFill (P2:L1381–1384). Transport the integer square filling
through the injective wrapped patch coordinates of the torus. -/

public section

open SigmaModel.Compact SigmaModel.Replace SigmaModel.ReplaceFilling

namespace SigmaModel.ReplaceFilling

private theorem inner_ball {R m : ℕ} (hm : 2 ≤ m) (x : Site R R) :
    ball x (m-1) =
      square ((x-((m:ZMod R),(m:ZMod R)))+(1,1)) (2*m-1) := by
  have h : 2*(m-1)+1=2*m-1 := by omega
  rw [ball,h]
  congr 1
  apply Prod.ext
  · change x.1 - (((m-1:ℕ):ZMod R)) = x.1-(m:ZMod R)+1
    rw [Nat.cast_sub (by omega)]
    ring
  · change x.2 - (((m-1:ℕ):ZMod R)) = x.2-(m:ZMod R)+1
    rw [Nat.cast_sub (by omega)]
    ring

private theorem ball_boundary {R m : ℕ} (hm : 2 ≤ m) (x : Site R R) :
    ball x m \ ball x (m-1) = gridBoundary (x-((m:ZMod R),(m:ZMod R))) (2*m) := by
  rw [inner_ball hm,ball]
  rfl

private def torusFill {R n : ℕ} (a : Site R R) (q : Config (Site R R) 3)
    (w : GridConfig) : Config (Site R R) 3 := fun y =>
  if y ∈ square a (n+1) then w (y.1-a.1).val (y.2-a.2).val else q y

private theorem torusFill_grid {R n : ℕ} (a : Site R R) (hR : n < R)
    (q : Config (Site R R) 3) (w : GridConfig)
    (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
    torusFill (n := n) a q w (gridPoint a i j) = w i j := by
  have hx : gridPoint a i j ∈ square a (n+1) :=
    (mem_grid_square a _ n).mpr ⟨i,j,hi,hj,rfl⟩
  have hx₁ : (gridPoint a i j).1-a.1 = (i:ZMod R) := by simp [gridPoint]
  have hx₂ : (gridPoint a i j).2-a.2 = (j:ZMod R) := by simp [gridPoint]
  simp only [torusFill,hx,ite_true,hx₁,hx₂,ZMod.val_natCast_of_lt (hi.trans_lt hR),
    ZMod.val_natCast_of_lt (hj.trans_lt hR)]

private theorem torusFill_chord {R n : ℕ} (a : Site R R) (hR : n < R)
    (q : Config (Site R R) 3) (w : GridConfig) (e : EdgeIndex) (he : e ∈ edgeSet n) :
    chord (torusFill (n := n) a q w) (gridEdge a e) = indexChord w e := by
  obtain ⟨hi,hj⟩ := (mem_edgeSet _ _).mp he
  rcases e with ⟨i,j,d⟩
  fin_cases d
  · change chord (torusFill (n := n) a q w) (gridEdge a (i,j,0)) = indexChord w (i,j,0)
    rw [chord,grid_tip_h]
    change ‖(torusFill (n := n) a q w (gridPoint a i j) : Amb 3) -
      torusFill (n := n) a q w (gridPoint a (i+1) j)‖ = _
    rw [torusFill_grid a hR q w i j (by omega) hj,
      torusFill_grid a hR q w (i+1) j (by omega) hj]
    rfl
  · change chord (torusFill (n := n) a q w) (gridEdge a (i,j,1)) = indexChord w (i,j,1)
    rw [chord,grid_tip_v]
    change ‖(torusFill (n := n) a q w (gridPoint a j i) : Amb 3) -
      torusFill (n := n) a q w (gridPoint a j (i+1))‖ = _
    rw [torusFill_grid a hR q w j i hj (by omega),
      torusFill_grid a hR q w j (i+1) hj (by omega)]
    rfl

private theorem torusFill_boundary {R n : ℕ} (a : Site R R) (hR : n < R)
    (q : Config (Site R R) 3) (w : GridConfig)
    (hw : ∀ i ≤ n, ∀ j ≤ n, i=0 ∨ i=n ∨ j=0 ∨ j=n → w i j = q (gridPoint a i j)) :
    ∀ y ∉ square (a+(1,1)) (n-1), torusFill (n := n) a q w y = q y := by
  intro y hy
  by_cases hs : y ∈ square a (n+1)
  · obtain ⟨i,j,hi,hj,rfl⟩ := (mem_grid_square a y n).mp hs
    have hb : gridPoint a i j ∈ gridBoundary a n := Finset.mem_sdiff.mpr ⟨hs,hy⟩
    rw [torusFill_grid a hR q w i j hi hj]
    exact hw i hi j hj ((gridPoint_mem_boundary a (Or.inr hR) hi hj).mp hb)
  · simp [torusFill,hs]

end SigmaModel.ReplaceFilling

namespace SigmaModel

theorem CompactReplaceFill.proof : CompactReplaceFill.Stmt := by
  obtain ⟨C,hC,hfill⟩ := indexed_fill CompactReplaceDyadicFill.proof
  refine ⟨2*C,by positivity,?_⟩
  intro R inst m hm hR x q
  let a := x-((m:ZMod R),(m:ZMod R))
  let q' (i j : ℕ) := q (gridPoint a i j)
  obtain ⟨w,hw,hwB,hwJ⟩ := hfill (2*m) (by omega) q'
  let v := torusFill (n := 2*m) a q w
  have hnR : 2*m < R := by omega
  have hR' : R=0 ∨ 2*m+1<R := Or.inr (by omega)
  have hball : ball x m = square a (2*m+1) := rfl
  have hbd : boundaryBonds x m = insideBonds (gridBoundary a (2*m)) := by
    rw [boundaryBonds,ball_boundary hm]
  have hS (j : ℝ) : boundaryPower q x m j =
      ∑ i ∈ edgeBoundary (2*m), indexChord q' i^j := by
    rw [boundaryPower,hbd,sum_grid_boundary a (by omega) hR']
    exact Finset.sum_congr rfl (fun i _ => by rw [indexChord_grid])
  have hE (j : ℝ) : ∑ e ∈ insideBonds (ball x m), chord v e^j =
      ∑ i ∈ edgeSet (2*m), indexChord w i^j := by
    rw [hball,sum_grid_edges a hR']
    exact Finset.sum_congr rfl (fun i hi => by rw [torusFill_chord a hnR q w i hi])
  refine ⟨v,?_,?_,?_⟩
  · intro y hy
    apply torusFill_boundary a hnR q w hw y
    simpa only [inner_ball hm] using hy
  · intro B hB hq e he
    have hq'B (i : EdgeIndex) (hi : i ∈ edgeBoundary (2*m)) : indexChord q' i ≤ B := by
      rw [indexChord_grid]
      apply hq
      rw [hbd,grid_boundary_image a (by omega) hR']
      exact Finset.mem_image.mpr ⟨i,hi,rfl⟩
    rw [hball,grid_edge_image a hR'] at he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    change chord (torusFill (n := 2*m) a q w) (gridEdge a i) ≤ _
    rw [torusFill_chord a hnR q w i hi]
    exact (hwB B hB hq'B i hi).trans (by nlinarith [mul_nonneg hC.le hB])
  · intro j hj S
    have hj₀ : 1 ≤ j := by rcases hj with rfl | rfl <;> norm_num [p]
    have hj' : 0 < j := by linarith
    have hS₀ : 0 ≤ S := by
      dsimp only [S]
      rw [hS]
      exact Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (indexChord_nonneg _ _) _)
    have h := hwJ j hj
    dsimp only at h
    rw [← hS j] at h
    change ∑ i ∈ edgeSet (2*m), indexChord w i^j ≤
      C*min (((2*m:ℕ):ℝ)*S) (((2*m:ℕ):ℝ)^(1/j)*S^(1-1/j)) at h
    have hpow : ((2*m:ℕ):ℝ)^(1/j) ≤ 2*(m:ℝ)^(1/j) := by
      rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2)
        (Nat.cast_nonneg _)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        ((div_le_one₀ hj').mpr hj₀)
      simpa using hp
    have hmin : min (((2*m:ℕ):ℝ)*S) (((2*m:ℕ):ℝ)^(1/j)*S^(1-1/j)) ≤
        2*min ((m:ℝ)*S) ((m:ℝ)^(1/j)*S^(1-1/j)) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
      apply min_le_min
      · push_cast
        rw [mul_assoc]
      · linarith [mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hS₀ (1-1/j))]
    rw [hE]
    exact h.trans ((mul_le_mul_of_nonneg_left hmin hC.le).trans_eq (by ring))

end SigmaModel
