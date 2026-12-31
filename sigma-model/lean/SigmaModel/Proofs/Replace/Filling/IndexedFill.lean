module

public import SigmaModel.Proofs.Replace.Filling.ResampleCost
public import SigmaModel.Proofs.Replace.Filling.Dyadic

/-! From dyadic square fillings to arbitrary integer side lengths, P2:L1381–1384. -/

public section

open SigmaModel.Compact SigmaModel.Replace

namespace SigmaModel.ReplaceFilling

private theorem exists_dyadic_side (n : ℕ) (hn : 2 ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n ≤ 2^k ∧ 2^k ≤ 2*n := by
  have hex : ∃ k : ℕ, n ≤ 2^k := ⟨n,by
    have h : n < 2^n := n.lt_two_pow_self
    omega⟩
  let k := Nat.find hex
  have hk : n ≤ 2^k := Nat.find_spec hex
  have hk' : 1 ≤ k := by
    by_contra h
    have : k=0 := by omega
    rw [this,pow_zero] at hk
    omega
  have hprev : 2^(k-1) < n := by
    by_contra! h
    have hh := Nat.find_min' hex h
    change k ≤ k-1 at hh
    omega
  refine ⟨k,hk',hk,?_⟩
  have he : k-1+1=k := by omega
  rw [← he,pow_succ]
  omega

private theorem plane_grid_read (q : GridConfig) :
    ∀ i j : ℕ, (fun x : Site 0 0 => q (planeX x).toNat (planeY x).toNat)
      (gridPoint 0 i j) = q i j := by
  intro i j
  change q (Int.toNat (0+(i:ℤ))) (Int.toNat (0+(j:ℤ))) = q i j
  simp

private theorem boundary_chord_of_index (q : Config (Site 0 0) 3) {n : ℕ} (hn : 2 ≤ n)
    {B : ℝ} (h : ∀ e ∈ edgeBoundary n, indexChord
      (fun i j => q (gridPoint 0 i j)) e ≤ B) :
    ∀ e ∈ insideBonds (MeshCell.mk 0 n).boundary, chord q e ≤ B := by
  intro e he
  change e ∈ insideBonds (gridBoundary 0 n) at he
  rw [grid_boundary_image 0 hn (Or.inl rfl)] at he
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
  rw [← indexChord_grid]
  exact h i hi

/-- Resample arbitrary integer squares, retaining their complete boundary. -/
theorem indexed_fill (hfill : CompactReplaceDyadicFill.Stmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ q : GridConfig,
      ∃ v : GridConfig,
        (∀ i ≤ n, ∀ j ≤ n, i=0 ∨ i=n ∨ j=0 ∨ j=n → v i j = q i j) ∧
        (∀ B : ℝ, 0 ≤ B → (∀ e ∈ edgeBoundary n, indexChord q e ≤ B) →
          ∀ e ∈ edgeSet n, indexChord v e ≤ C*B) ∧
        ∀ j : ℝ, j=2 ∨ j=p →
          let S := ∑ e ∈ edgeBoundary n, indexChord q e^j
          ∑ e ∈ edgeSet n, indexChord v e^j ≤
            C*min ((n:ℝ)*S) ((n:ℝ)^(1/j)*S^(1-1/j)) := by
  obtain ⟨C,hC,hfill⟩ := hfill
  refine ⟨8*C,by positivity,?_⟩
  intro n hn q
  obtain ⟨k,hk,hkn,hk2⟩ := exists_dyadic_side n hn
  let d := 2^k-n
  have hd : d ≤ n := by dsimp [d]; omega
  have he : n+d=2^k := by dsimp [d]; omega
  have hN : 2 ≤ 2^k := hn.trans hkn
  let q' (x : Site 0 0) := stretched q d (planeX x).toNat (planeY x).toNat
  have hq' (i j : ℕ) : q' (gridPoint 0 i j) = stretched q d i j :=
    plane_grid_read _ i j
  obtain ⟨w,hw,hwB,hwJ⟩ := hfill k hk 0 q'
  let w' (i j : ℕ) := w (gridPoint 0 i j)
  let v := pulled w' d
  have hq'chord (e : EdgeIndex) : indexChord (stretched q d) e =
      chord q' (gridEdge 0 e) := by
    rw [← indexChord_grid]
    unfold indexChord lineSpin
    simp only [hq']
  have hw'chord (e : EdgeIndex) : indexChord w' e = chord w (gridEdge 0 e) :=
    indexChord_grid 0 w e
  have hS (j : ℝ) (hj : 0 < j) :
      ∑ e ∈ insideBonds (MeshCell.mk 0 (2^k)).boundary, chord q' e^j =
        ∑ e ∈ edgeBoundary n, indexChord q e^j := by
    change ∑ e ∈ insideBonds (gridBoundary 0 (2^k)), chord q' e^j = _
    rw [sum_grid_boundary 0 hN (Or.inl rfl),← he]
    calc
      _ = ∑ e ∈ edgeBoundary (n+d), indexChord (stretched q d) e^j := by
        apply Finset.sum_congr rfl
        intro e _
        rw [hq'chord]
      _ = _ := stretch_boundary_energy hd q hj
  refine ⟨v,?_,?_,?_⟩
  · intro i hi j hj hb
    have hi' := (stretch_strictMono d).monotone hi
    have hj' := (stretch_strictMono d).monotone hj
    rw [stretch_end hd,he] at hi' hj'
    have hb' : stretch d i=0 ∨ stretch d i=2^k ∨ stretch d j=0 ∨ stretch d j=2^k := by
      rcases hb with hb | hb | hb | hb
      · left; rw [hb,stretch_zero]
      · right; left; rw [hb,stretch_end hd,he]
      · right; right; left; rw [hb,stretch_zero]
      · right; right; right; rw [hb,stretch_end hd,he]
    let x := gridPoint (0 : Site 0 0) (stretch d i) (stretch d j)
    have hxb : x ∈ (MeshCell.mk 0 (2^k)).boundary :=
      (gridPoint_mem_boundary 0 (Or.inl rfl) hi' hj').mpr hb'
    have hx : x ∉ (MeshCell.mk 0 (2^k)).sites \ (MeshCell.mk 0 (2^k)).boundary :=
      fun h => (Finset.mem_sdiff.mp h).2 hxb
    change w x = q i j
    rw [hw x hx]
    change q' (gridPoint 0 (stretch d i) (stretch d j)) = q i j
    rw [hq']
    simp [stretched,unstretch_stretch]
  · intro B hB hq e he'
    have hqb (b : EdgeIndex) (hb : b ∈ edgeBoundary (2^k)) :
        indexChord (fun i j => q' (gridPoint 0 i j)) b ≤ B := by
      unfold indexChord lineSpin
      simp only [hq']
      exact stretch_boundary_max hd q hB hq b (he.symm ▸ hb)
    have hwB' (b : EdgeIndex) (hb : b ∈ edgeSet (n+d)) :
        indexChord w' b ≤ C*B := by
      rw [hw'chord]
      apply hwB B hB (boundary_chord_of_index q' hN hqb)
      change gridEdge 0 b ∈ insideBonds (square 0 (2^k+1))
      rw [grid_edge_image 0 (Or.inl rfl),← he]
      exact Finset.mem_image.mpr ⟨b,hb,rfl⟩
    exact (pulled_chord_max hd w' (by positivity) hwB' e he').trans
      (by nlinarith [mul_nonneg hC.le hB])
  · intro j hj S
    have hj₀ : 1 ≤ j := by rcases hj with rfl | rfl <;> norm_num [p]
    have hj₁ : j ≤ 3 := by rcases hj with rfl | rfl <;> norm_num [p]
    have hj' : 0 < j := by linarith
    have hSj : 0 ≤ S := Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (indexChord_nonneg _ _) _)
    have hE : ∑ e ∈ edgeSet (n+d), indexChord w' e^j =
        ∑ e ∈ (MeshCell.mk 0 (2^k)).bonds, chord w e^j := by
      change _ = ∑ e ∈ insideBonds (square 0 (2^k+1)), chord w e^j
      rw [sum_grid_edges 0 (Or.inl rfl),← he]
      exact Finset.sum_congr rfl (fun e _ => by rw [hw'chord])
    have hb := hwJ j hj
    dsimp only at hb
    rw [hS j hj'] at hb
    have hle : ((2^k:ℕ):ℝ) ≤ 2*n := by exact_mod_cast hk2
    have hpow : ((2^k:ℕ):ℝ)^(1/j) ≤ 2*(n:ℝ)^(1/j) := by
      calc
        _ ≤ (2*(n:ℝ))^(1/j) := Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)
        _ = (2:ℝ)^(1/j)*(n:ℝ)^(1/j) := Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
            ((div_le_one₀ hj').mpr hj₀)
          rwa [Real.rpow_one] at hp
    have hmin : min (((2^k:ℕ):ℝ)*S) (((2^k:ℕ):ℝ)^(1/j)*S^(1-1/j)) ≤
        2*min ((n:ℝ)*S) ((n:ℝ)^(1/j)*S^(1-1/j)) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
      apply min_le_min
      · nlinarith [mul_le_mul_of_nonneg_right hle hSj]
      · have h := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hSj (1-1/j))
        linarith
    calc
      _ ≤ 4*∑ e ∈ edgeSet (n+d), indexChord w' e^j := pulled_power hd w' hj₀ hj₁
      _ ≤ 4*(C*min (((2^k:ℕ):ℝ)*S) (((2^k:ℕ):ℝ)^(1/j)*S^(1-1/j))) := by
        rw [hE]
        exact mul_le_mul_of_nonneg_left hb (by norm_num)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hmin (show 0 ≤ 4*C by positivity)
        linarith

end SigmaModel.ReplaceFilling
