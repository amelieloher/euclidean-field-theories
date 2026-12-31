module

public import SigmaModel.Proofs.Replace.Filling.Resampling
public import Mathlib.Analysis.MeanInequalities

/-! Simultaneous energy and chord estimates for interval resampling
(P2:L1381–1384). -/

@[expose] public section

open SigmaModel.Compact SigmaModel.Replace

namespace SigmaModel.ReplaceFilling

abbrev GridConfig := ℕ → ℕ → Sph 3

def lineSpin (q : GridConfig) (e : EdgeIndex) (i : ℕ) : Sph 3 :=
  if e.2.2 = 0 then q i e.2.1 else q e.2.1 i

noncomputable def indexChord (q : GridConfig) (e : EdgeIndex) : ℝ :=
  ‖(lineSpin q e e.1 : Amb 3) - lineSpin q e (e.1+1)‖

def stretched (q : GridConfig) (d : ℕ) : GridConfig :=
  fun i j => q (unstretch d i) (unstretch d j)

def pulled (q : GridConfig) (d : ℕ) : GridConfig :=
  fun i j => q (stretch d i) (stretch d j)

theorem indexChord_nonneg (q : GridConfig) (e : EdgeIndex) : 0 ≤ indexChord q e :=
  norm_nonneg _

theorem indexChord_grid {R : ℕ} (a : Site R R) (q : Config (Site R R) 3) (e : EdgeIndex) :
    indexChord (fun i j => q (gridPoint a i j)) e = chord q (gridEdge a e) := by
  rcases e with ⟨i,j,d⟩
  fin_cases d
  · change indexChord _ (i,j,0) = chord q (gridEdge a (i,j,0))
    rw [chord,grid_tip_h]
    rfl
  · change indexChord _ (i,j,1) = chord q (gridEdge a (i,j,1))
    rw [chord,grid_tip_v]
    rfl

theorem stretched_boundary_chord (q : GridConfig) (d : ℕ) (e : EdgeIndex) :
    indexChord (stretched q d) (boundaryIndex d e) = indexChord q e := by
  have h₁ := (unstretch_last d e.1).1
  have h₂ := (unstretch_last d e.1).2
  have hpos := (stretch_step d e.1).1
  have h₃ : stretch d (e.1+1)-1+1 = stretch d (e.1+1) := by omega
  unfold indexChord lineSpin stretched boundaryIndex
  simp only [h₁,h₃,h₂,unstretch_stretch]

theorem stretched_chord_zero (q : GridConfig) (d : ℕ) (e : EdgeIndex)
    (h : unstretch d (e.1+1) = unstretch d e.1) :
    indexChord (stretched q d) e = 0 := by
  unfold indexChord lineSpin stretched
  simp [h]

/-- Extra boundary samples have zero chord. All other chords coincide with
the original ones. -/
theorem stretch_boundary_max {d n : ℕ} (hd : d ≤ n) (q : GridConfig) {B : ℝ}
    (hB : 0 ≤ B) (hq : ∀ e ∈ edgeBoundary n, indexChord q e ≤ B) :
    ∀ e ∈ edgeBoundary (n+d), indexChord (stretched q d) e ≤ B := by
  intro e he
  rcases unstretch_step d e.1 with h | h
  · rw [stretched_chord_zero q d e h]; exact hB
  · obtain ⟨e',he',rfl⟩ := Finset.mem_image.mp (boundaryIndex_active hd he h)
    rw [stretched_boundary_chord]
    exact hq e' he'

theorem stretch_boundary_energy {d n : ℕ} (hd : d ≤ n) (q : GridConfig)
    {j : ℝ} (hj : 0 < j) :
    ∑ e ∈ edgeBoundary (n+d), indexChord (stretched q d) e^j =
      ∑ e ∈ edgeBoundary n, indexChord q e^j := by
  classical
  have hsub : (edgeBoundary n).image (boundaryIndex d) ⊆ edgeBoundary (n+d) := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    exact boundaryIndex_mem hd hi
  calc
    _ = ∑ e ∈ (edgeBoundary n).image (boundaryIndex d), indexChord (stretched q d) e^j := by
      symm
      apply Finset.sum_subset hsub
      intro e he hn
      have h := unstretch_step d e.1
      have hz : unstretch d (e.1+1) = unstretch d e.1 := h.resolve_right
        (fun h => hn (boundaryIndex_active hd he h))
      rw [stretched_chord_zero q d e hz,Real.zero_rpow hj.ne']
    _ = _ := by
      rw [Finset.sum_image (fun a _ b _ h => boundaryIndex_injective d h)]
      apply Finset.sum_congr rfl
      intro e _
      rw [stretched_boundary_chord]

private theorem path_sum (q : GridConfig) (d : ℕ) (e : EdgeIndex) :
    indexChord (pulled q d) e ≤ ∑ b ∈ pathIndex d e, indexChord q b := by
  let a := stretch d e.1
  let b := stretch d (e.1+1)
  let f (i : ℕ) := lineSpin q (0,stretch d e.2.1,e.2.2) i
  have h : a < b ∧ b ≤ a+2 := stretch_step d e.1
  have hstart : lineSpin (pulled q d) e e.1 = f a := by
    unfold lineSpin pulled f a
    rfl
  have htip : lineSpin (pulled q d) e (e.1+1) = f b := by
    unfold lineSpin pulled f b
    rfl
  rw [indexChord,hstart,htip]
  have hsum : ∑ b ∈ pathIndex d e, indexChord q b =
      ∑ i ∈ Finset.Ico a b, ‖(f i : Amb 3) - f (i+1)‖ := by
    unfold pathIndex
    rw [Finset.sum_image (fun i _ j _ hij => congrArg Prod.fst hij)]
    rfl
  rw [hsum]
  rcases (show b=a+1 ∨ b=a+2 by omega) with he | he
  · rw [he]
    have hIco : Finset.Ico a (a+1) = {a} := by
      ext i
      simp only [Finset.mem_Ico,Finset.mem_singleton]
      omega
    rw [hIco,Finset.sum_singleton]
  · rw [he]
    have hIco : Finset.Ico a (a+2) = {a,a+1} := by
      ext i
      simp only [Finset.mem_Ico,Finset.mem_insert,Finset.mem_singleton]
      omega
    rw [hIco,Finset.sum_insert (by simp),Finset.sum_singleton]
    simpa only [dist_eq_norm,Nat.add_assoc] using
      dist_triangle (f a : Amb 3) (f (a+1) : Amb 3) (f (a+2) : Amb 3)

theorem pulled_chord_max {d n : ℕ} (hd : d ≤ n) (q : GridConfig)
    {B : ℝ} (hB : 0 ≤ B) (hq : ∀ e ∈ edgeSet (n+d), indexChord q e ≤ B) :
    ∀ e ∈ edgeSet n, indexChord (pulled q d) e ≤ 2*B := by
  intro e he
  calc
    _ ≤ ∑ b ∈ pathIndex d e,indexChord q b := path_sum q d e
    _ ≤ ∑ _b ∈ pathIndex d e, B :=
      Finset.sum_le_sum (fun b hb => hq b (pathIndex_subset hd he hb))
    _ = ((pathIndex d e).card:ℝ)*B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast pathIndex_card d e) hB

theorem pulled_power {d n : ℕ} (hd : d ≤ n) (q : GridConfig)
    {j : ℝ} (hj : 1 ≤ j) (hj' : j ≤ 3) :
    ∑ e ∈ edgeSet n, indexChord (pulled q d) e^j ≤
      4*∑ e ∈ edgeSet (n+d), indexChord q e^j := by
  have hc (e : EdgeIndex) : ((pathIndex d e).card:ℝ)^(j-1) ≤ 4 := by
    have hcard : ((pathIndex d e).card:ℝ) ≤ 2 := by exact_mod_cast pathIndex_card d e
    have h := Real.rpow_le_rpow (Nat.cast_nonneg (α := ℝ) _) hcard
      (show 0 ≤ j-1 by linarith)
    refine h.trans ?_
    have h' := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show j-1 ≤ 2 by linarith)
    rw [Real.rpow_two] at h'
    norm_num at h'
    exact h'
  have hcost (e : EdgeIndex) : indexChord (pulled q d) e^j ≤
      4*∑ b ∈ pathIndex d e, indexChord q b^j := by
    calc
      _ ≤ (∑ b ∈ pathIndex d e, indexChord q b)^j :=
        Real.rpow_le_rpow (indexChord_nonneg _ _) (path_sum q d e) (by linarith)
      _ ≤ ((pathIndex d e).card:ℝ)^(j-1)*∑ b ∈ pathIndex d e, indexChord q b^j :=
        Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg _ hj (fun _ _ => indexChord_nonneg _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hc e) (Finset.sum_nonneg
        (fun _ _ => Real.rpow_nonneg (indexChord_nonneg _ _) _))
  calc
    _ ≤ ∑ e ∈ edgeSet n, 4*∑ b ∈ pathIndex d e, indexChord q b^j :=
      Finset.sum_le_sum (fun e _ => hcost e)
    _ = 4*∑ b ∈ (edgeSet n).biUnion (pathIndex d), indexChord q b^j := by
      rw [Finset.mul_sum,Finset.sum_biUnion (fun i _ j _ hij => pathIndex_disjoint d hij)]
      simp only [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (by
      intro e he
      obtain ⟨i,hi,he'⟩ := Finset.mem_biUnion.mp he
      exact pathIndex_subset hd hi he') (fun _ _ _ => Real.rpow_nonneg (indexChord_nonneg _ _) _))
      (by norm_num)

end SigmaModel.ReplaceFilling
