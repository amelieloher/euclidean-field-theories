module

public import SigmaModel.Proofs.Obs.EdgeMap.Paths
public import SigmaModel.Proofs.Obs.EdgeMap.Support
public import SigmaModel.Proofs.Lift.FlatCost.PolySupport
public import SigmaModel.Proofs.Obs.TorusStep.Grid
public import SigmaModel.Proofs.Obs.Grid.IndexSpread

/-! Uniform estimates of the preliminary path map (L956–L959, L6736–L6738). -/

public section

open scoped Matrix

namespace SigmaModel.ObsEdgeMap

/-- Each path component uses at most its coordinate length many samples. -/
theorem pathFlow_abs_le (d : Lattice) (w : Lattice → ℝ) {M : ℝ}
    (hM : ∀ x, |w x| ≤ M) (x : Lattice) (i : Fin 2) :
    |pathFlow d w (x,i)| ≤ ((d i).natAbs : ℝ) * M := by
  by_cases h : i = 0
  · subst i
    exact @segment_abs_le w M hM (d 0) 0 x
  · have hi : i = 1 := by omega
    subst i
    simp only [pathFlow, Fin.zero_ne_one.symm, ite_false]
    apply segment_abs_le w hM

/-- The fine differences of the preliminary map are differences of the sampled bump. -/
theorem preMap_diff (g : StepGrid) (ds : List (Fin 2)) (x : Lattice)
    (i : Fin 2) (f : EdgeOf Lattice) :
    latticeDiff ds (fun z => preMap g (z,i) f) x =
      pathFlow (g.mat *ᵥ unitStep f.2) (latticeDiff ds g.weight)
        (x - g.mat *ᵥ f.1, i) := by
  simpa only [preMap, sub_eq_add_neg] using
    pathFlow_latticeDiff ds (g.mat *ᵥ unitStep f.2) g.weight x (-(g.mat *ᵥ f.1)) i

/-- The size of a coarse unit step in any fine coordinate is at most the side. -/
theorem step_coord_length {g : StepGrid} (hg : g.IsLawful) (i j : Fin 2) :
    ((g.mat *ᵥ unitStep j) i).natAbs ≤ g.side := by
  have h := ObsTorus.coord_abs_le (g.mat *ᵥ unitStep j) i
  rw [ObsTorus.norm_mat hg] at h
  have hj : euclNorm (unitStep j) = 1 := by
    fin_cases j <;> simp [euclNorm, unitStep]
  rw [hj, mul_one] at h
  have h' : (((g.mat *ᵥ unitStep j) i).natAbs : ℝ) ≤ (g.side : ℝ) := by
    simpa only [Nat.cast_natAbs, Int.cast_abs] using h
  exact_mod_cast h'

/-- Each fine difference gains one inverse side on the map of edges. -/
theorem preMap_pointwise {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    (ds : List (Fin 2)) (x : Lattice) (i : Fin 2) (f : EdgeOf Lattice) :
    |latticeDiff ds (fun z => preMap g (z,i) f) x| ≤
      A (ds.length + 2) / (g.side : ℝ) ^ (ds.length + 1) := by
  rw [preMap_diff]
  have hs : (0 : ℝ) < g.side := by exact_mod_cast hg.lawful.side_pos
  have hw := grid_weight_difference_pointwise hg ds
  have hM : 0 ≤ A (ds.length + 2) / (g.side : ℝ) ^ (ds.length + 2) :=
    (abs_nonneg _).trans (hw 0)
  have h := pathFlow_abs_le (g.mat *ᵥ unitStep f.2) (latticeDiff ds g.weight) hw
    (x - g.mat *ᵥ f.1) i
  refine h.trans ?_
  calc
    _ ≤ (g.side : ℝ) * (A (ds.length + 2) / (g.side : ℝ) ^ (ds.length + 2)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast step_coord_length hg.lawful i f.2) hM
    _ = _ := by
      rw [show ds.length + 2 = (ds.length + 1) + 1 by omega, pow_succ]
      field_simp

private theorem abs_single_le (i j : Fin 2) (n : ℤ) :
    |(Pi.single i n : Lattice) j| ≤ |n| := by
  by_cases h : j = i
  · subst j; simp
  · simp [Pi.single_eq_of_ne h]

/-- A segment enlarges the coordinate support by at most its length. -/
theorem segment_outside (n : ℤ) (i j : Fin 2) (w : Lattice → ℝ)
    (R : ℤ) (hw : ∀ x, R < |x j| → w x = 0) (x : Lattice)
    (hx : R + (n.natAbs : ℤ) < |x j|) : segment n i w x = 0 := by
  by_cases hn : 0 ≤ n
  · rw [segment, ite_eq_left hn]
    apply Finset.sum_eq_zero
    intro k hk
    apply hw
    have ht := abs_sub_le (x j) (x j - (Pi.single i (k : ℤ) : Lattice) j) 0
    simp only [sub_zero, sub_sub_cancel] at ht
    have hle := abs_single_le i j (k : ℤ)
    rw [abs_of_nonneg (by positivity : 0 ≤ (k : ℤ))] at hle
    have hk' := Finset.mem_range.mp hk
    rw [Pi.sub_apply]
    omega
  · rw [segment, ite_eq_right hn, neg_eq_zero]
    apply Finset.sum_eq_zero
    intro k hk
    apply hw
    have ht := abs_sub_le (x j) (x j + (Pi.single i ((k : ℤ) + 1) : Lattice) j) 0
    simp only [sub_zero, sub_add_cancel_left, abs_neg] at ht
    have hle := abs_single_le i j ((k : ℤ) + 1)
    rw [abs_of_nonneg (by positivity : 0 ≤ ((k : ℤ) + 1))] at hle
    have hk' := Finset.mem_range.mp hk
    rw [Pi.add_apply]
    omega

/-- The two segments enlarge a coordinate support by at most their total length. -/
theorem pathFlow_outside (d : Lattice) (w : Lattice → ℝ) (R : ℤ) (j : Fin 2)
    (hw : ∀ x, R < |x j| → w x = 0) (x : Lattice) (i : Fin 2)
    (hx : R + (d 0).natAbs + (d 1).natAbs < |x j|) :
    pathFlow d w (x,i) = 0 := by
  by_cases h : i = 0
  · rw [pathFlow, ite_eq_left h]
    exact segment_outside (d 0) 0 j w R hw x (by omega)
  · rw [pathFlow, ite_eq_right h]
    apply segment_outside (d 1) 1 j w R hw
    have ht := abs_sub_le (x j) (x j - (Pi.single 0 (d 0) : Lattice) j) 0
    simp only [sub_zero, sub_sub_cancel] at ht
    have hh := abs_single_le 0 j (d 0)
    change R + ((d 1).natAbs : ℤ) < |x j - (Pi.single 0 (d 0) : Lattice) j|
    rw [Int.natCast_natAbs, Int.natCast_natAbs] at hx
    rw [Int.natCast_natAbs]
    linarith

/-- The support of a preliminary map difference is within a fixed number of fine
block sides of the receiving block. -/
theorem preMap_outside {g : StepGrid} (hg : g.IsLawful) (ds : List (Fin 2))
    (x : Lattice) (i j : Fin 2) (f : EdgeOf Lattice)
    (hx : 4 * (g.side : ℤ) + ds.length < |(x - g.mat *ᵥ f.1) j|) :
    latticeDiff ds (fun z => preMap g (z,i) f) x = 0 := by
  rw [preMap_diff]
  refine pathFlow_outside (g.mat *ᵥ unitStep f.2) (latticeDiff ds g.weight)
    (2 * (g.side : ℤ) + ds.length) j (fun y hy => weightDiff_outside hg ds y j hy)
    (x - g.mat *ᵥ f.1) i ?_
  have h₀ := step_coord_length hg 0 f.2
  have h₁ := step_coord_length hg 1 f.2
  omega

/-- Nonzero entries of the first three preliminary differences lie at bounded scaled
distance from their coarse base. -/
theorem preMap_dist_le {g : StepGrid} (hg : g.IsLawful) (ds : List (Fin 2))
    (hds : ds.length ≤ 2) (x : Lattice) (i : Fin 2) (f : EdgeOf Lattice)
    (h : latticeDiff ds (fun z => preMap g (z,i) f) x ≠ 0) :
    g.centreDist x f.1 ≤ 13 * g.side := by
  let z := x - g.mat *ᵥ f.1
  have hb (j : Fin 2) : |z j| ≤ 6 * (g.side : ℤ) := by
    have hh : |z j| ≤ 4 * (g.side : ℤ) + ds.length :=
      le_of_not_gt fun ht => h (preMap_outside hg ds x i j f ht)
    have hs := hg.side_pos
    omega
  have hb' (j : Fin 2) : |(z j : ℝ)| ≤ 6 * (g.side : ℝ) := by
    exact_mod_cast hb j
  have hn : euclNorm z ≤ 12 * g.side := by
    rw [euclNorm, Real.sqrt_le_iff]
    constructor
    · positivity
    · have h0 := pow_le_pow_left₀ (abs_nonneg _) (hb' 0) 2
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hb' 1) 2
      rw [sq_abs] at h0 h1
      nlinarith
  have hc := (IndexSpread.proof g hg 0 0).2.1
  rw [hg.origin] at hc
  have hd := LiftFlat.centreDist_add_le g 0 z 0
  rw [zero_add] at hd
  have he := LiftFlat.centreDist_shift g z 0 f.1
  simp only [z, sub_add_cancel, zero_add] at he
  rw [he]
  linarith

/-- Uniform exponential entry estimates through two fine differences. -/
theorem preMap_exp_bound {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    {a : ℝ} (ha : 0 ≤ a) (ds : List (Fin 2)) (hds : ds.length ≤ 2)
    (x : Lattice) (i : Fin 2) (f : EdgeOf Lattice) :
    |latticeDiff ds (fun z => preMap g (z,i) f) x| ≤
      (Real.exp (13 * a) * max 1 (A (ds.length + 2))) / (g.side : ℝ) ^ (ds.length + 1) *
        Real.exp (-a * (g.centreDist x f.1 / g.side)) := by
  have hs : (0 : ℝ) < g.side := by exact_mod_cast hg.lawful.side_pos
  by_cases hz : latticeDiff ds (fun z => preMap g (z,i) f) x = 0
  · rw [hz, abs_zero]; positivity
  have hc := preMap_dist_le hg.lawful ds hds x i f hz
  have hd : g.centreDist x f.1 / g.side ≤ 13 := (div_le_iff₀ hs).mpr hc
  have he : 1 ≤ Real.exp (13 * a) * Real.exp (-a * (g.centreDist x f.1 / g.side)) := by
    rw [← Real.exp_add, Real.one_le_exp_iff]
    nlinarith only [mul_le_mul_of_nonneg_left hd ha]
  calc
    _ ≤ A (ds.length + 2) / (g.side : ℝ) ^ (ds.length + 1) := preMap_pointwise hg ds x i f
    _ ≤ max 1 (A (ds.length + 2)) / (g.side : ℝ) ^ (ds.length + 1) :=
      div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
    _ ≤ (max 1 (A (ds.length + 2)) / (g.side : ℝ) ^ (ds.length + 1)) *
        (Real.exp (13 * a) * Real.exp (-a * (g.centreDist x f.1 / g.side))) :=
      le_mul_of_one_le_right (by positivity) he
    _ = _ := by ring

end SigmaModel.ObsEdgeMap
