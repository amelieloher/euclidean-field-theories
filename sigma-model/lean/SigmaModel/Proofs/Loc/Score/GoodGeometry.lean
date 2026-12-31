module

public import SigmaModel.Statements.Loc.ChordScore
public import SigmaModel.Proofs.Obs.Loads.Distance
public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
public import SigmaModel.Proofs.Obs.Energy.BlockSites
import SigmaModel.Proofs.Obs.Grid.OrdinaryWeight

/-! Short chords and positive charts for the good event of `LocChordScore`, L3044. -/

public section

namespace SigmaModel.LocScore

open Bg ObsLoads PathGeometry

variable {G : Type} [AddCommGroup G]

open Classical in
/-- Cardinality of a quotient graph ball, uniformly in the period. -/
theorem graphBallSize [Fintype G] (T : Periods G) (x : G) (r : ℕ) :
    (Finset.univ.filter fun y => T.graphDist x y ≤ r).card ≤ (2 * r + 1) ^ 2 := by
  let I := Finset.Icc (-(r : ℤ)) r
  have hsub : (Finset.univ.filter fun y => T.graphDist x y ≤ r) ⊆
      (I ×ˢ I).image (fun p => x + T.proj ![p.1, p.2]) := by
    intro y hy
    obtain ⟨z, hz, hn⟩ := graphDist_witness T x y
    have hd : (z 0).natAbs + (z 1).natAbs ≤ r := hn.trans_le (Finset.mem_filter.mp hy).2
    refine Finset.mem_image.mpr ⟨(z 0, z 1), ?_, ?_⟩
    · simp only [I, Finset.mem_product, Finset.mem_Icc]
      omega
    · have he : (![z 0, z 1] : Lattice) = z := by
        funext j
        fin_cases j <;> rfl
      rw [he, hz]
      abel
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  have hI : I.card = 2 * r + 1 := by
    dsimp only [I]
    rw [Int.card_Icc]
    omega
  rw [Finset.card_product, hI, sq]

private theorem graphDist_step (T : Periods G) (x : G) (μ : Fin 2) :
    T.graphDist x (x + T.step μ) ≤ 1 := by
  rw [← stepNorm_unit μ]
  exact graphDist_le T (by simp [Periods.step])

private theorem graphDist_signedStep (T : Periods G) (u : Fin 2 × Bool) (x : G) :
    T.graphDist x (x + T.proj (signedStep u)) ≤ 1 := by
  obtain ⟨μ, b⟩ := u
  cases b
  · have h : x + T.proj (signedStep (μ, false)) = x - T.step μ := by
      simp [signedStep, Periods.step, latticeStep, unitStep, sub_eq_add_neg]
    rw [h, graphDist_symm]
    simpa only [sub_add_cancel] using graphDist_step T (x - T.step μ) μ
  · have h : x + T.proj (signedStep (μ, true)) = x + T.step μ := by
      simp [signedStep, Periods.step, latticeStep, unitStep]
    rw [h]
    exact graphDist_step T x μ

private theorem shortChord_step {n : ℕ} (T : Periods G) (q : Config G n)
    {o x : G} {r : ℕ} {u : ℝ} (h : ∀ e : EdgeOf G, T.graphDist o e.1 ≤ r →
      ‖T.diff q e‖ ≤ u) (s : Fin 2 × Bool)
    (hx : T.graphDist o x ≤ r) (hy : T.graphDist o (x + T.proj (signedStep s)) ≤ r) :
    ‖(q (x + T.proj (signedStep s)) : Amb n) - q x‖ ≤ u := by
  obtain ⟨μ, b⟩ := s
  cases b
  · have he : x + T.proj (signedStep (μ, false)) = x - T.step μ := by
      simp [signedStep, Periods.step, latticeStep, unitStep, sub_eq_add_neg]
    rw [he] at hy ⊢
    have hb := h (x - T.step μ, μ) hy
    simpa only [Periods.diff, Periods.tip, sub_add_cancel, norm_sub_rev] using hb
  · have he : x + T.proj (signedStep (μ, true)) = x + T.step μ := by
      simp [signedStep, Periods.step, latticeStep, unitStep]
    rw [he]
    exact h (x, μ) hx

/-- Under local short-bond bounds the chord is bounded by the distance times the bond bound. -/
theorem chord_of_shortBonds {n : ℕ} (T : Periods G) (q : Config G n)
    {o x y : G} {r : ℕ} {u : ℝ}
    (h : ∀ e : EdgeOf G, T.graphDist o e.1 ≤ r → ‖T.diff q e‖ ≤ u)
    (hr : T.graphDist o x + T.graphDist x y ≤ r) :
    ‖(q y : Amb n) - q x‖ ≤ (T.graphDist x y : ℝ) * u := by
  obtain ⟨z, hz, hl⟩ := graphDist_witness T x y
  let p := coordinatePath z
  have hp : p.length = T.graphDist x y := (length_coordinatePath z).trans hl
  let v (j : ℕ) := x + T.proj (pathOffset z j)
  have hv₀ : v 0 = x := by simp [v, offset_zero]
  have hv₁ : v p.length = y := by simp [v, p, offset_end, hz]
  have hs (j : Fin p.length) : v (j.val + 1) = v j + T.proj (signedStep (p.get j)) := by
    simp only [v, p, offset_succ z j, map_add, add_assoc]
  have hg (j : ℕ) (hj : j ≤ p.length) : T.graphDist o (v j) ≤ T.graphDist o x + j := by
    induction j with
    | zero => rw [hv₀, add_zero]
    | succ j ih =>
      have h := graphDist_triangle T o (v j) (v (j+1))
      have hh : T.graphDist (v j) (v (j+1)) ≤ 1 := by
        rw [hs ⟨j, hj⟩]
        exact graphDist_signedStep T _ _
      omega
  have hl' (j : ℕ) (hj : j ≤ p.length) : ‖(q (v j) : Amb n) - q x‖ ≤ j * u := by
    induction j with
    | zero => simp [hv₀]
    | succ j ih =>
      have hj' : j ≤ p.length := by omega
      have h' : ‖(q (v (j + 1)) : Amb n) - q (v j)‖ ≤ u := by
        have h₁ : T.graphDist o (v j) ≤ r := (hg j hj').trans (by omega)
        have h₂ : T.graphDist o (v (j + 1)) ≤ r := (hg _ hj).trans (by omega)
        rw [hs ⟨j, hj⟩] at h₂ ⊢
        exact shortChord_step T q h _ h₁ h₂
      calc
        _ ≤ ‖(q (v (j+1)) : Amb n) - q (v j)‖ + ‖(q (v j) : Amb n) - q x‖ :=
          by
            rw [show (q (v (j+1)) : Amb n) - q x =
              ((q (v (j+1)) : Amb n) - q (v j)) + ((q (v j) : Amb n) - q x) by abel]
            exact norm_add_le _ _
        _ ≤ _ := by push_cast; linarith [ih hj']
  have hfinal := hl' p.length le_rfl
  rw [hv₁, hp] at hfinal
  exact hfinal

section Blocks

open scoped Matrix

variable {H : Type} [AddCommGroup H]

theorem blockOffset_exists (T : Periods G) (U : Periods H) {g : StepGrid} (hg : g.IsLawful)
    (hT : T.IsCoarse g U) (j : G) :
    ∃ k ∈ g.block, T.siteOf g U (T.blockOf g U j) k = j := by
  let i := g.index (T.lift j)
  let k := T.lift j - g.mat *ᵥ i
  refine ⟨k, ObsEnergy.offset_mem hg _, ?_⟩
  let Y := T.blockOf g U j
  have hp : U.proj (U.lift Y - i) = 0 := by
    rw [map_sub, U.proj_lift]
    change U.proj i - U.proj i = 0
    exact sub_self _
  have hh := (hT _).mpr ⟨_, hp, rfl⟩
  rw [Matrix.mulVec_sub] at hh
  change T.proj (g.mat *ᵥ U.lift Y + k) = j
  rw [show g.mat *ᵥ U.lift Y + k = T.lift j + (g.mat *ᵥ U.lift Y - g.mat *ᵥ i) by
    dsimp [k]; abel, map_add, T.proj_lift, hh, add_zero]

theorem blockSite_near (T : Periods G) (U : Periods H) (φ : ℝ → ℝ) {L : ℕ}
    {A : ℕ → ℝ} (hg : (ordinaryGrid φ L).IsRegular A)
    (hT : T.IsCoarse (ordinaryGrid φ L) U) (j : G)
    {k : Lattice} (hk : k ∈ (ordinaryGrid φ L).block) :
    T.graphDist j (T.siteOf (ordinaryGrid φ L) U (T.blockOf (ordinaryGrid φ L) U j) k)
      ≤ 2 * L := by
  let g := ordinaryGrid φ L
  obtain ⟨k', hk', hj⟩ := blockOffset_exists T U hg.lawful hT j
  have h : T.proj (k - k') = T.siteOf g U (T.blockOf g U j) k - j := by
    let z := g.mat *ᵥ U.lift (T.blockOf g U j)
    have he (v : Lattice) : T.siteOf g U (T.blockOf g U j) v = T.proj z + T.proj v :=
      map_add T.proj z v
    have hj' := (he k').symm.trans hj
    rw [map_sub, he, ← hj']
    abel
  refine (graphDist_le T h).trans ?_
  have h₀ := (ObsGrid.ordinary_mem_block φ hg.lawful.side_pos k).mp hk
  have h₁ := (ObsGrid.ordinary_mem_block φ hg.lawful.side_pos k').mp hk'
  have a₀ := h₀ 0
  have a₁ := h₀ 1
  have b₀ := h₁ 0
  have b₁ := h₁ 1
  change (0 ≤ k 0 ∧ k 0 < (L : ℤ)) at a₀
  change (0 ≤ k 1 ∧ k 1 < (L : ℤ)) at a₁
  change (0 ≤ k' 0 ∧ k' 0 < (L : ℤ)) at b₀
  change (0 ≤ k' 1 ∧ k' 1 < (L : ℤ)) at b₁
  simp only [stepNorm, Pi.sub_apply]
  omega

theorem blockMean_distance_bound {n : ℕ} (g : StepGrid) {A : ℕ → ℝ} (hg : g.IsRegular A)
    (f : Lattice → Amb n) (q : Amb n) {D : ℝ}
    (h : ∀ k ∈ g.block, ‖f k - q‖ ≤ D) : ‖g.mean f - q‖ ≤ D := by
  have hsum : (∑ k ∈ g.block, g.weight k) = 1 := by
    simpa only [Finset.sum_coe_sort] using ObsEnergy.grid_weight_sum hg
  have he : g.mean f - q = ∑ k ∈ g.block, g.weight k • (f k - q) := by
    simp only [StepGrid.mean, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      hsum, one_smul]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ g.block, g.weight k * D := by
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_smul, Real.norm_of_nonneg (ObsEnergy.grid_weight_nonneg hg k)]
      exact mul_le_mul_of_nonneg_left (h k hk) (ObsEnergy.grid_weight_nonneg hg k)
    _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

end Blocks

end SigmaModel.LocScore
