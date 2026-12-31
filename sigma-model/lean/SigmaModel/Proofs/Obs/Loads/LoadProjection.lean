module

public import SigmaModel.Statements.Obs.Loads
import SigmaModel.Proofs.Obs.Grid.IndexSpread
import SigmaModel.Proofs.Obs.Loads.Cover
import SigmaModel.Proofs.Obs.Loads.LoadSize

/-!
# LoadProjection (L1056–L1061)

Sample the fine walk at intervals of `ℓ M'`. The projected centres take steps of
order `M'`, and their widened balls cover the output. Period compatibility makes
the block of a projected site independent of the lift.
-/

public section

open scoped Matrix

namespace SigmaModel

open ObsLoads

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  {T : Periods G} {T' : Periods G'} {g : StepGrid}

private theorem blockOf_proj (hg : g.IsLawful) (hT : Periods.IsCoarse g T T') (x : Lattice) :
    T.blockOf g T' (T.proj x) = T'.proj (g.index x) := by
  have hp : T.proj (x - T.lift (T.proj x)) = 0 := by
    rw [map_sub, T.proj_lift, sub_self]
  obtain ⟨Y, hY, he⟩ := (hT _).mp hp
  have hx : T.lift (T.proj x) + g.mat *ᵥ Y = x := by rw [← he]; abel
  unfold Periods.blockOf
  have hi := hg.index_add (T.lift (T.proj x)) Y
  rw [hx] at hi
  rw [hi, map_add, hY, add_zero]

private theorem block_dist_le (hg : g.IsLawful) (hT : Periods.IsCoarse g T T') (x y : G) :
    (T'.graphDist (T.blockOf g T' x) (T.blockOf g T' y) : ℝ) ≤
      4 * (1 + (T.graphDist x y : ℝ) / g.side) := by
  obtain ⟨z, hz, hn⟩ := graphDist_witness T x y
  let u := T.lift x
  have hu : T.proj u = x := T.proj_lift x
  have hv : T.proj (u + z) = y := by rw [map_add, hu, hz]; abel
  have hd := graphDist_le T' (z := g.index (u + z) - g.index u) (by rw [map_sub])
  have hd' : (T'.graphDist (T'.proj (g.index u)) (T'.proj (g.index (u + z))) : ℝ) ≤
      stepNorm (g.index (u + z) - g.index u) := by exact_mod_cast hd
  rw [← blockOf_proj hg hT u, ← blockOf_proj hg hT (u + z), hu, hv] at hd'
  have hi := (IndexSpread.proof g hg (u + z) u).1
  rw [show u + z - u = z by abel] at hi
  exact hd'.trans (hi.trans (by gcongr; simpa only [hn] using euclNorm_le_stepNorm z))

private theorem projected_radius (hg : g.IsLawful) (hT : Periods.IsCoarse g T T')
    {M' : ℕ} (hM' : 1 ≤ M') {x y : G} (hxy : T.graphDist x y ≤ 3 * (g.side * M')) :
    T'.graphDist (T.blockOf g T' x) (T.blockOf g T' y) ≤ 16 * M' := by
  have hs : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  have hM : (1 : ℝ) ≤ M' := by exact_mod_cast hM'
  have hd : (T.graphDist x y : ℝ) ≤ 3 * (g.side * (M' : ℝ)) := by exact_mod_cast hxy
  have hdiv : (T.graphDist x y : ℝ) / g.side ≤ 3 * (M' : ℝ) := by
    apply (div_le_iff₀ hs).mpr
    calc
      _ ≤ 3 * (g.side * (M' : ℝ)) := hd
      _ = _ := by ring
  have hb := block_dist_le hg hT x y
  exact_mod_cast (show (T'.graphDist (T.blockOf g T' x) (T.blockOf g T' y) : ℝ) ≤ 16 * M'
    by linarith)

private theorem chunk_count {ℓ M M' h : ℕ} (hℓ : 0 < ℓ) (hM' : 1 ≤ M')
    (hM : M ≤ 2 * M') :
    ((M * h / (ℓ * M') : ℕ) : ℝ) ≤ 2 * (h : ℝ) / ℓ := by
  let N := M * h / (ℓ * M')
  have hN : ℓ * M' * N ≤ M * h := by
    change ℓ * M' * (M * h / (ℓ * M')) ≤ M * h
    rw [Nat.mul_comm (ℓ * M')]
    exact Nat.div_mul_le_self _ _
  have hb : (ℓ : ℝ) * M' * N ≤ 2 * (M' : ℝ) * h := by
    exact_mod_cast (hN.trans (Nat.mul_le_mul_right h hM))
  have hp : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hp' : (0 : ℝ) < M' := by exact_mod_cast hM'
  change (N : ℝ) ≤ _
  apply (le_div_iff₀ hp).mpr
  apply le_of_mul_le_mul_left _ hp'
  convert hb using 1 <;> ring

theorem LoadProjection.proof : LoadProjection.Stmt := by
  intro K
  let A := meshCost (K + 16) + (K + 16) + 1
  refine ⟨2 * (A : ℝ), by dsimp [A]; positivity, ?_⟩
  intro g G G' _ _ T T' M M' P P' hg hT hM hM' hMM' hP'
  obtain ⟨_, c, hc, hP⟩ := load_eligible (T := T) hM P
  let d := g.side * M'
  let N := M * T.load M P / d
  let f i := T.blockOf g T' (c (d * i))
  have hd : 0 < d := Nat.mul_pos hg.side_pos hM'
  have hMle : M ≤ 2 * d := hMM'.trans (Nat.mul_le_mul_left 2 (by
    have hside : 1 ≤ g.side := hg.side_pos
    simpa only [one_mul] using Nat.mul_le_mul_right M' hside))
  have hstep (i : ℕ) : T'.graphDist (f i) (f (i + 1)) ≤ (K + 16) * M' := by
    have h := graphDist_along T hc (d * i) d
    simp only [one_mul, ← Nat.mul_succ] at h
    exact (projected_radius hg hT hM' (h.trans (by omega))).trans (by gcongr; omega)
  have hcov (Y : G') (hY : Y ∈ P') : ∃ j ≤ N, T'.graphDist (f j) Y ≤ (K + 16) * M' := by
    obtain ⟨x, hx, hxy⟩ := hP' Y hY
    obtain ⟨i, hi, hix⟩ := hP x hx
    refine ⟨i / d, Nat.div_le_div_right hi, ?_⟩
    have hs := sample_near hc hd i
    have ht := graphDist_triangle T (c (d * (i / d))) (c i) x
    rw [graphDist_symm T (c i) x] at ht
    have hb := projected_radius hg hT hM' (show T.graphDist (c (d * (i / d))) x ≤ 3 * d by omega)
    have ht' := graphDist_triangle T' (f (i / d)) (T.blockOf g T' x) Y
    rw [Nat.add_mul]
    change T'.graphDist (f (i / d)) (T.blockOf g T' x) ≤ 16 * M' at hb
    exact ht'.trans (by omega)
  have hload := load_le_of_centres T' (K + 16) M' hM' P' f N hstep hcov
  have hN : (N : ℝ) ≤ 2 * (T.load M P : ℝ) / g.side := chunk_count hg.side_pos hM' hMM'
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  calc
    (T'.load M' P' : ℝ) ≤ (A : ℝ) * ((N : ℝ) + 1) := by exact_mod_cast hload
    _ ≤ (A : ℝ) * (2 * (T.load M P : ℝ) / g.side + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add hN le_rfl) hA
    _ ≤ _ := by
      have he : 2 * (A : ℝ) * (1 + (T.load M P : ℝ) / g.side) =
          (A : ℝ) * (2 * (T.load M P : ℝ) / g.side + 1) + A := by ring
      rw [he]
      exact le_add_of_nonneg_right hA

end SigmaModel
