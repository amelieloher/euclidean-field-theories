module

public import SigmaModel.Proofs.Compact.LocalCentres.Patches
public import SigmaModel.Proofs.Compact.LocalCentres.Retraction

/-!
# Fixed patch of coarse sites (P2:L1080–1082)

The patch is labelled by the centred residues of a torus of side 2j+1.
Its short-bond condition includes only edges in the square.
-/

public section

open SigmaModel.Compact SigmaModel.Bg SigmaModel.Bg.PathGeometry
open Set

namespace SigmaModel.CompactLocalCentres

abbrev Patch (j : ℕ) := Site (2 * j + 1) (2 * j + 1)

instance patchSideNeZero (j : ℕ) : NeZero (2 * j + 1) := ⟨by omega⟩

@[expose] def patchChart {j n : ℕ} (τ : ℝ) : Set (Config (Patch j) n) :=
  {q | ∀ p p' : Patch j, stepNorm (centeredSite p' - centeredSite p) ≤ 1 →
    ‖(q p : Amb n) - q p'‖ < τ}

@[expose] def patchClosedChart {j n : ℕ} (τ : ℝ) : Set (Config (Patch j) n) :=
  {q | ∀ p p' : Patch j, stepNorm (centeredSite p' - centeredSite p) ≤ 1 →
    ‖(q p : Amb n) - q p'‖ ≤ τ}

theorem patchClosedChart_subset {j n : ℕ} {τ τ' : ℝ} (h : τ < τ') :
    patchClosedChart (j := j) (n := n) τ ⊆ patchChart τ' :=
  fun _ hq p p' hpp => (hq p p' hpp).trans_lt h

theorem isOpen_patchChart {j n : ℕ} (τ : ℝ) :
    IsOpen (patchChart (j := j) (n := n) τ) := by
  have heq : patchChart (j := j) (n := n) τ =
      ⋂ p : Patch j, ⋂ p' : Patch j,
        if stepNorm (centeredSite p' - centeredSite p) ≤ 1 then
          {q | ‖(q p : Amb n) - q p'‖ < τ} else Set.univ := by
    ext q
    simp only [patchChart, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h p p'
      split_ifs with hpp
      · exact h p p' hpp
      · trivial
    · intro h p p' hpp
      simpa [hpp] using h p p'
  rw [heq]
  refine isOpen_iInter_of_finite fun p => isOpen_iInter_of_finite fun p' => ?_
  split_ifs
  · exact isOpen_lt (by fun_prop) continuous_const
  · exact isOpen_univ

theorem isCompact_patchClosedChart {j n : ℕ} (τ : ℝ) :
    IsCompact (patchClosedChart (j := j) (n := n) τ) := by
  have heq : patchClosedChart (j := j) (n := n) τ =
      ⋂ p : Patch j, ⋂ p' : Patch j,
        if stepNorm (centeredSite p' - centeredSite p) ≤ 1 then
          {q | ‖(q p : Amb n) - q p'‖ ≤ τ} else Set.univ := by
    ext q
    simp only [patchClosedChart, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h p p'
      split_ifs with hpp
      · exact h p p' hpp
      · trivial
    · intro h p p' hpp
      simpa [hpp] using h p p'
  rw [heq]
  apply IsClosed.isCompact
  refine isClosed_iInter fun p => isClosed_iInter fun p' => ?_
  split_ifs
  · exact isClosed_le (by fun_prop) continuous_const
  · exact isClosed_univ

theorem patch_coord_bound {j : ℕ} (p : Patch j) (i : Fin 2) :
    (centeredSite p i).natAbs ≤ j := by
  fin_cases i
  · have h := ZMod.natAbs_valMinAbs_le p.1
    simp [centeredSite]
    omega
  · have h := ZMod.natAbs_valMinAbs_le p.2
    simp [centeredSite]
    omega

theorem patch_radius_bound {j : ℕ} (p : Patch j) : siteDist 0 p ≤ 2 * j := by
  rw [dist_centered]
  simp only [sub_zero]
  have h₀ := patch_coord_bound p 0
  have h₁ := patch_coord_bound p 1
  omega

variable {R : ℕ} [NeZero R]

@[expose] def patchEmbed (o : Site R R) {j : ℕ} (p : Patch j) : Site R R :=
  o + reduceSite R R (centeredSite p)

@[expose] def patchProject (o y : Site R R) (j : ℕ) : Patch j :=
  reduceSite (2 * j + 1) (2 * j + 1) (centeredSite (y - o))

omit [NeZero R] in
theorem centered_patchEmbed {j : ℕ} (o : Site R R) (p : Patch j)
    (hr : 2 * j < R) : centeredSite (patchEmbed o p - o) = centeredSite p := by
  rw [patchEmbed, add_sub_cancel_left]
  apply centered_reduce_small <;> right
  · have h := patch_coord_bound p 0
    omega
  · have h := patch_coord_bound p 1
    omega

omit [NeZero R] in
theorem patchEmbed_dist {j : ℕ} (o : Site R R) (p : Patch j)
    (hr : 2 * j < R) : siteDist o (patchEmbed o p) = siteDist 0 p := by
  rw [dist_centered, dist_centered, centered_patchEmbed o p hr, sub_zero]

omit [NeZero R] in
theorem patchProject_embed {j : ℕ} (o : Site R R) (p : Patch j)
    (hr : 2 * j < R) : patchProject o (patchEmbed o p) j = p := by
  rw [patchProject, centered_patchEmbed o p hr, reduce_centered]

omit [NeZero R] in
theorem centered_of_mem_ball {j : ℕ} (o y : Site R R) (hy : y ∈ ball o j)
    (hr : 2 * j < R) : ∀ i, (centeredSite (y - o) i).natAbs ≤ j := by
  rw [ball, square] at hy
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hy
  have h := Finset.mem_product.mp hab
  simp only [Finset.mem_range] at h
  let z : Lattice := ![(a : ℤ) - j, (b : ℤ) - j]
  have hz : ∀ i, (z i).natAbs ≤ j := by
    intro i
    fin_cases i <;> simp [z] <;> omega
  have he : (o - ((j : ZMod R), (j : ZMod R)) +
      ((a : ZMod R), (b : ZMod R))) - o = reduceSite R R z := by
    apply Prod.ext
    · simp [z, reduceSite]
      abel
    · simp [z, reduceSite]
      abel
  rw [he, centered_reduce_small z (.inr (by have := hz 0; omega))
    (.inr (by have := hz 1; omega))]
  exact hz

omit [NeZero R] in
theorem centered_patchProject {j : ℕ} (o y : Site R R) (hy : y ∈ ball o j)
    (hr : 2 * j < R) :
    centeredSite (patchProject o y j) = centeredSite (y - o) := by
  unfold patchProject
  apply centered_reduce_small <;> right
  · have := centered_of_mem_ball o y hy hr 0
    omega
  · have := centered_of_mem_ball o y hy hr 1
    omega

omit [NeZero R] in
theorem patchProject_dist {j : ℕ} (o y : Site R R) (hy : y ∈ ball o j)
    (hr : 2 * j < R) : siteDist 0 (patchProject o y j) = siteDist o y := by
  rw [dist_centered, dist_centered, sub_zero, centered_patchProject o y hy hr]

omit [NeZero R] in
theorem patchEmbed_project {j : ℕ} (o y : Site R R) (hy : y ∈ ball o j)
    (hr : 2 * j < R) : patchEmbed o (patchProject o y j) = y := by
  rw [patchEmbed, centered_patchProject o y hy hr, reduce_centered]
  abel

omit [NeZero R] in
theorem siteDist_mem_ball_le {j : ℕ} (o y : Site R R) (hy : y ∈ ball o j)
    (hr : 2 * j < R) : siteDist o y ≤ 2 * j := by
  rw [dist_centered]
  have h₀ := centered_of_mem_ball o y hy hr 0
  have h₁ := centered_of_mem_ball o y hy hr 1
  omega

omit [NeZero R] in
theorem patchProject_stepNorm {j : ℕ} (o y z : Site R R)
    (hy : y ∈ ball o j) (hz : z ∈ ball o j) (hr : 8 * j < R) :
    stepNorm (centeredSite (patchProject o z j) - centeredSite (patchProject o y j)) =
      siteDist y z := by
  have h₁ := siteDist_mem_ball_le o y hy (by omega)
  have h₂ := siteDist_mem_ball_le o z hz (by omega)
  have h := (TorusPatchTransfer.proof R R R R (2 * j) o o
    (.inr (by omega)) (.inr (by omega)) (.inr (by omega)) (.inr (by omega))).2 y z h₁ h₂ |>.1
  rw [centered_patchProject o z hz (by omega),
    centered_patchProject o y hy (by omega), ← h, dist_centered]
  rfl

omit [NeZero R] in
theorem patchEmbed_stepNorm_le {j : ℕ} (o : Site R R) (p p' : Patch j) :
    siteDist (patchEmbed o p) (patchEmbed o p') ≤
      stepNorm (centeredSite p' - centeredSite p) := by
  apply dist_le_of_reduce
  apply Prod.ext <;> simp [patchEmbed, reduceSite]

theorem short_chord_of_dist_le_one {n : ℕ} (q : Config (Site R R) n)
    {τ : ℝ} (hq : q ∈ chart τ) (y z : Site R R) (hd : siteDist y z ≤ 1) :
    ‖(q y : Amb n) - q z‖ < τ := by
  classical
  obtain ⟨e, -, he⟩ := Finset.exists_max_image Finset.univ
    (chord q) (Finset.univ_nonempty : (Finset.univ : Finset (Bond R)).Nonempty)
  let u := chord q e
  let T := Periods.square R R
  have hut : u < τ := hq e
  have hu : 0 ≤ u := norm_nonneg _
  have hbd : ∀ e : EdgeOf (Site R R), ‖T.diff q e‖ ≤ u := by
    intro e
    rw [SquareTorus.diff_eq]
    simpa [bondDiff, chord, u, norm_sub_rev] using he e (Finset.mem_univ e)
  have hdist : T.graphDist y z ≤ 1 := by simpa [T, SquareTorus.graphDist_eq] using hd
  have hc := LocScore.chord_of_shortBonds T q
    (o := y) (x := y) (y := z) (r := 1)
    (fun e _ => hbd e) (by simpa [ObsLoads.graphDist_self] using hdist)
  have hd' : (T.graphDist y z : ℝ) ≤ 1 := by exact_mod_cast hdist
  rw [norm_sub_rev]
  exact hc.trans_lt ((show (T.graphDist y z : ℝ) * u ≤ u by nlinarith).trans_lt hut)

theorem patchRead_chart {j n : ℕ} (o : Site R R)
    {τ : ℝ} (q : Config (Site R R) n) (hq : q ∈ chart τ) :
    q ∘ patchEmbed (j := j) o ∈ patchChart τ := by
  intro p p' hp
  exact short_chord_of_dist_le_one q hq _ _ ((patchEmbed_stepNorm_le o p p').trans hp)

omit [NeZero R] in
theorem patchExtend_chart {j n : ℕ} (o : Site R R) (f : Site R R → Site R R)
    (hfo : ∀ y, f y ∈ ball o j)
    (hf : ∀ y μ, siteDist (f y) (f (y + step R R μ)) ≤ 1)
    (hr : 8 * j < R) {τ : ℝ} (q : Config (Patch j) n) (hq : q ∈ patchChart τ) :
    (fun y => q (patchProject o (f y) j)) ∈ chart τ := by
  intro e
  apply hq
  rw [patchProject_stepNorm o _ _ (hfo _) (hfo _) hr]
  exact hf e.1 e.2

end SigmaModel.CompactLocalCentres
