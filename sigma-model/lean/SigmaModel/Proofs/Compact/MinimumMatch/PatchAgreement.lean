module

public import SigmaModel.Proofs.Compact.MinimumMatch.FineNeighbourhood
public import SigmaModel.Proofs.Compact.MinimumMatch.NoiseIncrement

/-! From coarse patch agreement to matching block means, P2:L1068–1070. -/

public section

namespace SigmaModel.CompactMinimumComparison

open Compact Finset

theorem mem_ball_of_dist_le {R : ℕ} [NeZero R] (o y : Site R R) (r : ℕ)
    (h : siteDist o y ≤ r) : y ∈ ball o r := by
  rw [Bg.PathGeometry.dist_comm] at h
  let a : ℤ := (y.1 - o.1).valMinAbs
  let b : ℤ := (y.2 - o.2).valMinAbs
  have ha : a.natAbs ≤ r := (Nat.le_add_right _ _).trans h
  have hb : b.natAbs ≤ r := (Nat.le_add_left _ _).trans h
  let d := (Int.toNat (a + r), Int.toNat (b + r))
  have hd₀ : (d.1 : ℤ) = a + r := Int.toNat_of_nonneg (by omega)
  have hd₁ : (d.2 : ℤ) = b + r := Int.toNat_of_nonneg (by omega)
  unfold ball square
  apply Finset.mem_image.mpr
  refine ⟨d, by simp [Finset.mem_product, Finset.mem_range]; omega, ?_⟩
  apply Prod.ext
  · change o.1 - (r : ZMod R) + (d.1 : ZMod R) = y.1
    have hc : (d.1 : ZMod R) = ((a + (r : ℤ) : ℤ) : ZMod R) := by
      simpa only [Int.cast_natCast] using congrArg (fun t : ℤ => (t : ZMod R)) hd₀
    rw [hc, Int.cast_add, Int.cast_natCast]
    have he : (a : ZMod R) = y.1 - o.1 := ZMod.coe_valMinAbs _
    rw [he]
    abel
  · change o.2 - (r : ZMod R) + (d.2 : ZMod R) = y.2
    have hc : (d.2 : ZMod R) = ((b + (r : ℤ) : ℤ) : ZMod R) := by
      simpa only [Int.cast_natCast] using congrArg (fun t : ℤ => (t : ZMod R)) hd₁
    rw [hc, Int.cast_add, Int.cast_natCast]
    have he : (b : ZMod R) = y.2 - o.2 := ZMod.coe_valMinAbs _
    rw [he]
    abel

/-- The full block mean of a copied fine field agrees with the corresponding
mean in the second grid. -/
theorem mean_block_match {g g' : Grid} (hg : g.Legal) (hg' : g'.Legal)
    (φ : ℝ → ℝ) (hφ : IsBump φ) {n : ℕ} (Y : g.Y) (Y' : g'.Y)
    (sg : Fin 2 → ℤ) (hw₀ : g.width Y.1.val = g'.width Y'.1.val)
    (hw₁ : g.width Y.2.val = g'.width Y'.2.val)
    (q : Config g.X n) (q' : Config g'.X n)
    (h : ∀ x : g.block Y, q x.val = q' (blockMatchEquiv hg hg' Y Y' sg hw₀ hw₁ x).val) :
    g.mean φ q Y = g'.mean φ q' Y' := by
  have hsum (g : Grid) (Y : g.Y) (q : Config g.X n) :
      g.mean φ q Y = ∑ x : g.block Y, g.Q φ Y x.val • (q x.val : Amb n) := by
    rw [Grid.mean, Finset.sum_coe_sort (g.block Y) (fun x => g.Q φ Y x • (q x : Amb n))]
    unfold Grid.block
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ => by
      by_cases hx : g.index x = Y
      · simp [hx]
      · simp [hx, Q_support g φ Y x hx]
  rw [hsum, hsum]
  apply Fintype.sum_equiv (blockMatchEquiv hg hg' Y Y' sg hw₀ hw₁)
  intro x
  rw [blockMatch_Q hg hg' hφ Y Y' sg hw₀ hw₁ x, h x]

/-- On a pair of matched fine blocks, changing corresponding individual spins
has identical noise-energy increments. -/
theorem matched_noise_increment {g g' : Grid} (hg : g.Legal) (hg' : g'.Legal)
    (φ : ℝ → ℝ) (hφ : IsBump φ) {n : ℕ} (x : g.X) (x' : g'.X)
    (V : Config g.Y n) (V' : Config g'.Y n)
    (hV : V (g.index x) = V' (g'.index x'))
    (sg : Fin 2 → ℤ) (hw₀ : g.width (g.index x).1.val = g'.width (g'.index x').1.val)
    (hw₁ : g.width (g.index x).2.val = g'.width (g'.index x').2.val)
    (q₀ q₁ : Config g.X n) (q₀' q₁' : Config g'.X n)
    (h₁ : ∀ y ≠ x, q₀ y = q₁ y) (h₁' : ∀ y ≠ x', q₀' y = q₁' y)
    (ha₀ : ∀ y : g.block (g.index x), q₀ y.val =
      q₀' (blockMatchEquiv hg hg' (g.index x) (g'.index x') sg hw₀ hw₁ y).val)
    (ha₁ : ∀ y : g.block (g.index x), q₁ y.val =
      q₁' (blockMatchEquiv hg hg' (g.index x) (g'.index x') sg hw₀ hw₁ y).val) :
    g.Wzero φ q₁ V - g.Wzero φ q₀ V = g'.Wzero φ q₁' V' - g'.Wzero φ q₀' V' := by
  rw [Wzero_single φ V q₀ q₁ x h₁, Wzero_single φ V' q₀' q₁' x' h₁']
  have h₀ := mean_block_match hg hg' φ hφ (g.index x) (g'.index x') sg hw₀ hw₁ q₀ q₀' ha₀
  have h₁ := mean_block_match hg hg' φ hφ (g.index x) (g'.index x') sg hw₀ hw₁ q₁ q₁' ha₁
  simp [Grid.noiseChord, hV, h₀, h₁]

/-- Equal parent blocks give equal fine labels under the block and patch bijections. -/
theorem finePatchEquiv_block {g g' : Grid} (hg : g.Legal) (hg' : g'.Legal)
    {o : g.Y} {o' : g'.Y} {r s : ℕ} (hr : r + g.L ≤ s)
    (m : Match ({o} : Finset g.Y) ({o'} : Finset g'.Y) s)
    (hl : g.L = g'.L) (hf : m.sameGrid = true → g.fine = g'.fine)
    (hsame : m.sameGrid = false → g'.remainder = 0)
    (x : FinePatch g o r) :
    let F := finePatchEquiv hg hg' hr m hl hf hsame
    let Y := g.index x.val
    let Y' := g'.index (F x).val
    ∃ (hw₀ : g.width Y.1.val = g'.width Y'.1.val)
      (hw₁ : g.width Y.2.val = g'.width Y'.2.val),
      ∀ y : g.block Y,
        (F ⟨y.val, by
          rw [(Finset.mem_filter.mp y.property).2]
          exact x.property⟩).val = (blockMatchEquiv hg hg' Y Y' m.sign hw₀ hw₁ y).val := by
  dsimp only
  let F := finePatchEquiv hg hg' hr m hl hf hsame
  let Y := g.index x.val
  let Y' := g'.index (F x).val
  have hY := finePatchEquiv_index hg hg' hr m hl hf hsame x
  have hw (j : Fin 2) : g.width (axisVal Y j) = g'.width (axisVal Y' j) := by
    dsimp only [Y, Y', F]
    rw [hY]
    exact matched_width hg hg' hr m hl hf hsame
      (inclNeighbourhood (by omega) ⟨g.index x.val, x.property⟩)
      (by rw [Bg.PathGeometry.dist_comm]; exact
        (mem_single_neighbourhood _ _ _).1 x.property) j
  refine ⟨hw 0, hw 1, ?_⟩
  intro y
  have hy := (Finset.mem_filter.mp y.property).2
  let z : FinePatch g o r := ⟨y.val, by rw [hy]; exact x.property⟩
  let z₀ := (F z).val
  let z₁ := (blockMatchEquiv hg hg' Y Y' m.sign (hw 0) (hw 1) y).val
  have hi₀ : g'.index z₀ = Y' := by
    dsimp only [z₀, Y', F]
    rw [finePatchEquiv_index hg hg' hr m hl hf hsame z, hY]
    have he : inclNeighbourhood (by omega : r ≤ s) ⟨g.index z.val, z.property⟩ =
        inclNeighbourhood (by omega : r ≤ s) ⟨g.index x.val, x.property⟩ := Subtype.ext hy
    rw [he]
  have hi₁ : g'.index z₁ = Y' :=
    (Finset.mem_filter.mp (blockMatchEquiv hg hg' Y Y' m.sign (hw 0) (hw 1) y).property).2
  have h₀ := finePatchEquiv_offset hg hg' hr m hl hf hsame z
  have h₁ := blockMatch_offset hg hg' Y Y' m.sign (hw 0) (hw 1) y
  have he : offset g' z₀ = offset g' z₁ := by
    change (offset g' z₀).1 = _ ∧ (offset g' z₀).2 = _ at h₀
    change (offset g' z₁).1 = _ ∧ (offset g' z₁).2 = _ at h₁
    have hzY : g.index z.val = Y := hy
    rw [hzY] at h₀
    exact Prod.ext (h₀.1.trans h₁.1.symm) (h₀.2.trans h₁.2.symm)
  change z₀ = z₁
  rw [← fineAt_offset g' hg' z₀, ← fineAt_offset g' hg' z₁, hi₀, hi₁, he]

/-- The noise-energy comparison for a fine singleton whose whole block is inside
its matched neighbourhood. -/
theorem patch_noise_increment {g g' : Grid} (hg : g.Legal) (hg' : g'.Legal)
    {o : g.Y} {o' : g'.Y} {r s : ℕ} (hr : r + g.L ≤ s)
    (m : Match ({o} : Finset g.Y) ({o'} : Finset g'.Y) s)
    (hl : g.L = g'.L) (hf : m.sameGrid = true → g.fine = g'.fine)
    (hf' : m.sameGrid = false → g.fine ≤ g'.fine)
    (hsame : m.sameGrid = false → g'.remainder = 0)
    (hsize : 2 * (g.L * (2 * r + 1)) < g.fine)
    (x : FinePatch g o r) (t u : ℕ) (ht : t ≤ r)
    (hx : siteDist o (g.index x.val) ≤ t)
    (hu : u + 4 * (g.L + 1) ≤ g.L * (r - t))
    (hb : 4 * (g.L + 1) ≤ u) (φ : ℝ → ℝ) (hφ : IsBump φ)
    {n : ℕ} (V : Config g.Y n) (V' : Config g'.Y n)
    (hV : V (g.index x.val) =
      V' (g'.index (finePatchEquiv hg hg' hr m hl hf hsame x).val)) :
    let F := finePatchEquiv hg hg' hr m hl hf hsame
    let m₀ := liftedSingletonMatch hg hg' hr m hl hf hf' hsame hsize x t u ht hx hu
    ∀ q₀ q₁ : Config g.X n, ∀ q₀' q₁' : Config g'.X n,
      (∀ y ≠ x.val, q₀ y = q₁ y) → (∀ y ≠ (F x).val, q₀' y = q₁' y) →
      m₀.agree q₀ q₀' → m₀.agree q₁ q₁' →
      g.Wzero φ q₁ V - g.Wzero φ q₀ V = g'.Wzero φ q₁' V' - g'.Wzero φ q₀' V' := by
  dsimp only
  intro q₀ q₁ q₀' q₁' h₀ h₀' ha₀ ha₁
  let F := finePatchEquiv hg hg' hr m hl hf hsame
  obtain ⟨hw₀, hw₁, hblock⟩ := finePatchEquiv_block hg hg' hr m hl hf hsame x
  have hem (q : Config g.X n) (q' : Config g'.X n)
      (ha : (liftedSingletonMatch hg hg' hr m hl hf hf' hsame hsize x t u ht hx hu).agree
        q q') :
      ∀ y : g.block (g.index x.val), q y.val =
        q' (blockMatchEquiv hg hg' (g.index x.val) (g'.index (F x).val)
          m.sign hw₀ hw₁ y).val := by
    intro y
    have hy := (Finset.mem_filter.mp y.property).2
    have hd := fine_dist_le g hg y.val x.val
    rw [hy, show siteDist (g.index x.val) (g.index x.val) = 0 by simp [siteDist],
      zero_add, Nat.mul_comm] at hd
    let z : neighbourhood ({x.val} : Finset g.X) u :=
      ⟨y.val, (mem_single_neighbourhood _ _ _).2 (hd.trans hb)⟩
    have h := ha z
    rw [liftedSingletonMatch_apply] at h
    exact h.trans (congrArg q' (hblock y))
  exact matched_noise_increment hg hg' φ hφ x.val (F x).val V V' hV m.sign hw₀ hw₁
    q₀ q₁ q₀' q₁' h₀ h₀' (hem q₀ q₀' ha₀) (hem q₁ q₁' ha₁)

end SigmaModel.CompactMinimumComparison
