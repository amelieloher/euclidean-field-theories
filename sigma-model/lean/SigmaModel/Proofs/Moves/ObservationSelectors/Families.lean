module

public import SigmaModel.Proofs.Moves.ObservationSelectors.SelectorSymmetry
public import SigmaModel.Proofs.Moves.ObservationSelectors.NoiseAssembly

/-!
# Assembly of the observation-stage families
P2:L1686–1720, L1746–1754, L1769.

The spin test centres range over a fixed enlargement of the pass patch.
Strict spin tests or a single noise candidate supply the mass of each label.
-/

public section

open Set MeasureTheory SigmaModel.Compact SigmaModel.MovesMixture

namespace SigmaModel.CompactObservationSelectors

noncomputable section

variable {n : ℕ} {g : Grid} {φ : ℝ → ℝ} {d : Tests}

/-- The literal truncated energy is bounded by the full weighted energy. -/
theorem Ezero_le_weighted {R : ℕ} [NeZero R] (d : Tests) (q : Config (Site R R) n)
    (x : Site R R) : d.Ezero q x ≤ weightedEnergy d.rate q x := by
  classical
  unfold Tests.Ezero weightedEnergy
  refine Finset.sum_le_sum fun e _ => ?_
  have hp : 0 ≤ Real.exp (-d.rate * bondDistance x e) * chord q e ^ Compact.p :=
    mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  split_ifs
  · exact mul_le_of_le_one_right hp (by linarith [(d.chordCut.bounds (chord q e)).1])
  · exact hp

/-- The fine torus is at least as large as the block torus. -/
theorem coarse_le_fine (hg : g.Legal) : g.coarse ≤ g.fine :=
  (Nat.le_mul_of_pos_left g.coarse (by have := hg.2.1; omega)).trans hg.2.2.1

/-- Candidate centres that cover the alternatives of the ordinary and high tests. -/
theorem exists_spin_mass (hg : g.Legal) (hT : 0 < d.T) (hδ : 0 ≤ d.δ)
    {F : Bool → g.X → MoveRule g.X g.Y g.Y g.index id n} {a : ℝ} {k k₀ Dsw : ℕ}
    {A : Finset g.Y} {c : g.Y} (hc : c ∈ A) {ρ : ℕ} (hρ : 2 * k₀ + Dsw + 2 * k ≤ ρ)
    {r : State g n} (e : Bond g.fine)
    (he : g.index e.1 ∈ ball c k₀) (heδ : 2 * d.δ ≤ chord r.1 e)
    (hOrd : (∀ x, siteDist x e.1 ≤ Dsw → d.Ezero r.1 x ≤ 16 / 5 * d.T) →
      d.δ ≤ chord r.1 e → a ≤ (F false e.1).mass r)
    (hHigh : ∀ x, 3 * d.T < weightedEnergy d.rate r.1 x →
      ∃ y ∈ ball x k, a ≤ (F true y).mass r) :
    ∃ (high : Bool) (y : FineCentres A ρ), a ≤ (F high y.val).mass r := by
  have hr₀ : siteDist (g.index e.1) c ≤ 2 * k₀ := by
    rw [Bg.PathGeometry.dist_comm]
    exact Replace.Compare.siteDist_of_mem_ball he
  by_cases h : ∀ x, siteDist x e.1 ≤ Dsw → d.Ezero r.1 x ≤ 16 / 5 * d.T
  · exact ⟨false, ⟨e.1, Compact.mem_nbhd.mpr ⟨c, hc, hr₀.trans (by omega)⟩⟩,
      hOrd h (by linarith)⟩
  · push Not at h
    obtain ⟨x, hdist, hE⟩ := h
    obtain ⟨y, hy, hm⟩ := hHigh x (by linarith [Ezero_le_weighted d r.1 x])
    have h₁ : siteDist y x ≤ 2 * k := by
      rw [Bg.PathGeometry.dist_comm]
      exact Replace.Compare.siteDist_of_mem_ball hy
    have h₂ : siteDist y e.1 ≤ Dsw + 2 * k := by
      have := Bg.PathGeometry.dist_triangle y x e.1
      omega
    have h₃ := (CompactMinimumComparison.index_dist_le g hg y e.1).trans h₂
    have h₄ := Bg.PathGeometry.dist_triangle (g.index y) (g.index e.1) c
    exact ⟨true, ⟨y, Compact.mem_nbhd.mpr ⟨c, hc, by omega⟩⟩, hm⟩

/-- Block indices of a fine square stay in a controlled enlargement of the label patch. -/
theorem image_ball_subset (hg : g.Legal) {A : Finset g.Y} {u v : ℕ}
    {y : g.X} (hy : g.index y ∈ neighbourhood A u) (r : ℕ) (h : u + 2 * r ≤ v) :
    (ball y r).image g.index ⊆ neighbourhood A v := by
  intro Y hY
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hY
  have hd : siteDist x y ≤ 2 * r := by
    rw [Bg.PathGeometry.dist_comm]
    exact Replace.Compare.siteDist_of_mem_ball hx
  exact Compact.nbhd_mono h
    (nbhd_of_dist hy ((CompactMinimumComparison.index_dist_le g hg x y).trans hd))

/-- The spin and noise candidates read a fixed patch and satisfy the common certificates. -/
structure GridBank (g : Grid) (n : ℕ) (φ : ℝ → ℝ) (d : Tests)
    (U : Config g.X n → ℝ) (p : Bounds) (read : ℕ) (m : ℝ) where
  spin : Bool → g.X → MoveRule g.X g.Y g.Y g.index id n
  noise : g.Y → MoveRule g.X g.Y g.Y g.index id n
  spin_candidate : ∀ b x, Candidate φ d U p (spin b x)
  noise_candidate : ∀ Y, Candidate φ d U p (noise Y)
  spin_mov : ∀ b x, (spin b x).moving ⊆ (ball x p.kf).image g.index
  spin_read : ∀ b x, (spin b x).patch ⊆ (ball x read).image g.index
  noise_mov : ∀ Y, (noise Y).moving ⊆ {Y}
  noise_read : ∀ Y, (noise Y).patch ⊆ {Y}
  ordinary_mass : ∀ r ∈ g.running φ d, ∀ e : Bond g.fine, d.δ ≤ chord r.1 e →
    (∀ x, siteDist x e.1 ≤ p.Dsw → d.Ezero r.1 x ≤ 16 / 5 * d.T) →
    m ≤ (spin false e.1).mass r
  high_mass : ∀ r ∈ g.running φ d, ∀ x, 3 * d.T < weightedEnergy d.rate r.1 x →
    ∃ y ∈ ball x p.kf, m ≤ (spin true y).mass r
  noise_mass : ∀ r ∈ g.running φ d, ∀ Y, 2 * d.δ ≤ g.noiseChord φ r.1 r.2 Y →
    m ≤ (noise Y).mass r

namespace GridBank

variable {U : Config g.X n → ℝ} {p : Bounds} {read : ℕ} {m : ℝ}
  (F : GridBank g n φ d U p read m)

@[expose] def rules {A : Finset g.Y} {ρ : ℕ} :
    Index A ρ → MoveRule g.X g.Y g.Y g.index id n :=
  indexedRules F.spin F.noise

theorem candidate {A : Finset g.Y} {ρ : ℕ} (i : Index A ρ) :
    Candidate φ d U p (F.rules i) := by
  rcases i with ⟨b,x⟩ | Y
  · exact F.spin_candidate b x.val
  · exact F.noise_candidate Y.val

theorem patch_subset (hg : g.Legal) {A : Finset g.Y} {ρ R : ℕ} (h : ρ + 2 * read ≤ R)
    (i : Index A ρ) : (F.rules i).patch ⊆ neighbourhood A R := by
  rcases i with ⟨b,x⟩ | Y
  · exact (F.spin_read b x.val).trans (image_ball_subset hg x.2 _ h)
  · exact (F.noise_read Y.val).trans
      (Finset.singleton_subset_iff.mpr (Compact.nbhd_mono (by omega) Y.2))

theorem moving_subset (hg : g.Legal) {A : Finset g.Y} {ρ R : ℕ} (h : ρ + 2 * p.kf ≤ R)
    (i : Index A ρ) : (F.rules i).moving ⊆ neighbourhood A R := by
  rcases i with ⟨b,x⟩ | Y
  · exact (F.spin_mov b x.val).trans (image_ball_subset hg x.2 _ h)
  · exact (F.noise_mov Y.val).trans
      (Finset.singleton_subset_iff.mpr (Compact.nbhd_mono (by omega) Y.2))

end GridBank

/-- Uniform mass and support bounds for the selector of every label. -/
theorem selectors_of_bank {a : ObservationMoveInput n}
    {p : Bounds} {read : ℕ} {m : ℝ} (F : GridBank a.g n φ d a.I.U p read m)
    {cτ : PassProfile (d.τ / 4) (d.τ / 2)} {cm : PassProfile (1 / 4) (1 / 2)}
    (hg : a.g.Legal) (hb : 1 ≤ p.b) (hB : 1 ≤ p.B) (hT : 0 < d.T) (hδ : 0 ≤ d.δ)
    (hm : 0 ≤ p.mmin) {ρ ρmove ρread : ℕ}
    (hρ : 2 * p.k₀ + p.Dsw + 2 * p.kf ≤ ρ) (hmove : ρ + 2 * p.kf ≤ ρmove)
    (hread : ρ + 2 * read ≤ ρread) (hk : 2 * p.k₀ + ρmove ≤ p.k)
    (hcut : ρmove + 4 * (d.rcut + 1) + 2 * p.k₀ ≤ ρread)
    (hD : 2 * p.k₀ + ρread ≤ p.D)
    (hover : (((4 * (a.g.L + 1) ^ 2 + 6) * (4 * p.k + 1) ^ 2 : ℕ) : ℝ) ≤ p.B)
    (hsize : p.mmin * ((2 * (a.g.L + 1) ^ 2 + 1) * (2 * (2 * p.k₀ + ρ) + 1) ^ 2 : ℕ) ≤ m) :
    let q := a.g.movePassData φ d cτ cm p.b 1 a.A a.S a.j₀ a.M
    (∀ j, q.patch j ⊆ ball (q.centre j) p.k₀) →
    a.Selectors φ d cτ cm p.b p.B p.c₀ p.cpath p.cnoise p.mmin p.k p.k₀ p.kf p.D p.Dsw true
      (fun j => mixture (F.rules (A := q.patch j) (ρ := ρ)) (q.centre j)
        (neighbourhood (q.patch j) ρmove) (neighbourhood (q.patch j) ρread)) := by
  intro q hpatch
  have hcentre (j : a.g.TestLabel) : q.centre j ∈ q.patch j := by
    refine Finset.mem_union_right _ (CompactPass.centre_ball_subset_guard a.g j (Nat.zero_le _) ?_)
    exact Replace.Compare.mem_ball_of_siteDist (by
      change siteDist (a.g.testCentre j) (a.g.testCentre j) ≤ 0
      simp [siteDist])
  let I (j : a.g.TestLabel) := Index (q.patch j) ρ
  let hne (j : a.g.TestLabel) : Nonempty (I j) := index_nonempty ⟨q.centre j, hcentre j⟩ ρ
  apply selectors_of_label_mixtures hg hb hB (by omega) hcut hD (by omega) hover I
    (fun j => F.rules (A := q.patch j) (ρ := ρ)) (fun _ i => F.candidate i)
    hpatch (fun _ i => F.moving_subset hg hmove i) (fun _ i => F.patch_subset hg hread i)
  intro j r hr ht
  have hcard : (Fintype.card (I j) : ℝ) ≤
      ((2 * (a.g.L + 1) ^ 2 + 1) * (2 * (2 * p.k₀ + ρ) + 1) ^ 2 : ℕ) := by
    exact_mod_cast card_index_le hg (hpatch j) ρ
  have hlimit := (mul_le_mul_of_nonneg_left hcard hm).trans hsize
  rcases ht with ⟨e, he, heδ⟩ | ⟨Y, hY, hYδ⟩
  · obtain ⟨high, y, hy⟩ := exists_spin_mass hg hT hδ (hcentre j) hρ e he heδ
      (fun hs hδ => F.ordinary_mass r hr e hδ hs) (F.high_mass r hr)
    exact ⟨Sum.inl (high, y), hlimit.trans hy⟩
  · have hY' : Y ∈ neighbourhood (q.patch j) ρ := by
      refine Compact.mem_nbhd.mpr ⟨q.centre j, hcentre j, ?_⟩
      rw [Bg.PathGeometry.dist_comm]
      exact (Replace.Compare.siteDist_of_mem_ball hY).trans (by omega)
    exact ⟨Sum.inr ⟨Y, hY'⟩, hlimit.trans (F.noise_mass r hr Y hYδ)⟩

end
end SigmaModel.CompactObservationSelectors
