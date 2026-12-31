module

public import SigmaModel.Proofs.Moves.InitialSelectors.MixtureMatch
public import SigmaModel.Proofs.Ends.ObservedFacts

/-!
# Assembling CompactObservationSelectors from local candidates
P2:L1708, L1748–1753, L1762, L1769.

The selector patch is a neighbourhood of the test patch. All candidate moving sets, their
read sets, and the cutoff stencils meeting the moving set fit inside this neighbourhood.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.MovesMixture

namespace SigmaModel.CompactObservationSelectors

noncomputable section

open Bg.PathGeometry

variable {n : ℕ}

structure Bounds where
  b : ℝ
  B : ℝ
  c₀ : ℝ
  cpath : ℝ
  cnoise : ℝ
  mmin : ℝ
  k : ℕ
  k₀ : ℕ
  kf : ℕ
  D : ℕ
  Dsw : ℕ

/-- The properties used when a candidate is inserted in the label mixture. -/
structure Candidate {g : Grid} (φ : ℝ → ℝ) (d : Tests) (U : Config g.X n → ℝ)
    (p : Bounds) (j : MoveRule g.X g.Y g.Y g.index id n) : Prop where
  selector : j.IsSelector
  local_rule : j.Local
  blockwise : j.BlockMaps
  equivariant : j.RotationEquivariant
  maps : j.SmoothMaps p.B
  weights : j.WeightBounds p.b p.B
  descends : j.Descends (g.Aincoming φ d U) {r | r.1 ∈ chart d.τ} p.c₀
  chord : j.ChordMargin d.τ
  paths : j.PathMaps p.B
  pathDescent : j.PathDescent (g.Aincoming φ d U) {r | r.1 ∈ chart d.τ} p.b p.B p.cpath
  spin : j.SpinMoves d U p.kf p.Dsw p.c₀ true
  noise : g.NoiseMoves φ d j p.cnoise true
  kind : ∀ mark, j.kind mark ≠ .replacement

variable {g : Grid} {φ : ℝ → ℝ} {d : Tests} {U : Config g.X n → ℝ} {p : Bounds}
variable {ι : Type} [Fintype ι] [Nonempty ι]
variable {c : ι → MoveRule g.X g.Y g.Y g.index id n}

/-- The candidate properties pass to the shared finite mixture. -/
theorem candidate_mixture (hb : 1 ≤ p.b) (hB : 1 ≤ p.B)
    (h : ∀ i, Candidate φ d U p (c i)) {centre : g.Y} {mv read : Finset g.Y}
    (hmr : mv ⊆ read) (hm : ∀ i, (c i).moving ⊆ mv) (hr : ∀ i, (c i).patch ⊆ read) :
    Candidate φ d U p (mixture c centre mv read) where
  selector := isSelector_mixture fun i => (h i).selector
  local_rule := local_mixture hmr (fun i => (h i).local_rule) hm hr
  blockwise := blockMaps_mixture fun i => (h i).blockwise
  equivariant := rotationEquivariant_mixture (fun i => (h i).selector.2.2.1)
    fun i => (h i).equivariant
  maps := smoothMaps_mixture fun i => (h i).maps
  weights := weightBounds_mixture hb hB fun i => (h i).weights
  descends := descends_mixture fun i => (h i).descends
  chord := chordMargin_mixture fun i => (h i).chord
  paths := pathMaps_mixture (fun i => (h i).paths) hm
  pathDescent := pathDescent_mixture fun i => (h i).pathDescent
  spin := spinMoves_mixture (fun i => (h i).spin) hm
  noise := noiseMoves_mixture (fun i => (h i).noise) hm
  kind z := (h z.1).kind z.2

/-- A label whose movement is restricted to a fixed ball contributes to a uniform
overlap bound even on a wrapped grid. -/
theorem overlap_bound {a : ObservationMoveInput n} (h : a.g.Legal) (sel : a.Rules) (k : ℕ)
    (hm : ∀ j, (sel j).moving ⊆ ball (a.g.testCentre j) k) (x : a.g.Y) :
    ((Finset.univ.filter fun j => x ∈ (sel j).moving).card : ℝ) ≤
      (((4 * (a.g.L + 1) ^ 2 + 6) * (4 * k + 1) ^ 2 : ℕ) : ℝ) := by
  classical
  apply Nat.cast_le.mpr
  refine (Finset.card_le_card (t := Finset.univ.filter fun j =>
    a.g.testCentre j ∈ ball x (2 * k)) ?_).trans ((label_card h _).trans ?_)
  · intro j hj
    have hd := Replace.Compare.siteDist_of_mem_ball (hm j (Finset.mem_filter.mp hj).2)
    rw [Bg.PathGeometry.dist_comm] at hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Replace.Compare.mem_ball_of_siteDist hd⟩
  · have hc := ends_ball_card_le x (2 * k)
    rw [show 2 * (2 * k) = 4 * k by omega] at hc
    gcongr

variable {a : ObservationMoveInput n} {cτ : PassProfile (d.τ / 4) (d.τ / 2)}
  {cm : PassProfile (1 / 4) (1 / 2)}

private theorem cutoff_subset_read (hg : a.g.Legal) {A mv : Finset a.g.Y} {r R : ℕ}
    (hm : mv ⊆ neighbourhood A r) (hR : r + 4 * (d.rcut + 1) ≤ R)
    (x : a.g.X) (hx : ((ball x (d.rcut + 1)).image a.g.index ∩ mv).Nonempty) :
    (ball x (d.rcut + 1)).image a.g.index ⊆ neighbourhood A R := by
  obtain ⟨Y, hY⟩ := hx
  obtain ⟨hYx, hYm⟩ := Finset.mem_inter.mp hY
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hYx
  intro Y hY
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hY
  have hd₁ := Replace.Compare.siteDist_of_mem_ball hz
  have hd₂ := Replace.Compare.siteDist_of_mem_ball hw
  have hd₃ := dist_triangle w x z
  rw [dist_comm w x] at hd₃
  have hindex := CompactMinimumComparison.index_dist_le a.g hg w z
  obtain ⟨Z, hZ, hdist⟩ := Compact.mem_nbhd.mp (hm hYm)
  have ht := dist_triangle (a.g.index w) (a.g.index z) Z
  exact Compact.mem_nbhd.mpr ⟨Z, hZ, by omega⟩

/-- A fixed neighbourhood around the test patch supplies all the required geometric inclusions. -/
theorem selectors_of_label_mixtures (hg : a.g.Legal) (hb : 1 ≤ p.b) (hB : 1 ≤ p.B)
    {ρ R : ℕ} (hρ : ρ ≤ p.k - 2 * p.k₀)
    (hR : ρ + 4 * (d.rcut + 1) + 2 * p.k₀ ≤ R) (hD : 2 * p.k₀ + R ≤ p.D)
    (hk₀ : 2 * p.k₀ ≤ p.k)
    (hover : (((4 * (a.g.L + 1) ^ 2 + 6) * (4 * p.k + 1) ^ 2 : ℕ) : ℝ) ≤ p.B)
    (I : a.g.TestLabel → Type) [∀ j, Fintype (I j)] [∀ j, Nonempty (I j)]
    (Q : ∀ j, I j → MoveRule a.g.X a.g.Y a.g.Y a.g.index id n)
    (hQ : ∀ j i, Candidate φ d a.I.U p (Q j i)) :
    let q := a.g.movePassData φ d cτ cm p.b 1 a.A a.S a.j₀ a.M
    (∀ j, q.patch j ⊆ ball (q.centre j) p.k₀) →
    (∀ j i, (Q j i).moving ⊆ neighbourhood (q.patch j) ρ) →
    (∀ j i, (Q j i).patch ⊆ neighbourhood (q.patch j) R) →
    (∀ j r, r ∈ a.g.running φ d →
      ((∃ e : Bond a.g.fine, a.g.index e.1 ∈ ball (q.centre j) p.k₀ ∧ 2 * d.δ ≤ chord r.1 e) ∨
        ∃ Y ∈ ball (q.centre j) p.k₀, 2 * d.δ ≤ a.g.noiseChord φ r.1 r.2 Y) →
      ∃ i, p.mmin * Fintype.card (I j) ≤ (Q j i).mass r) →
    a.Selectors φ d cτ cm p.b p.B p.c₀ p.cpath p.cnoise p.mmin p.k p.k₀ p.kf p.D p.Dsw true
      (fun j => mixture (Q j) (q.centre j) (neighbourhood (q.patch j) ρ)
        (neighbourhood (q.patch j) R)) := by
  intro q hpatch hmov hread hmass
  let sel := fun j => mixture (Q j) (q.centre j) (neighbourhood (q.patch j) ρ)
    (neighbourhood (q.patch j) R)
  have hcentre (j : a.g.TestLabel) : q.centre j ∈ q.patch j := by
    refine Finset.mem_union_right _ (CompactPass.centre_ball_subset_guard a.g j (Nat.zero_le _) ?_)
    exact Replace.Compare.mem_ball_of_siteDist (o := q.centre j) (by simp [siteDist])
  have hin (j : a.g.TestLabel) {x : a.g.Y} {t : ℕ} (hx : x ∈ neighbourhood (q.patch j) t) :
      siteDist (q.centre j) x ≤ 2 * p.k₀ + t := by
    obtain ⟨Y, hY, hDist⟩ := Compact.mem_nbhd.mp hx
    have h := Replace.Compare.siteDist_of_mem_ball (hpatch j hY)
    have h' := dist_triangle (q.centre j) Y x
    rw [dist_comm Y x] at h'
    omega
  have hm (j : a.g.TestLabel) : (sel j).moving ⊆ ball (q.centre j) p.k := by
    intro x hx
    have h := hin j (t := ρ) hx
    exact Replace.Compare.mem_ball_of_siteDist (by omega)
  have hs (j : a.g.TestLabel) : Candidate φ d a.I.U p (sel j) :=
    candidate_mixture hb hB (hQ j) (Compact.nbhd_mono (by omega)) (hmov j) (hread j)
  refine ⟨fun j => ?_, fun j => ?_, fun x => (overlap_bound hg sel p.k hm x).trans hover⟩
  · have h := hs j
    refine ⟨h.selector, h.local_rule, h.blockwise, h.equivariant, h.maps, h.weights,
      rfl, ⟨q.centre j, ?_⟩, hm j, ?_, ?_, ?_, ?_⟩
    · exact Compact.mem_nbhd.mpr ⟨q.centre j, hcentre j, by simp [siteDist]⟩
    · intro x hx
      exact Replace.Compare.mem_ball_of_siteDist ((hin j (t := R) hx).trans hD)
    · intro x hx
      exact Compact.mem_nbhd.mpr ⟨x, hx, by simp [siteDist]⟩
    · intro x hx
      have hd := Replace.Compare.siteDist_of_mem_ball hx
      rw [Bg.PathGeometry.dist_comm] at hd
      change siteDist x (q.centre j) ≤ 2 * p.k₀ at hd
      exact Compact.mem_nbhd.mpr ⟨q.centre j, hcentre j, by omega⟩
    · intro T hT hTm
      rcases Finset.mem_union.mp hT with hTf | hTy
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hTf
        exact cutoff_subset_read hg (Finset.Subset.refl _) (by omega) x hTm
      · obtain ⟨Y, _, rfl⟩ := Finset.mem_image.mp hTy
        obtain ⟨x, hx⟩ := hTm
        obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hx
        rw [Finset.mem_singleton.mp h₁] at h₂
        exact Finset.singleton_subset_iff.mpr (Compact.nbhd_mono (by omega) h₂)
  · have h := hs j
    refine ⟨h.descends, h.chord, fun _ => ⟨h.paths, h.pathDescent⟩, h.spin, h.noise,
      h.kind, fun r hr hsel => ?_⟩
    have hpos : (0 : ℝ) < Fintype.card (I j) := by exact_mod_cast Fintype.card_pos
    obtain ⟨i, hi⟩ := hmass j r hr hsel
    have h := le_mixture_mass (centre := q.centre j)
      (moving := neighbourhood (q.patch j) ρ) (patch := neighbourhood (q.patch j) R)
      (fun i => (hQ j i).selector) (fun i => (hQ j i).weights.2.1) r i hi
    rwa [mul_comm p.mmin, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at h

end
end SigmaModel.CompactObservationSelectors
