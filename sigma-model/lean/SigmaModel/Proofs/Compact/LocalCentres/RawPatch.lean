module

public import SigmaModel.Proofs.Compact.LocalCentres.PatchDomain
public import SigmaModel.Proofs.Compact.LocalCentres.Decay
public import SigmaModel.Proofs.Compact.LocalCentres.Rotation

/-!
# Retraction of a minimum to a fixed patch (P2:L1080)

The retracted minimum is a smooth function on one finite patch of spin
coordinates. Its jet and agreement estimates are retained uniformly.
-/

public section

open SigmaModel.Compact
open Filter Set
open scoped Topology

namespace SigmaModel.CompactLocalCentres

/-- A pullback of a smooth normalized extension is smooth on the pulled-back chart. -/
theorem smooth_pullback {X Y E : Type*} [Fintype X] [Fintype Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (f : Y → X) (U : Config Y n → E) (D : Set (Config Y n))
    (D' : Set (Config X n)) (hD : IsOpen D) (hD' : IsOpen D')
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart D))
    (hmap : ∀ q ∈ D', q ∘ f ∈ D) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (normalizedExtension (fun q : Config X n => U (q ∘ f))) (ambientChart D') := by
  apply (isOpen_ambientChart D' hD').contDiffOn_iff.mpr
  intro w hw
  obtain ⟨hnz, hq⟩ := hw
  have hread : readSites f w ∈ ambientChart D := by
    refine ⟨fun y => by simpa using hnz (f y), ?_⟩
    exact hmap _ hq
  have hne : ∀ᶠ v : X → Amb n in 𝓝 w, ∀ x, v x ≠ 0 := by
    apply Filter.eventually_all.mpr
    intro x
    exact ((isClosed_singleton.isOpen_compl.preimage (continuous_apply x)).mem_nhds
      (show w ∈ (fun v : X → Amb n => v x) ⁻¹' {0}ᶜ from hnz x))
  have he : normalizedExtension (fun q : Config X n => U (q ∘ f)) =ᶠ[𝓝 w]
      normalizedExtension U ∘ readSites f :=
    hne.mono fun v hv => normalizedExtension_pullback f U v hv
  exact ((hU.contDiffAt ((isOpen_ambientChart D hD).mem_nhds hread)).comp w
    (readSites f).contDiff.contDiffAt).congr_of_eventuallyEq he

/-- Bundle the properties of an exact minimum needed in a retraction. -/
structure MinimumMapData (g : Grid) (n : ℕ) (τ C η D ηloc : ℝ) where
  S : Config g.Y n → Config g.X n
  smooth : ∀ x, ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun V => (S V x : Amb n)))
    (ambientChart (chart (8 * τ)))
  equivariant : ∀ V ∈ chart (8 * τ), ∀ a : Amb n ≃ₗᵢ[ℝ] Amb n,
    S (rotConfig a V) = rotConfig a (S V)
  jets : g.CentreJetBound (8 * τ) C η S 3
  locality : ∀ V ∈ chart (4 * τ), ∀ V' ∈ chart (4 * τ), ∀ x l,
    D ≤ (l : ℝ) → (∀ Y, siteDist (g.index x) Y ≤ l → V Y = V' Y) →
    ‖(S V x : Amb n) - (S V' x : Amb n)‖ ≤ D * Real.exp (-ηloc * l)

/-- A retraction chosen at the minimum's own location. -/
structure PatchRetraction (g : Grid) (x : g.X) (j : ℕ) where
  f : g.Y → g.Y
  image_mem : ∀ y, f y ∈ ball (g.index x) j
  fixes : ∀ y ∈ ball (g.index x) j, f y = y
  adjacent : ∀ y μ, siteDist (f y) (f (y + step g.coarse g.coarse μ)) ≤ 1
  radial : ∀ y, siteDist (g.index x) (f y) ≤ siteDist (g.index x) y

theorem exists_patchRetraction (h : CompactBoxRetraction.Stmt)
    (g : Grid) (x : g.X) (hg : g.Legal) (j : ℕ) (hj : 8 * j < g.coarse) :
    Nonempty (PatchRetraction g x j) := by
  obtain ⟨f, h₁, h₂, h₃, h₄⟩ := h g.coarse hg.1 (g.index x) j (.inl (by omega))
  exact ⟨⟨f, h₁, h₂, h₃, h₄⟩⟩

variable {g : Grid} {n j : ℕ} {τ C η D ηloc : ℝ}

@[expose] def PatchRetraction.read {x : g.X} (r : PatchRetraction g x j) : g.Y → Patch j :=
  fun y => patchProject (g.index x) (r.f y) j

theorem PatchRetraction.read_radial {x : g.X} (r : PatchRetraction g x j)
    (hj : 8 * j < g.coarse) (y : g.Y) :
    siteDist 0 (r.read y) ≤ siteDist (g.index x) y := by
  unfold PatchRetraction.read
  rw [patchProject_dist _ _ (r.image_mem y) (by omega)]
  exact r.radial y

theorem PatchRetraction.extend_chart {x : g.X} (r : PatchRetraction g x j)
    (hj : 8 * j < g.coarse) {a : ℝ} (q : Config (Patch j) n) (hq : q ∈ patchChart a) :
    q ∘ r.read ∈ chart a :=
  patchExtend_chart _ r.f r.image_mem r.adjacent hj q hq

theorem PatchRetraction.read_original {x : g.X} (r : PatchRetraction g x j)
    (hj : 8 * j < g.coarse) (V : Config g.Y n) :
    (V ∘ patchEmbed (j := j) (g.index x)) ∘ r.read = V ∘ r.f := by
  funext y
  change V (patchEmbed _ (patchProject _ (r.f y) j)) = V (r.f y)
  rw [patchEmbed_project _ _ (r.image_mem y) (by omega)]

@[expose] def rawPatch (M : MinimumMapData g n τ C η D ηloc)
    (x : g.X) (r : PatchRetraction g x j) (q : Config (Patch j) n) : Sph n :=
  M.S (q ∘ r.read) x

theorem rawPatch_smooth (M : MinimumMapData g n τ C η D ηloc)
    (x : g.X) (r : PatchRetraction g x j) (hj : 8 * j < g.coarse) :
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun q => (rawPatch M x r q : Amb n)))
      (ambientChart (patchChart (8 * τ))) :=
  smooth_pullback r.read (fun V => (M.S V x : Amb n))
    (chart (8 * τ)) (patchChart (8 * τ)) (isOpen_chart _) (isOpen_patchChart _)
    (M.smooth x) (fun q hq => r.extend_chart hj q hq)

theorem rawPatch_equivariant (M : MinimumMapData g n τ C η D ηloc)
    (x : g.X) (r : PatchRetraction g x j) (hj : 8 * j < g.coarse)
    (q : Config (Patch j) n) (hq : q ∈ patchChart (8 * τ))
    (a : Amb n ≃ₗᵢ[ℝ] Amb n) :
    rawPatch M x r (rotConfig a q) = rotSpin a (rawPatch M x r q) := by
  unfold rawPatch
  change M.S (rotConfig a (q ∘ r.read)) x = _
  rw [M.equivariant _ (r.extend_chart hj q hq) a]
  rfl

theorem rawPatch_locality (M : MinimumMapData g n τ C η D ηloc)
    (x : g.X) (r : PatchRetraction g x j) (hj : 8 * j < g.coarse)
    (q q' : Config (Patch j) n) (hq : q ∈ patchChart (4 * τ))
    (hq' : q' ∈ patchChart (4 * τ)) (l : ℕ) (hl : D ≤ (l : ℝ))
    (he : ∀ p, siteDist 0 p ≤ l → q p = q' p) :
    ‖(rawPatch M x r q : Amb n) - rawPatch M x r q'‖ ≤
      D * Real.exp (-ηloc * l) := by
  apply M.locality _ (r.extend_chart hj q hq) _ (r.extend_chart hj q' hq') x l hl
  intro y hy
  exact he _ ((r.read_radial hj y).trans (by exact_mod_cast hy))

theorem rawPatch_close (M : MinimumMapData g n τ C η D ηloc)
    (x : g.X) (r : PatchRetraction g x j) (hj : 8 * j < g.coarse)
    (V : Config g.Y n) (hV : V ∈ chart (4 * τ)) (hD : D ≤ (j : ℝ)) :
    ‖(rawPatch M x r (V ∘ patchEmbed (g.index x)) : Amb n) - M.S V x‖ ≤
      D * Real.exp (-ηloc * j) := by
  unfold rawPatch
  have hq := patchRead_chart (j := j) (g.index x) V hV
  apply M.locality _ (r.extend_chart hj _ hq) V hV x j hD
  rw [r.read_original hj V]
  intro y hy
  change V (r.f y) = V y
  rw [r.fixes y (mem_ball_of_dist_le _ _ _ (by exact_mod_cast hy))]

theorem rawPatch_jet_uniform {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ (g : Grid) (n j : ℕ) (τ C D ηloc : ℝ), 0 ≤ C →
      ∀
        (M : MinimumMapData g n τ C η D ηloc)
        (x : g.X) (r : PatchRetraction g x j), 8 * j < g.coarse →
        ∀ (q : Config (Patch j) n), q ∈ patchChart (8 * τ) →
      ∀ m : ℕ, 1 ≤ m → m ≤ 3 → ∀ (I : Fin m → Patch j) (v : Fin m → Amb n),
        (∀ k, ‖v k‖ ≤ 1) →
      ‖jet (fun q => (rawPatch M x r q : Amb n)) q I v‖ ≤
        C * B * Real.exp (-(η / 12) * diameter (Fin.cons 0 I)) := by
  obtain ⟨B, hB, h⟩ := jet_pullback_decay hη (r := 3) (by norm_num)
  refine ⟨B ^ 3, one_le_pow₀ hB, ?_⟩
  intro g n j τ C D ηloc hC M x r hj q hq m hm hm' I v hv
  simpa only [rawPatch, Nat.cast_ofNat, show (4 : ℝ) * 3 = 12 by norm_num] using
    h (2 * j + 1) g.coarse n 0 (g.index x) r.read (r.read_radial hj)
      (fun V => (M.S V x : Amb n)) (chart (8 * τ)) (isOpen_chart _) (M.smooth x)
      q (r.extend_chart hj q hq) C hC
      (fun m hm hm' I v hv => M.jets _ (r.extend_chart hj q hq) x m hm hm' I v hv)
      m hm hm' I v hv

end SigmaModel.CompactLocalCentres
