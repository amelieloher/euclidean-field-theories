module

public import SigmaModel.Proofs.Compact.PassExtension.Ambient

/-! Reading a retracted chart, and gluing it to the constant pass outside the guard.
P2:L1166, L1510. -/

public section

namespace SigmaModel.CompactPass
open Compact Filter Set CompactLocalCentres
open scoped Topology

variable {g : Grid} {n : ℕ}

noncomputable section

/-- A joint site map providing a smooth local reading of the raw pass. -/
structure RawRead (D : RawData g n) (b θ : ℝ) (j : g.TestLabel) (w : Joint g n) where
  map : g.X ⊕ g.Y → g.X ⊕ g.Y
  chart : coarseRead (readSites map w) ∈ ambientChart (chart (4 * D.d.τ))
  means : ∀ Y, 1 / 2 ≤ ‖ambientMean D.φ (fineSpin (readSites map w)) Y‖
  agree : ∀ z : Joint g n, (∀ i, z i ≠ 0) →
    D.ambientRaw b θ j (readSites map z) = D.ambientRaw b θ j z

theorem RawData.rawRead (D : RawData g n) (hd : D.d.Valid)
    (hL : 10 ≤ g.L) (hφ : IsBump D.φ)
    (hsize : 100 * (D.M + D.j₀ + D.d.rcut + 1) ≤ g.coarse)
    (cτ : PassProfile (D.d.τ / 4) (D.d.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2))
    (b θ : ℝ) (j : g.TestLabel) (w : Joint g n) (hw : ∀ i, w i ≠ 0)
    (hguard : ¬ ∀ᶠ z in 𝓝 w,
      ambientGuard (φ := D.φ) cτ cm (passRadius D.M D.j₀ D.d.rcut) j z = 0) :
    Nonempty (RawRead D b θ j w) := by
  let q : Config g.X n := fun x => unitSpin (w (.inl x)) (hw _)
  let V : Config g.Y n := fun Y => unitSpin (w (.inr Y)) (hw _)
  have hV : ∀ e : Bond g.coarse, e.1 ∈ D.patch j → e.tip ∈ D.patch j →
      chord V e ≤ D.d.τ / 2 := by
    intro e he ht
    by_contra! hc
    have hcont : ContinuousAt (fun z : Joint g n =>
        ‖coarseSpin z e.1 - coarseSpin z e.tip‖) w :=
      ((coarseSpin_at hw e.1).continuousAt.sub (coarseSpin_at hw e.tip).continuousAt).norm
    apply hguard
    filter_upwards [nonzero_nhds hw, continuousAt_const.eventually_lt hcont hc] with z hz hc'
    rw [ambientGuard_eq cτ cm _ j z hz]
    by_contra hne
    have h := (guard_nonzero cτ cm _ j _ _ hne).1 e
      (D.patch_guard j he) (D.patch_guard j ht)
    exact (not_lt_of_ge hc'.le) h
  have hq : ∀ Y ∈ D.patch j, 1 / 2 ≤ ‖g.mean D.φ q Y‖ := by
    intro Y hY
    by_contra! hc
    have hcont : ContinuousAt (fun z : Joint g n => ‖ambientMean D.φ (fineSpin z) Y‖) w :=
      (ambientMean_smooth D.φ fineSpin w (fineSpin_at hw) Y).continuousAt.norm
    apply hguard
    filter_upwards [nonzero_nhds hw, hcont.eventually_lt continuousAt_const hc] with z hz hc'
    rw [ambientGuard_eq cτ cm _ j z hz]
    by_contra hne
    have h := (guard_nonzero cτ cm _ j _ _ hne).2 Y (D.patch_guard j hY)
    exact (not_lt_of_ge hc'.le) h
  obtain ⟨f, _, hfix, hchart⟩ := D.retract j hsize
  let a : g.X ⊕ g.Y → g.X ⊕ g.Y := Sum.elim (Sum.inl ∘ D.fill j) (Sum.inr ∘ f)
  have hτ : 0 < D.d.τ := hd.2.2.2.2.1
  have hV' : V ∘ f ∈ chart (4 * D.d.τ) :=
    hchart V _ (by positivity) (fun e he ht => (hV e he ht).trans_lt (by linarith))
  refine ⟨⟨a, ?_, ?_, ?_⟩⟩
  · exact ⟨fun Y => hw (.inr (f Y)), hV'⟩
  · intro Y
    change 1 / 2 ≤ ‖g.mean D.φ (q ∘ D.fill j) Y‖
    rw [D.fill_mean j hL hφ q Y]
    split
    · exact hq Y ‹_›
    · simp
      norm_num
  · intro z hz
    rw [D.ambientRaw_eq b θ j (readSites a z) (fun i => hz (a i)),
      D.ambientRaw_eq b θ j z hz]
    apply D.raw_agree b θ j
    · intro x hx
      change unitSpin (z (.inl (D.fill j x))) _ = unitSpin (z (.inl x)) _
      simp [RawData.fill, hx]
    · intro Y hY
      change unitSpin (z (.inr (f Y))) _ = unitSpin (z (.inr Y)) _
      simp [hfix Y hY]

theorem RawData.extended_eventually (D : RawData g n)
    (cτ : PassProfile (D.d.τ / 4) (D.d.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2))
    (b θ : ℝ) (j : g.TestLabel) (w : Joint g n) (hw : ∀ i, w i ≠ 0) :
    normalizedExtension (fun r : Config (g.X ⊕ g.Y) n =>
      D.A.extendedPass D.φ D.d cτ cm (passRadius D.M D.j₀ D.d.rcut) b θ D.S j
        (fun x => r (.inl x)) (fun Y => r (.inr Y))) =ᶠ[𝓝 w]
      (fun z => extendPass (ambientGuard (φ := D.φ) cτ cm
        (passRadius D.M D.j₀ D.d.rcut) j z) (D.ambientRaw b θ j z)) := by
  filter_upwards [nonzero_nhds hw] with z hz
  rw [normalizedExtension, dite_eq_left hz, Allocation.extendedPass,
    ambientGuard_eq cτ cm _ j z hz, D.ambientRaw_eq b θ j z hz]

theorem RawData.extended_smooth (D : RawData g n) (hd : D.d.Valid)
    (hL : 10 ≤ g.L) (hφ : IsBump D.φ)
    (hsize : 100 * (D.M + D.j₀ + D.d.rcut + 1) ≤ g.coarse)
    (cτ : PassProfile (D.d.τ / 4) (D.d.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2))
    (b θ : ℝ) (j : g.TestLabel) :
    ContDiffOn ℝ (↑(⊤ : ENat)) (normalizedExtension (fun r : Config (g.X ⊕ g.Y) n =>
      D.A.extendedPass D.φ D.d cτ cm (passRadius D.M D.j₀ D.d.rcut) b θ D.S j
        (fun x => r (.inl x)) (fun Y => r (.inr Y)))) (ambientChart Set.univ) := by
  intro w hw
  obtain ⟨hw, _⟩ := hw
  have hτ : 0 < D.d.τ := hd.2.2.2.2.1
  let G := ambientGuard (φ := D.φ) (n := n) cτ cm (passRadius D.M D.j₀ D.d.rcut) j
  have hG := ambientGuard_smooth (φ := D.φ) hτ cτ cm
    (passRadius D.M D.j₀ D.d.rcut) j w hw
  have he := D.extended_eventually cτ cm b θ j w hw
  apply ContDiffAt.contDiffWithinAt
  apply ContDiffAt.congr_of_eventuallyEq _ he
  by_cases hg : ∀ᶠ z in 𝓝 w, G z = 0
  · apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hg] with z hz
    simp [extendPass, hz, G]
  · obtain ⟨R⟩ := D.rawRead hd hL hφ hsize cτ cm b θ j w hw hg
    have hraw := D.ambientRaw_smooth hd b θ j (readSites R.map w)
      (fun i => hw (R.map i)) R.chart (fun Y => norm_ne_zero_iff.mp
        (by have := R.means Y; linarith))
    have hcomp := hraw.comp w (readSites R.map).contDiff.contDiffAt
    apply ((contDiffAt_const.sub hG).add (hG.mul hcomp)).congr_of_eventuallyEq
    filter_upwards [nonzero_nhds hw] with z hz
    change extendPass (G z) (D.ambientRaw b θ j z) =
      1 - G z + G z * D.ambientRaw b θ j (readSites R.map z)
    rw [R.agree z hz]
    rfl

end
end SigmaModel.CompactPass
