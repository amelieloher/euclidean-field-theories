module

public import KPZ.Proofs.Sec05.Contacts.Propagate
public import KPZ.Proofs.Sec05.Contacts.PiAffine
import KPZ.Proofs.Sec05.Contacts.Fill
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# From the weighted initial mass to a lower bound near the top time

Free heat comparison propagates the mass to the region missing the two
small disks. The Gaussian barriers fill the holes over the last time interval.
Time is measured from the initial slice.
-/

open Filter MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology

namespace KPZ.Contacts

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Regularity and inequality needed for free heat comparison. -/
@[expose] public def ContactHeatSuper (α : J → ℝ) (V : ℝ × (J → Plane) → ℝ) : Prop :=
  ContinuousOn V (Icc 0 (3 / 4) ×ˢ contactPiClosed (3 / 4)) ∧
  (∀ t ∈ Ioo 0 (3 / 4), ContDiffOn ℝ 2 (fun y => V (t, y)) (contactPiOpen (3 / 4))) ∧
  (∀ t ∈ Ioo 0 (3 / 4), ∀ y ∈ contactPiOpen (3 / 4), ∃ D : ℝ,
    HasDerivAt (fun s => V (s, y)) D t ∧ contactPiDiffusion α (fun z => V (t, z)) y ≤ D)

omit [Fintype J] [DecidableEq J] in
private theorem inner_disk_mono {r s : ℝ} (h : r ≤ s) :
    contactPiOpen (J := J) r ⊆ contactPiOpen s :=
  fun _ hx => contactPiOpen_mem.mpr fun j => (contactPiOpen_mem.mp hx j).trans_le h

omit [Fintype J] [DecidableEq J] in
private theorem closed_disk_mono {r s : ℝ} (h : r ≤ s) :
    contactPiClosed (J := J) r ⊆ contactPiClosed s :=
  fun _ hx => contactPiClosed_mem.mpr fun j => (contactPiClosed_mem.mp hx j).trans h

/-- After propagation and filling, the normalized lower bound is at least half the
propagated initial mass throughout the smaller cylinder. -/
public theorem contact_growth :
    ∃ c : ℝ, 0 < c ∧
      ∀ α : J → ℝ, (∀ j, α j ∈ Icc (1 / 4 : ℝ) 1) →
      ∀ B : (J → Plane) → J → Plane, ∀ i₁ i₂ : J, α i₁ = 1 → α i₂ = 1 →
      ∀ A u τ θ : ℝ, 0 ≤ A → 0 < u → τ ∈ Ioc 0 (1 / 4) →
      4 * A * τ ≤ 1 / 8 → 4 * u / Real.sqrt (τ / 2) ≤ 1 / 4 →
      θ ^ 2 ≤ τ / 2 → θ ≤ 1 / 2 → 4 * Fintype.card J * θ ^ 2 ≤ 1 / 8 →
      (∀ x ∈ contactPiOpen (1 / 2),
        -(1 / 4 : ℝ) ≤ ⟪(1 / 2 : ℝ) • B x i₁, x i₁⟫ ∧
        -(1 / 4 : ℝ) ≤ ⟪(1 / 2 : ℝ) • B x i₂, x i₂⟫ ∧
        (∑ j, (4 * α j + 2 * ⟪B x j, x j⟫)) ≤ A) →
      ∀ H : (J → Plane) → ℝ, (∀ y ∈ contactPiClosed (3 / 4), 0 < H y) →
      ∀ W : ℝ × (J → Plane) → ℝ, ContinuousOn W (Icc 0 (3 / 4) ×ˢ contactPiClosed (3 / 4)) →
      (∀ q ∈ Icc 0 (3 / 4) ×ˢ contactPiClosed (3 / 4), 0 ≤ W q) →
      ContactPiSolution α B (Ioo 0 (3 / 4)) (contactPiOpen (3 / 4)) W →
      ContactHeatSuper α (fun q => H q.2 * W q) →
      ∀ ψ : (J → Plane) → ℝ, Continuous ψ →
      (∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1) →
      (∀ y, ψ y ≠ 0 → ∀ j, ‖y j‖ ≤ 1 / 2) →
      ∀ R : ℝ, 0 < R →
      (∀ x ∈ contactPiClosed (1 / 2), u ≤ ‖x i₁‖ → u ≤ ‖x i₂‖ →
        ∀ y, ψ y ≠ 0 → H x ≤ R * H y) →
      ∀ q ∈ Icc (3 / 4 - θ ^ 2) (3 / 4) ×ˢ contactPiClosed θ,
        c / R * (∫ y in contactPiClosed (9 / 16), ψ y * W (0, y)) ≤ W q := by
  obtain ⟨c, hc, hprop⟩ := contact_propagate (J := J)
  refine ⟨c / 2, half_pos hc, ?_⟩
  intro α hα B i₁ i₂ hα₁ hα₂ A u τ θ hA hu hτ hAτ huτ hθ hθ₁ hsize hB H hH
    W hW hWn hSol hSuper ψ hψ hψb hψs R hR hratio q hq
  let t₀ : ℝ := 3 / 4 - τ
  let M := c / R * (∫ y in contactPiClosed (9 / 16), ψ y * W (0, y))
  have hq' : q ∈ Icc 0 (3 / 4) ×ˢ contactPiClosed (3 / 4) :=
    ⟨⟨by linarith only [hq.1.1, hθ, hτ.2], hq.1.2⟩,
      closed_disk_mono (hθ₁.trans (by norm_num)) hq.2⟩
  have he : c / 2 / R * (∫ y in contactPiClosed (9 / 16), ψ y * W (0, y)) = M / 2 := by
    unfold M
    ring
  rw [he]
  by_cases hm : 0 < M
  swap
  · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hm) (by norm_num)).trans (hWn q hq')
  have hinit (x : J → Plane) (hx : x ∈ contactPiClosed (1 / 2))
      (h₁ : u ≤ ‖x i₁‖) (h₂ : u ≤ ‖x i₂‖) : M ≤ W (t₀, x) := by
    have ht₀ : t₀ ∈ Icc (1 / 2 : ℝ) (3 / 4) :=
      ⟨by dsimp [t₀]; linarith only [hτ.2], by dsimp [t₀]; linarith only [hτ.1]⟩
    exact hprop α hα H W hH hW hWn hSuper.1 hSuper.2.1 hSuper.2.2
      ψ hψ hψb hψs t₀ ht₀ x hx R hR (hratio x hx h₁ h₂)
  let W' (p : ℝ × (J → Plane)) := M⁻¹ * W (t₀ + p.1, p.2)
  have htime (s : ℝ) (hs : s ∈ Icc 0 τ) : t₀ + s ∈ Icc 0 (3 / 4) := by
    exact ⟨by dsimp [t₀]; linarith only [hτ.2, hs.1], by dsimp [t₀]; linarith only [hs.2]⟩
  have htime' (s : ℝ) (hs : s ∈ Ioo 0 τ) : t₀ + s ∈ Ioo 0 (3 / 4) := by
    exact ⟨by dsimp [t₀]; linarith only [hτ.2, hs.1], by dsimp [t₀]; linarith only [hs.2]⟩
  have hW' : ContinuousOn W' (Icc 0 τ ×ˢ contactPiClosed (1 / 2)) := by
    have hmap : Continuous (fun p : ℝ × (J → Plane) => (t₀ + p.1, p.2)) := by fun_prop
    exact continuousOn_const.mul (hW.comp hmap.continuousOn (fun p hp =>
      ⟨htime p.1 hp.1, closed_disk_mono (by norm_num) hp.2⟩))
  have hSolved := contactPiSolution_affine (contactPiOpen_isOpen _) hSol 0 M⁻¹
  have hn : ∀ p ∈ Icc 0 τ ×ˢ contactPiClosed (1 / 2), 0 ≤ W' p :=
    fun p hp => mul_nonneg (inv_nonneg.mpr hm.le)
      (hWn (t₀ + p.1, p.2) ⟨htime p.1 hp.1, closed_disk_mono (by norm_num) hp.2⟩)
  have hfill := contactFill_le (fun j => (by norm_num : (0 : ℝ) ≤ 1 / 4).trans (hα j).1)
    (B := fun _ => B) hu hA hα₁ hα₂ (fun _ _ => hB) hW' hn
  have hfill' : ∀ p ∈ Icc 0 τ ×ˢ contactPiClosed (1 / 2), contactFill u A p.1 i₁ i₂ p.2 ≤ W' p := by
    apply hfill
    · intro x hx h₁ h₂
      change 1 ≤ M⁻¹ * W (t₀ + 0, x)
      rw [add_zero, inv_mul_eq_div, le_div_iff₀ hm, one_mul]
      exact hinit x hx h₁ h₂
    · intro s hs
      simpa only [zero_add] using
        (hSolved.1 _ (htime' s hs)).mono (inner_disk_mono (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4))
    · intro s hs x hx
      have hh := hSolved.2 _ (htime' s hs) x (inner_disk_mono (by norm_num) hx)
      have hd : HasDerivAt (fun v => t₀ + v) 1 s := by
        simpa only [id_eq] using (hasDerivAt_id s).const_add t₀
      refine ⟨_, ?_, le_rfl⟩
      have hc' := hh.comp s hd
      change HasDerivAt ((fun v => M⁻¹ * W (v, x)) ∘ (t₀ + ·)) _ s
      simpa only [zero_add, mul_one, W'] using hc'
  let s := q.1 - t₀
  have hs : s ∈ Icc (τ / 2) τ := by
    have hl := hq.1.1
    have hh := hq.1.2
    exact ⟨by dsimp [s, t₀]; linarith only [hl, hθ], by dsimp [s, t₀]; linarith only [hh]⟩
  have hp : (s, q.2) ∈ Icc 0 τ ×ˢ contactPiClosed (1 / 2) :=
    ⟨⟨(half_pos hτ.1).le.trans hs.1, hs.2⟩, closed_disk_mono hθ₁ hq.2⟩
  have hh := (contactFill_half hu hA hτ.1 hAτ huτ hsize hs i₁ i₂ hq.2).trans (hfill' (s, q.2) hp)
  change 1 / 2 ≤ M⁻¹ * W (t₀ + s, q.2) at hh
  rw [show t₀ + s = q.1 by dsimp [s]; ring, Prod.eta, inv_mul_eq_div] at hh
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    (by linarith only [(le_div_iff₀ hm).mp hh])

end KPZ.Contacts
