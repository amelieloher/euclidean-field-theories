module

public import SigmaModel.Defs.Cal.Setup
public import SigmaModel.Proofs.Hist.Rotation.Invariance
public import SigmaModel.Proofs.Stiff.ChainConditional

/-!
# Translations and rotations of the compact support
For `CalScalarLong`, P2:L4875–4876 and L5043. The translated or rotated field of a level of
the reference support lies in the support again, since the compact weight is invariant.
-/

public section

namespace SigmaModel.CalScalarLong

open MeasureTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal

variable {R n : ℕ}

/-- Translation of a field by `b`, as a measurable equivalence. -/
noncomputable def shiftEquiv (n : ℕ) (b : Site R R) :
    Config (Site R R) n ≃ᵐ Config (Site R R) n :=
  MeasurableEquiv.piCongrLeft (fun _ => Sph n) (Equiv.addRight b)

theorem shiftEquiv_apply (b : Site R R) (q : Config (Site R R) n) (x : Site R R) :
    shiftEquiv n b q x = q (x - b) := by
  obtain ⟨y, rfl⟩ := (Equiv.addRight b).surjective x
  unfold shiftEquiv
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  simp

theorem shiftEquiv_eq (b : Site R R) (q : Config (Site R R) n) :
    shiftEquiv n b q = fun x => q (x - b) :=
  funext (shiftEquiv_apply b q)

theorem preserving_shift [NeZero R] (b : Site R R) :
    MeasurePreserving (shiftEquiv n b) (productUnif (Site R R) n)
      (productUnif (Site R R) n) := by
  unfold productUnif shiftEquiv
  exact measurePreserving_piCongrLeft (fun _ => sphUnif n) (Equiv.addRight b)

theorem continuous_shift (b : Site R R) : Continuous (shiftEquiv n b) := by
  have h : ⇑(shiftEquiv n b) = fun q x => q (x - b) := funext (shiftEquiv_eq b)
  rw [h]
  exact continuous_pi fun x => continuous_apply (x - b)

theorem continuous_rot (a : Amb n ≃ₗᵢ[ℝ] Amb n) :
    Continuous (rotConfig a : Config (Site R R) n → Config (Site R R) n) := by
  unfold rotConfig rotSpin
  exact continuous_pi fun x =>
    (a.continuous.comp (continuous_subtype_val.comp (continuous_apply x))).subtype_mk _

/-- The bond translated back by `b`. -/
def bondShift (b : Site R R) : Bond R ≃ Bond R :=
  Equiv.prodCongr (Equiv.subRight b) (Equiv.refl _)

theorem tip_bondShift (b : Site R R) (e : Bond R) : (bondShift b e).tip = e.tip - b := by
  change e.1 - b + step R R e.2 = e.1 + step R R e.2 - b
  abel

theorem chord_shift (b : Site R R) (q : Config (Site R R) n) (e : Bond R) :
    chord (shiftEquiv n b q) e = chord q (bondShift b e) := by
  unfold chord
  rw [shiftEquiv_apply, shiftEquiv_apply, tip_bondShift]
  rfl

theorem chart_shift_iff (b : Site R R) {τ : ℝ} (q : Config (Site R R) n) :
    shiftEquiv n b q ∈ chart τ ↔ q ∈ chart τ := by
  refine ⟨fun h e => ?_, fun h e => ?_⟩
  · have h1 := h ((bondShift b).symm e)
    rwa [chord_shift, Equiv.apply_symm_apply] at h1
  · rw [chord_shift]
    exact h _

private theorem siteDist_sub (b x y : Site R R) : siteDist (x - b) (y - b) = siteDist x y := by
  unfold siteDist
  simp only [Prod.fst_sub, Prod.snd_sub, sub_sub_sub_cancel_right]

theorem V_shift [NeZero R] (t : Tests) (b : Site R R) (q : Config (Site R R) n) :
    t.V (shiftEquiv n b q) = t.V q := by
  unfold Tests.V
  simp only [chord_shift]
  congr 1
  exact Equiv.sum_comp (bondShift b) (fun e => t.B t.δ (chord q e))

theorem chi_shift [NeZero R] (t : Tests) (b : Site R R) (q : Config (Site R R) n)
    (x : Site R R) : t.χ (shiftEquiv n b q) x = t.χ q (x - b) := by
  unfold Tests.χ Tests.Ezero
  congr 2
  have hd : ∀ e : Bond R, bondDistance x e = bondDistance (x - b) (bondShift b e) := fun e => by
    unfold bondDistance
    rw [tip_bondShift]
    change _ = min (siteDist (x - b) (e.1 - b)) _
    rw [siteDist_sub, siteDist_sub]
  simp only [hd, chord_shift]
  exact Equiv.sum_comp (bondShift b) (fun e =>
    if bondDistance (x - b) e ≤ t.rcut then
      Real.exp (-t.rate * bondDistance (x - b) e) * chord q e ^ Compact.p *
        (1 - t.chordCut.f (chord q e)) else 0)

theorem compactWeight_shift [NeZero R] (t : Tests) (β : ℝ) (U : Config (Site R R) n → ℝ)
    (b : Site R R) (hU : ∀ q ∈ chart t.τ, U (shiftEquiv n b q) = U q)
    (q : Config (Site R R) n) :
    compactWeight t β U (shiftEquiv n b q) = compactWeight t β U q := by
  unfold compactWeight
  by_cases h : q ∈ chart t.τ
  · rw [ite_eq_left h, ite_eq_left ((chart_shift_iff b q).mpr h), hU q h, V_shift]
    simp only [chi_shift]
    congr 1
    exact Equiv.prod_comp (Equiv.subRight b) (fun x => t.χ q x)
  · rw [ite_eq_right h, ite_eq_right (mt (chart_shift_iff b q).mp h)]

theorem compactWeight_rot [NeZero R] (t : Tests) (β : ℝ) (U : Config (Site R R) n → ℝ)
    (a : Amb n ≃ₗᵢ[ℝ] Amb n) (hU : ∀ q ∈ chart t.τ, U (rotConfig a q) = U q)
    (q : Config (Site R R) n) :
    compactWeight t β U (rotConfig a q) = compactWeight t β U q := by
  unfold compactWeight
  by_cases h : q ∈ chart t.τ
  · rw [ite_eq_left h, ite_eq_left ((ChainConditional.chart_rotate_iff a).mpr h), hU q h]
    simp only [ChainConditional.chi_rotate, Tests.V, CompactPass.chord_rotate]
  · rw [ite_eq_right h, ite_eq_right (mt (ChainConditional.chart_rotate_iff a).mp h)]

/-- A continuous map which keeps the compact weight keeps the closed support. -/
theorem mapsTo_closure_pos {X : Type*} [TopologicalSpace X] (w : X → ℝ) (e : X → X)
    (he : Continuous e) (hw : ∀ q, w (e q) = w q) {V : X} (hV : V ∈ closure {q | 0 < w q}) :
    e V ∈ closure {q | 0 < w q} :=
  map_mem_closure he hV fun q hq => by
    change 0 < w (e q)
    rw [hw]
    exact hq

/-- The closed support lies in the chart of four times the radius. -/
theorem closure_pos_subset_chart [NeZero R] (t : Tests) (hτ : 0 < t.τ) (β : ℝ)
    (U : Config (Site R R) n → ℝ) :
    closure {q | 0 < compactWeight t β U q} ⊆ chart (4 * t.τ) := by
  have hc : IsClosed {q : Config (Site R R) n | ∀ e : Bond R, chord q e ≤ t.τ} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun e => isClosed_le ?_ continuous_const
    unfold chord
    fun_prop
  have h : closure {q | 0 < compactWeight t β U q} ⊆
      {q : Config (Site R R) n | ∀ e : Bond R, chord q e ≤ t.τ} := by
    refine closure_minimal (fun q hq => ?_) hc
    have hch : q ∈ chart t.τ := by
      by_contra h
      change 0 < compactWeight t β U q at hq
      unfold compactWeight at hq
      rw [ite_eq_right h] at hq
      exact lt_irrefl _ hq
    exact fun e => (hch e).le
  exact fun q hq e => (h hq e).trans_lt (by linarith)

end SigmaModel.CalScalarLong
