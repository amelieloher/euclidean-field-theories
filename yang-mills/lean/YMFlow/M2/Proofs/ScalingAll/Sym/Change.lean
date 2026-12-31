module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Group.Measure
public import YMFlow.M1.Defs.Family
public import YMFlow.M1.Defs.Fourier
public import YMFlow.Defs.Field
public import YMFlow.Lib.LatticeSym.LatticeSym01

/-!
# The change of variables `q ↦ σq` on `[-π,π]⁴`

The action of a point symmetry on momenta preserves Lebesgue measure and the box `[-π,π]⁴`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

theorem ap_apply_real (σ : PointSym) (q : Dir → ℝ) (b : Dir) :
    Lib.LatticeSym.ap σ q b = (if σ.2 b then -1 else 1) * q (σ.1.symm b) := Lib.LatticeSym.ap_def σ q b

theorem continuous_ap (σ : PointSym) : Continuous (Lib.LatticeSym.ap σ : (Dir → ℝ) → Dir → ℝ) := by
  refine continuous_pi fun b => ?_
  simp_rw [ap_apply_real]
  exact continuous_const.mul (continuous_apply _)

/-- The action on momenta as a measurable equivalence. -/
def apEquiv (σ : PointSym) : (Dir → ℝ) ≃ᵐ (Dir → ℝ) where
  toFun := Lib.LatticeSym.ap σ
  invFun := Lib.LatticeSym.ap (inversePointSym σ)
  left_inv q := Lib.LatticeSym.ap_ap_inv σ q
  right_inv q := Lib.LatticeSym.ap_inv_ap σ q
  measurable_toFun := (continuous_ap σ).measurable
  measurable_invFun := (continuous_ap _).measurable

theorem sgnR_preserving (s : Bool) :
    MeasurePreserving (fun t : ℝ => (if s then -1 else 1) * t) volume volume := by
  cases s
  · have : (fun t : ℝ => (if false = true then -1 else 1) * t) = id := by funext t; simp
    rw [this]; exact MeasurePreserving.id _
  · simpa using Measure.measurePreserving_neg (volume : Measure ℝ)

theorem ap_preserving (σ : PointSym) : MeasurePreserving (Lib.LatticeSym.ap σ : (Dir → ℝ) → Dir → ℝ) volume volume := by
  have h1 := volume_measurePreserving_piCongrLeft (fun _ : Dir => ℝ) σ.1
  have h2 := measurePreserving_pi (fun _ : Dir => (volume : Measure ℝ)) (fun _ : Dir => volume)
    (fun b => sgnR_preserving (σ.2 b))
  have h3 := h2.comp h1
  have he : (Lib.LatticeSym.ap σ : (Dir → ℝ) → Dir → ℝ) =
      (fun a b => (if σ.2 b then -1 else 1) * a b) ∘ MeasurableEquiv.piCongrLeft (fun _ : Dir => ℝ) σ.1 := by
    funext q b
    simp [ap_apply_real, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rw [he]
  simpa [volume_pi] using h3

theorem preimage_ap_kbox (σ : PointSym) : (Lib.LatticeSym.ap σ : (Dir → ℝ) → Dir → ℝ) ⁻¹' kbox = kbox := by
  ext q
  simp only [Set.mem_preimage, kbox, Set.mem_Icc, Pi.le_def]
  have key : ∀ x : ℝ, (-Real.pi ≤ x ∧ x ≤ Real.pi) ↔ |x| ≤ Real.pi := fun x => by
    rw [abs_le]
  have ha : ∀ b, |Lib.LatticeSym.ap σ q b| = |q (σ.1.symm b)| := fun b => by
    rw [ap_apply_real]; split_ifs <;> simp
  constructor
  · rintro ⟨h1, h2⟩
    have hq : ∀ a, |q a| ≤ Real.pi := fun a => by
      have := (key _).1 ⟨h1 (σ.1 a), h2 (σ.1 a)⟩
      rwa [ha, Equiv.symm_apply_apply] at this
    exact ⟨fun a => ((key _).2 (hq a)).1, fun a => ((key _).2 (hq a)).2⟩
  · rintro ⟨h1, h2⟩
    have hq : ∀ b, |Lib.LatticeSym.ap σ q b| ≤ Real.pi := fun b => by
      rw [ha]; exact (key _).1 ⟨h1 _, h2 _⟩
    exact ⟨fun b => ((key _).2 (hq b)).1, fun b => ((key _).2 (hq b)).2⟩

/-- **Change of variables**: `∫_{[-π,π]⁴} g(σq) dq = ∫_{[-π,π]⁴} g(q) dq`. -/
theorem integral_kbox_ap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (σ : PointSym)
    (g : (Dir → ℝ) → E) : ∫ q in kbox, g (Lib.LatticeSym.ap σ q) = ∫ q in kbox, g q := by
  have h := (ap_preserving σ).setIntegral_preimage_emb (apEquiv σ).measurableEmbedding g kbox
  rw [preimage_ap_kbox] at h
  exact h

end YMFlow.M2.Proofs.ScalingAll
