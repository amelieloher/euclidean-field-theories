module

public import SigmaModel.Defs.FieldLimit.Drift
public import SigmaModel.Proofs.FieldLimit.Coupling.ProfileMap
public import SigmaModel.Proofs.FieldLimit.DriftPatch.Geometry
public import SigmaModel.Proofs.Mass.AngleMoments.Geometry
public import SigmaModel.Proofs.FieldLimit.DriftPatch.Generator
import all SigmaModel.Proofs.Bg.Process.Torus.Existence

/-! Smoothness and support of the shifted field, L7898, L7995 and L8056. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldDyadicDrift

variable {n L k R : ℕ} [NeZero L] [NeZero R]
  {ρ : ℝ → ℝ} {c m : ℝ} {S : ℕ → ℝ} {ζ h f : E2 → ℝ}

omit [NeZero R] in
theorem shifted_field_sum (o : Lattice) (w : Lattice →₀ ℝ)
    (hw : (w : Lattice → ℝ) = fieldWeight m⁻¹ (fieldLocalize ζ h m f))
    (q : Site R R → Amb n) :
    fieldSmoothAmbient (n := n) (L := L) ρ c S k m ζ h f
      (fun x => q (fieldCorner R R (L^k) o + x)) =
      Real.sqrt (S k) • ∑ z ∈ w.support, w z •
        mobDirection (L := L) ρ c S k (fun x =>
          q (mobSite (fieldCorner R R (L^k) (o+z)) x)) := by
  unfold fieldSmoothAmbient
  rw [← hw, tsum_eq_sum (s := w.support) (fun z hz => by
    rw [Finsupp.notMem_support_iff.mp hz, zero_smul])]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  apply congrArg (mobDirection (n := n) (L := L) ρ c S k)
  funext x
  rw [FieldDriftPatchAux.fieldCorner_add]
  simp [mobSite, add_assoc]

theorem shifted_coordinate (o : Lattice) (w : Lattice →₀ ℝ)
    (hw : (w : Lattice → ℝ) = fieldWeight m⁻¹ (fieldLocalize ζ h m f))
    (hy : ContDiff ℝ (⊤ : ℕ∞) (mobDirection (n := n) (L := L) ρ c S k))
    (Q : Finset (Site R R))
    (hs : ∀ z ∈ w.support, square (fieldCorner R R (L^k) (o+z)) (L^k) ⊆ Q)
    (i : Fin n) :
    let Y := fun (q : Site R R → Amb n) =>
      fieldSmoothAmbient (L := L) ρ c S k m ζ h f (fun x => q (fieldCorner R R (L^k) o + x))
    let F := fun q => Y q i
    ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ q x, x ∉ Q → ∀ j, fieldGradient F q (fun _ => (x,j)) = 0 := by
  classical
  intro Y F
  let e (z : w.support) (v : MobOffset (L^k)) : Q :=
    ⟨mobSite (fieldCorner R R (L^k) (o+z.val)) v,
      hs z z.property (MassAngleMoments.mobSite_mem_square _ _)⟩
  let G : (Q → Amb n) → ℝ := fun u => (Real.sqrt (S k) •
    ∑ z : w.support, w z • mobDirection (L := L) ρ c S k (fun v => u (e z v)) : Amb n) i
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := by
    change ContDiff ℝ (⊤ : ℕ∞) (⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘
      fun u : Q → Amb n => Real.sqrt (S k) • ∑ z : w.support,
        w z • mobDirection (L := L) ρ c S k (fun v => u (e z v)))
    apply (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
    apply ContDiff.const_smul
    apply ContDiff.sum
    intro z _
    apply ContDiff.const_smul
    exact hy.comp (contDiff_pi.mpr fun v => contDiff_apply ℝ (Amb n) (e z v))
  let P : (Site R R → Amb n) →L[ℝ] (Q → Amb n) := ContinuousLinearMap.pi
    (fun x => ContinuousLinearMap.proj x.val)
  have hF : F = G ∘ P := by
    funext q
    unfold F Y G
    rw [shifted_field_sum (ρ := ρ) (c := c) (S := S) o w hw]
    change (Real.sqrt (S k) • ∑ z ∈ w.support, w z •
      mobDirection (L := L) ρ c S k (fun x =>
        q (mobSite (fieldCorner R R (L^k) (o+z)) x)) : Amb n) i =
      (Real.sqrt (S k) • ∑ z : w.support, w z •
        mobDirection (L := L) ρ c S k (fun x =>
          q (mobSite (fieldCorner R R (L^k) (o+z.val)) x)) : Amb n) i
    rw [Finset.sum_subtype w.support (fun _ => Iff.rfl)]
  rw [hF]
  refine ⟨hG.comp P.contDiff, ?_⟩
  intro q x hx j
  unfold fieldGradient FormCalc.oneArr
  rw [((hG.differentiable (by simp) (P (ambient q))).hasFDerivAt.comp _
    P.hasFDerivAt).fderiv]
  change (fderiv ℝ G (P (ambient q))) (P (FormCalc.frame q (x,j))) = 0
  have he : P (FormCalc.frame q (x,j)) = 0 := by
    funext y
    have hxy : y.val ≠ x := fun h => hx (h ▸ y.property)
    simp [P, FormCalc.frame, FormCalc.ambFrame, hxy]
  rw [he, map_zero]

theorem energy_law_eq (β : ℝ) (V : (Site R R → Amb n) → ℝ)
    (hV : ∀ q, V (ambient q) = torusEnergy β q) :
    torusLaw β R R n = Bg.spinEnergyLaw V := by
  rw [Bg.TorusProcessExists.torusLaw_eq_gibbs β R n]
  unfold Bg.spinEnergyLaw
  congr 2
  funext q
  change ENNReal.ofReal (Real.exp (-FieldDriftPatchAux.torusPotential β R n (ambient q))) =
    ENNReal.ofReal (Real.exp (-V (ambient q)))
  rw [FieldDriftPatchAux.torusPotential_eq β q, hV q]

end SigmaModel.FieldDyadicDrift
