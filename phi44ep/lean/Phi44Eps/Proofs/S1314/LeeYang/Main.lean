module

public import Phi44Eps.Statements.S1314.UniformField
import Phi44Eps.Proofs.Foundations.Pressure.Main
import Phi44Eps.Proofs.S1314.LeeYang.Calculus
import Phi44Eps.Proofs.S1314.LeeYang.Finite
import Phi44Eps.Proofs.S1314.LeeYang.Volumes
import Phi44Eps.Proofs.S1314.UniformField.Monotone
import Phi44Eps.Proofs.S1314.UniformField.TorusMatrix
import Phi44Eps.Proofs.S1314.UniformField.TorusPressure

/-!
# The magnetisation is the derivative of the pressure

Target `magnetisationDerivative : Phi44Eps.MagnetisationDerivative.Stmt`; paper `paper/phi44eps.tex`, e.magn.mean, line 4646.

In a finite volume the mean per site does not decrease in `h` and is the derivative of `|Q|⁻¹ log Z(h)`. So the increments of the latter from `h` to `h' ≥ h` lie between `(h'-h) m(h)` and
`(h'-h) m(h')`. In the cubes `m(h) → M_R(λ,h)`, so the pressure satisfies the same bounds with `M_R`. The function `M_R` is continuous on `(0,∞)`, because it does not decrease and its
quotient by `h` does not increase; so it is the derivative of the pressure. The tori have the same pressure, and a limit with a continuous derivative forces the monotone derivatives
to converge.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace UniformLeeYang

open UniformField

variable {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} {R : ℝ≥0∞}

open Classical in
/-- The mass that stays in the matrix of the pressure. -/
private noncomputable def matrixMass (g : ℝ≥0∞) (lam : ℝ) : ℝ := if g = ⊤ then 0 else lam

private theorem matrixMass_of_ne (hg : g ≠ ⊤) (lam : ℝ) : matrixMass g lam = lam := by simp [matrixMass, hg]

/-- The increments of the pressure in the box `[-n,n]³`. -/
private theorem box_increment (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (n : ℕ) {h h' : ℝ} (h0 : 0 ≤ h) (hh : h ≤ h') :
    let m := fun h : ℝ => (#(box n) : ℝ)⁻¹ * ∑ x, fieldMean (ferroLaw g (-lam) (kernelMatrix (cutInteraction ε lam R) (box n)) fun _ => h) x
    (h' - h) * m h ≤ boxPressure ε g lam (cutKernelTop ε R) h' n - boxPressure ε g lam (cutKernelTop ε R) h n ∧
      boxPressure ε g lam (cutKernelTop ε R) h' n - boxPressure ε g lam (cutKernelTop ε R) h n ≤ (h' - h) * m h' := by
  have hF := isFerromagnetic_kernelMatrix (isInteractionKernel_cutInteraction hε (matrixMass g lam) hR) (box n)
  have hc : (0 : ℝ) ≤ (#(box n) : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have h1 := volume_increment hgb hF hc h0 hh
  have h2 (k : ℝ) : ferroLaw g (-lam) (kernelMatrix (cutInteraction ε (matrixMass g lam) R) (box n)) (fun _ => k) =
      ferroLaw g (-lam) (kernelMatrix (cutInteraction ε lam R) (box n)) fun _ => k := by
    refine ferroLaw_congr_diagonal hgb (fun hg => by rw [matrixMass_of_ne hg]) (fun x y hxy => ?_) _
    have : (x.1 - y.1 : Site) ≠ 0 := sub_ne_zero.2 fun h => hxy (Subtype.ext h)
    simp only [kernelMatrix, cutInteraction, interactionKernel, this, ite_false]
  simp only [h2, ← log_ferroPartition hgb.1] at h1
  exact h1

/-- The increments of the pressure on the torus, with the mean of the spin at `0`. -/
private theorem torus_increment (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (N : ℕ+) {h h' : ℝ} (h0 : 0 ≤ h) (hh : h ≤ h') :
    (h' - h) * fieldMean (torusCutLawTop N ε g lam R fun _ => h) 0 ≤ Phi44Eps.torusPressure N ε g lam R h' - Phi44Eps.torusPressure N ε g lam R h ∧
      Phi44Eps.torusPressure N ε g lam R h' - Phi44Eps.torusPressure N ε g lam R h ≤ (h' - h) * fieldMean (torusCutLawTop N ε g lam R fun _ => h') 0 := by
  have hF := isFerromagnetic_torusCutInteraction (N := N) hε (matrixMass g lam) hR
  have hc : (0 : ℝ) ≤ (((N : ℕ) : ℝ) ^ 3)⁻¹ := by positivity
  have h1 := volume_increment hgb hF hc h0 hh
  have h2 (k : ℝ) : ferroLaw g (-lam) (torusCutInteraction N ε (matrixMass g lam) R) (fun _ => k) = torusCutLawTop N ε g lam R fun _ => k := by
    refine ferroLaw_congr_diagonal hgb (fun hg => by rw [matrixMass_of_ne hg, torusCutInteraction]) (fun x y hxy => ?_) _
    simp only [torusCutInteraction, torusMatrix, hxy, ite_false]
  have h3 (k : ℝ) : (((N : ℕ) : ℝ) ^ 3)⁻¹ * ∑ x, fieldMean (torusCutLawTop N ε g lam R fun _ => k) x = fieldMean (torusCutLawTop N ε g lam R fun _ => k) 0 :=
    sum_torus_mean N ε g lam _ k
  simp only [h2, h3, ← log_ferroPartition hgb.1] at h1
  exact h1

end UniformLeeYang

open UniformField UniformLeeYang

/-- **The magnetisation is the derivative of the pressure** (e.magn.mean, line 4646). -/
theorem magnetisationDerivative : Phi44Eps.MagnetisationDerivative.Stmt := by
  intro ε hε0 hε1 g lam hgb R hR
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hε0, hε1⟩
  have hD : IsCutoff ε (cutKernelTop ε R) := isCutoff_iff.2 ⟨R, hR, rfl⟩
  have hJ : IsInteractionKernel (cutInteraction ε lam R) := isInteractionKernel_cutInteraction hε lam hR
  have hM := uniformFieldMonotone ε hε0 hε1 g lam hgb _ hD
  have hcont : ContinuousOn (magnetisation ε g lam (cutKernelTop ε R)) (Set.Ioi 0) := continuousOn_of_mono_div_anti fun h h' hh hle => (hM h hh).2.1 h' hle
  -- the limits over the cubes
  have hp {h : ℝ} (hh : 0 ≤ h) : Tendsto (boxPressure ε g lam (cutKernelTop ε R) h) atTop (𝓝 (pressure ε g lam (cutKernelTop ε R) h)) :=
    pressureExists ε g lam h _ hε0 hε1 hgb.1 (fun ht => neg_pos.1 (hgb.2 ht)) hh hD
  have hm {h : ℝ} (hh : 0 ≤ h) : Tendsto (fun n : ℕ => (#(box n) : ℝ)⁻¹ * ∑ x, fieldMean (ferroLaw g (-lam) (kernelMatrix (cutInteraction ε lam R) (box n)) fun _ => h) x)
      atTop (𝓝 (magnetisation ε g lam (cutKernelTop ε R) h)) := tendsto_box_mean hgb hJ hh
  have hinc : ∀ h h', 0 < h → h ≤ h' → (h' - h) * magnetisation ε g lam (cutKernelTop ε R) h ≤
        pressure ε g lam (cutKernelTop ε R) h' - pressure ε g lam (cutKernelTop ε R) h ∧
      pressure ε g lam (cutKernelTop ε R) h' - pressure ε g lam (cutKernelTop ε R) h ≤ (h' - h) * magnetisation ε g lam (cutKernelTop ε R) h' := by
    intro h h' hh hle
    have hh' := hh.le.trans hle
    have hsub := (hp hh').sub (hp hh.le)
    exact ⟨le_of_tendsto_of_tendsto' ((hm hh.le).const_mul _) hsub fun n => (box_increment hε hgb hR n hh.le hle).1,
      le_of_tendsto_of_tendsto' hsub ((hm hh').const_mul _) fun n => (box_increment hε hgb hR n hh.le hle).2⟩
  have hzero : ∀ h, 0 < h → 0 ≤ pressure ε g lam (cutKernelTop ε R) h - pressure ε g lam (cutKernelTop ε R) 0 ∧
      pressure ε g lam (cutKernelTop ε R) h - pressure ε g lam (cutKernelTop ε R) 0 ≤ h * magnetisation ε g lam (cutKernelTop ε R) h := by
    intro h hh
    have hsub := (hp hh.le).sub (hp le_rfl)
    refine ⟨ge_of_tendsto' hsub fun n => le_trans ?_ (box_increment hε hgb hR n le_rfl hh.le).1, le_of_tendsto_of_tendsto' hsub ((hm hh.le).const_mul _) fun n => ?_⟩
    · have h1 := sum_nonneg fun x (_ : x ∈ univ) => fieldMean_nonneg hgb (isFerromagnetic_kernelMatrix hJ (box n)) x le_rfl
      exact mul_nonneg (sub_nonneg.2 hh.le) (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) h1)
    · have h1 := (box_increment hε hgb hR n le_rfl hh.le).2
      rwa [sub_zero] at h1
  refine ⟨continuousOn_of_increment hinc hcont (fun h hh h' _ hle => ((hM h hh).2.1 h' hle).1) hzero, hcont, fun h hh => ⟨hasDerivAt_of_increment hinc hcont hh, ?_⟩⟩
  exact tendsto_of_increment (fun N s t hs hst => torus_increment hε hgb hR N hs.le hst)
    (fun s hs => Phi44Eps.Proofs.torusPressure ε hε0 hε1 g lam hgb R hR s hs.le) hinc hcont hh

end Phi44Eps.Proofs
