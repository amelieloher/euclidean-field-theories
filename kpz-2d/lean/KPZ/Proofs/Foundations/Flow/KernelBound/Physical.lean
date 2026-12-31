module

public import KPZ.Proofs.Foundations.Flow.KernelBound.ProfileJets
public import KPZ.Proofs.Foundations.Flow.KernelBound.Version
public import KPZ.Statements.Transform
import KPZ.Proofs.Foundations.Flow.KernelBound.TorusHeat
import KPZ.Proofs.Foundations.Flow.KernelBound.Periodicity
import KPZ.Proofs.Foundations.Weight.Lattice

/-!
# Endpoint coordinates and global bounds

The centered lattice cell fits inside a shifted coordinate box. Periodicity
extends the value and derivative estimates from the centered representatives.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Foundations.KernelProof

variable {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {ξ : NoiseSpace l → Ω → ℝ}

/-- The radius of a coordinate box covering the centered cell of each endpoint. -/
@[expose] def coordRadius (l : ℝ≥0∞) : ℝ :=
  1 + ‖endpoints.symm.toContinuousLinearMap‖ * l.toReal

/-- Coordinates of a physical endpoint pair in the shifted coordinate chart. -/
@[expose] def boxCoords (R : ℝ) (z : Plane × Plane) : Fin 4 → ℝ :=
  endpoints.symm z + fun _ => R

/-- The factor compensating for the operator norm of the coordinate change. -/
@[expose] def coordScale (j : ℕ) : ℝ := max 1 ‖endpoints.symm.toContinuousLinearMap‖ ^ j

/-- The centered representative of each endpoint is in the box. -/
theorem centered_mem_box (hl : 0 < l.toReal) (z : Plane × Plane) :
    boxCoords (coordRadius l) (torusRep l z.1, torusRep l z.2) ∈
      Icc (0 : Fin 4 → ℝ) (fun _ => 2 * coordRadius l) := by
  let w := (torusRep l z.1, torusRep l z.2)
  have hw : ‖w‖ ≤ l.toReal := by
    rw [Prod.norm_def, max_le_iff]
    exact ⟨norm_centered_le hl z.1, norm_centered_le hl z.2⟩
  have hn : ‖endpoints.symm w‖ ≤ coordRadius l := by
    calc
      _ ≤ ‖endpoints.symm.toContinuousLinearMap‖ * ‖w‖ :=
        endpoints.symm.toContinuousLinearMap.le_opNorm w
      _ ≤ ‖endpoints.symm.toContinuousLinearMap‖ * l.toReal :=
        mul_le_mul_of_nonneg_left hw (norm_nonneg _)
      _ ≤ _ := le_add_of_nonneg_left zero_le_one
  have hi (i : Fin 4) : |endpoints.symm w i| ≤ coordRadius l := by
    exact (norm_le_pi_norm _ i).trans hn
  constructor
  · intro i
    change 0 ≤ endpoints.symm w i + coordRadius l
    linarith [(abs_le.mp (hi i)).1]
  · intro i
    change endpoints.symm w i + coordRadius l ≤ 2 * coordRadius l
    linarith [(abs_le.mp (hi i)).2]

/-- The distance between endpoints on the box is bounded uniformly. -/
theorem displacement_le_of_mem_box {R : ℝ} (hR : 0 ≤ R) {z : Fin 4 → ℝ}
    (hz : z ∈ Icc (0 : Fin 4 → ℝ) (fun _ => 2 * R)) :
    ‖(endpoints (z - fun _ => R)).2 - (endpoints (z - fun _ => R)).1‖ ≤
      2 * ‖endpoints.toContinuousLinearMap‖ * R := by
  have hnorm : ‖z - fun _ => R‖ ≤ R := by
    apply (pi_norm_le_iff_of_nonneg hR).2
    intro i
    change |z i - R| ≤ R
    have hlo : 0 ≤ z i := hz.1 i
    have hhi : z i ≤ 2 * R := hz.2 i
    exact abs_le.2 ⟨by linarith, by linarith⟩
  let w := endpoints (z - fun _ => R)
  have hw : ‖w‖ ≤ ‖endpoints.toContinuousLinearMap‖ * R :=
    (endpoints.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
  have h₁ : ‖w.1‖ ≤ ‖w‖ := le_max_left _ _
  have h₂ : ‖w.2‖ ≤ ‖w‖ := le_max_right _ _
  exact (norm_sub_le _ _).trans (by change ‖w.2‖ + ‖w.1‖ ≤ _; nlinarith)

/-- Transport the derivative bounds from endpoint coordinates. -/
theorem norm_iteratedFDeriv_boxCoords_le (j : ℕ) {f : (Fin 4 → ℝ) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (R : ℝ) (z : Plane × Plane) {i : ℕ} (hi : i ≤ j) :
    ‖iteratedFDeriv ℝ i (fun x => f (boxCoords R x)) z‖ ≤
      coordScale j * ‖iteratedFDeriv ℝ i f (boxCoords R z)‖ := by
  let g (x : Fin 4 → ℝ) := f (x + fun _ => R)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hf.comp (contDiff_id.add contDiff_const)
  let L := endpoints.symm.toContinuousLinearMap
  change ‖iteratedFDeriv ℝ i (g ∘ L) z‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hg z (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change ‖iteratedFDeriv ℝ i (fun x => f (x + fun _ => R)) (L z)‖ * ‖L‖ ^ i ≤ _
  rw [iteratedFDeriv_comp_add_right, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 ‖L‖) i).trans
    (pow_le_pow_right₀ (le_max_left 1 ‖L‖) hi)

/-- Continuous kernel versions inherit both lattice periods simultaneously. -/
theorem ae_periodic_kernel_version (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : Measurable (Function.uncurry ξ)) (s t : ℝ) {K : Ω → Plane × Plane → ℝ}
    (hc : ∀ᵐ ω ∂P, Continuous (K ω))
    (hK : ∀ z, ∀ᵐ ω ∂P, 0 ≤ K ω z ∧
      ENNReal.ofReal (K ω z) = torusKernel η d v ξ s t z ω) :
    ∀ᵐ ω ∂P, ∀ a b : lattice l, (fun z => K ω (z + ((a : Plane), (b : Plane)))) = K ω := by
  let : Countable (lattice l) := (countable_range _).to_subtype
  refine ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
  let w : Plane × Plane := (a, b)
  refine ae_continuous_eq (hc.mono fun _ h => h.comp (continuous_id.add continuous_const)) hc
    (fun z => ?_)
  filter_upwards [hK (z + w), hK z] with ω h₁ h₂
  apply (ENNReal.ofReal_eq_ofReal_iff h₁.1 h₂.1).mp
  rw [h₁.2, h₂.2]
  change torusKernel η d v ξ s t (z.1 + a, z.2 + b) ω = _
  rw [torusKernel_add_left, torusKernel_add_right hd hv hl hξ]

/-- A periodic version extends the bounds on the centered representatives to every endpoint. -/
theorem global_bounds_of_centered {K : Plane × Plane → ℝ} {j : ℕ} {A : ℝ}
    (hp : ∀ a b : lattice l, (fun z => K (z + ((a : Plane), (b : Plane)))) = K)
    (hcenter : ∀ z : Plane × Plane, A⁻¹ ≤ K (torusRep l z.1, torusRep l z.2) ∧
      ∀ i ≤ j, ‖iteratedFDeriv ℝ i K (torusRep l z.1, torusRep l z.2)‖ ≤ A) :
    ∀ z, A⁻¹ ≤ K z ∧ ∀ i ≤ j, ‖iteratedFDeriv ℝ i K z‖ ≤ A := by
  intro z
  let a : lattice l := ⟨torusRep l z.1 - z.1, WeightAux.torusRep_sub_mem l z.1⟩
  let b : lattice l := ⟨torusRep l z.2 - z.2, WeightAux.torusRep_sub_mem l z.2⟩
  have he : z + ((a : Plane), (b : Plane)) = (torusRep l z.1, torusRep l z.2) := by
    ext1 <;> simp only [Prod.fst_add, Prod.snd_add, a, b, add_sub_cancel]
  have h := hcenter z
  rw [← he] at h
  refine ⟨?_, fun i hi => ?_⟩
  · have hval : K (z + ((a : Plane), (b : Plane))) = K z := congrFun (hp a b) z
    rw [← hval]
    exact h.1
  · have hh := h.2 i hi
    rw [← iteratedFDeriv_comp_add_right, hp a b] at hh
    exact hh

end KPZ.Foundations.KernelProof
