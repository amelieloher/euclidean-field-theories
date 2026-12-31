module

public import SigmaModel.Proofs.Del.RefinementEstimates.AffineMesh
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.Floor

/-!
# DelRefinementEstimates: integrating on mesh cells
The affine formulas away from cell edges suffice for the integrals in P2:L4461–4464.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open MeasureTheory Filter

private theorem ae_ne_linear_value (L : E2 →ₗ[ℝ] ℝ) (z₀ : E2) (hL : L z₀ ≠ 0) (b : ℝ) :
    ∀ᵐ z : E2 ∂volume, L z ≠ b := by
  let A : AffineSubspace ℝ E2 :=
    (affineSpan ℝ ({b} : Set ℝ)).comap L.toAffineMap
  have hA : ∀ z : E2, z ∈ A ↔ L z = b := by
    intro z
    change L z ∈ affineSpan ℝ ({b} : Set ℝ) ↔ _
    exact AffineSubspace.mem_affineSpan_singleton _ _
  have htop : A ≠ ⊤ := by
    intro he
    have e₀ := (hA (0:E2)).1 (by simp [he])
    have e₁ := (hA z₀).1 (by simp [he])
    rw [map_zero] at e₀
    exact hL (e₁.trans e₀.symm)
  have hs := Measure.addHaar_affineSubspace (volume : Measure E2) A htop
  have he : {z : E2 | ¬ L z ≠ b} = (A : Set E2) := by
    ext z
    simp [hA]
  rw [ae_iff, he]
  exact hs

/-- Grid lines and triangle diagonals have zero area. -/
theorem ae_open_triangle {h : ℝ} (hh : 0 < h) :
    ∀ᵐ z : E2 ∂volume,
      (∀ i : Fin 2, (⌊z i/h⌋ : ℝ) < z i/h) ∧
      z 0/h-⌊z 0/h⌋+(z 1/h-⌊z 1/h⌋) ≠ 1 := by
  let P (i : Fin 2) : E2 →ₗ[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap
  have hv (i : Fin 2) (k : ℤ) : ∀ᵐ z : E2 ∂volume, z i ≠ h*k := by
    refine ae_ne_linear_value (P i) (EuclideanSpace.single i 1) ?_ (h*k)
    simp [P]
  have hd (k : ℤ) : ∀ᵐ z : E2 ∂volume, z 0+z 1 ≠ h*k := by
    refine ae_ne_linear_value (P 0+P 1) (EuclideanSpace.single 0 1) ?_ (h*k)
    simp [P]
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hv i)), ae_all_iff.mpr hd] with z hv hd
  refine ⟨fun i => lt_of_le_of_ne (Int.floor_le _) ?_, ?_⟩
  · intro he
    exact hv i ⌊z i/h⌋ (by field_simp [hh.ne'] at he; nlinarith only [he])
  · intro he
    apply hd (⌊z 0/h⌋+⌊z 1/h⌋+1)
    push_cast
    field_simp [hh.ne'] at he
    nlinarith only [he]

/-- The square of the mesh containing a point, in integer lattice coordinates. -/
@[expose] noncomputable def meshIndex (h : ℝ) (z : E2) : ℤ × ℤ := (⌊z 0/h⌋,⌊z 1/h⌋)

theorem measurable_meshIndex (h : ℝ) : Measurable (meshIndex h) :=
  (Int.measurable_floor.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.div_const
    h).measurable).prodMk
    (Int.measurable_floor.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.div_const
      h).measurable)

private theorem cell_volume {h : ℝ} (hh : 0 < h) (p : ℤ × ℤ) :
    volume (meshIndex h ⁻¹' {p}) = ENNReal.ofReal (h^2) := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  let a : Fin 2 → ℝ := ![h*p.1, h*p.2]
  let b : Fin 2 → ℝ := ![h*(p.1+1), h*(p.2+1)]
  have he : meshIndex h ⁻¹' {p} = e ⁻¹' Set.pi Set.univ (fun i => Set.Ico (a i) (b i)) := by
    ext z
    obtain ⟨p₀,p₁⟩ := p
    simp only [meshIndex, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
      Int.floor_eq_iff, le_div_iff₀ hh, div_lt_iff₀ hh, Set.mem_pi,
      Set.mem_univ, true_implies, Set.mem_Ico]
    have h0 : (e z) 0 = z 0 := rfl
    have h1 : (e z) 1 = z 1 := rfl
    simp [Fin.forall_fin_two, a, b, h0, h1, mul_comm h, and_assoc]
  have hmeas : MeasurableSet (Set.pi Set.univ (fun i => Set.Ico (a i) (b i))) :=
    MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ico)
  rw [he, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
    hmeas.nullMeasurableSet]
  rw [Real.volume_pi_Ico]
  have hb : ∀ i, b i-a i = h := by
    intro i
    fin_cases i <;> simp [b,a] <;> ring
  simp [hb, ENNReal.ofReal_pow, hh.le]

/-- A nonnegative cellwise majorant integrates to at most its counting sum times the cell area. -/
theorem integral_le_cell_sum {h : ℝ} (hh : 0 < h) (B : Set E2) (S : Finset (ℤ × ℤ))
    (f : E2 → ℝ) (C : ℤ × ℤ → ℝ)
    (hf : Measurable f) (hC : ∀ p ∈ S, 0 ≤ C p)
    (hbound' : ∀ᵐ z ∂volume.restrict B, meshIndex h z ∈ S ∧ 0 ≤ f z ∧ f z ≤ C (meshIndex h z)) :
    IntegrableOn f B ∧ ∫ z in B, f z ≤ h^2*∑ p ∈ S, C p := by
  classical
  let F := fun z => ∑ p ∈ S, (meshIndex h ⁻¹' {p}).indicator (fun _ => C p) z
  have hcell (p : ℤ × ℤ) : MeasurableSet (meshIndex h ⁻¹' {p}) :=
    measurable_meshIndex h (measurableSet_singleton _)
  have hi (p : ℤ × ℤ) :
      Integrable ((meshIndex h ⁻¹' {p}).indicator (fun _ => C p)) := by
    apply IntegrableOn.integrable_indicator _ (hcell p)
    apply integrableOn_const
    · rw [cell_volume hh]
      exact ENNReal.ofReal_ne_top
    · exact enorm_ne_top
  have hiF : Integrable F := integrable_finsetSum _ fun p _ => hi p
  have hF : ∀ z, 0 ≤ F z := fun z => Finset.sum_nonneg fun p hp =>
    Set.indicator_nonneg (fun _ _ => hC p hp) _
  have hbound : ∀ᵐ z ∂volume.restrict B, ‖f z‖ ≤ F z := by
    filter_upwards [hbound'] with z hz
    rw [Real.norm_of_nonneg hz.2.1]
    refine hz.2.2.trans ?_
    exact (Set.indicator_of_mem (show z ∈ meshIndex h ⁻¹' {meshIndex h z} from rfl)
      (fun _ => C (meshIndex h z))).symm.trans_le
      (Finset.single_le_sum (s := S)
        (f := fun p => (meshIndex h ⁻¹' {p}).indicator (fun _ => C p) z)
        (fun p hp => Set.indicator_nonneg (fun _ _ => hC p hp) _)
        hz.1)
  have hiB := (hiF.restrict).mono' hf.aestronglyMeasurable hbound
  refine ⟨hiB, ?_⟩
  calc
    _ ≤ ∫ z in B, F z := integral_mono_ae hiB hiF.restrict
      (hbound.mono fun z hz => (Real.le_norm_self _).trans hz)
    _ ≤ ∫ z, F z := setIntegral_le_integral hiF (Filter.Eventually.of_forall hF)
    _ = _ := by
      simp [F, integral_finsetSum, hi, integral_indicator, hcell,
        cell_volume hh, Measure.real_def, ENNReal.toReal_ofReal, sq_nonneg]
      rw [Finset.mul_sum]

end SigmaModel.DelRefinementEstimates

