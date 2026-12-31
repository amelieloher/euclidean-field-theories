module

public import SigmaModel.Proofs.Bg.Gauss.Jets.Composition

/-!
# Local jet calculus for the two comparisons at L1074–L1078 and L1818

Linear changes of input and the finite product norm give bounds uniform in the number of sites.
-/

public section

namespace SigmaModel.ObsJets

open Bg ContinuousLinearMap Filter Set
open scoped Topology

section

variable {U V W : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem iterated_linear_precomp (L : U →L[ℝ] V) {f : V → W} {x : U} {j : ℕ}
    (hf : ContDiffAt ℝ j f (L x)) :
    iteratedFDeriv ℝ j (f ∘ L) x =
      (iteratedFDeriv ℝ j f (L x)).compContinuousLinearMap fun _ => L := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨t, hts, hto, hxt⟩ := mem_nhds_iff.mp hs
  have hu := hto.preimage L.continuous
  rw [← iteratedFDerivWithin_of_isOpen j hu hxt,
    L.iteratedFDerivWithin_comp_right (hfs.mono hts) hto.uniqueDiffOn hu.uniqueDiffOn hxt le_rfl,
    iteratedFDerivWithin_of_isOpen j hto hxt]

theorem iterated_smul_precomp (a : ℝ) {f : V → W} {j : ℕ}
    (hf : ContDiffAt ℝ j f 0) (v : Fin j → V) :
    iteratedFDeriv ℝ j (fun x => f (a • x)) 0 v = a ^ j • iteratedFDeriv ℝ j f 0 v := by
  let L := a • ContinuousLinearMap.id ℝ V
  have hL (x : V) : L x = a • x := rfl
  have h := iterated_linear_precomp L (x := 0) (j := j) (f := f)
    (by simpa only [map_zero] using hf)
  change iteratedFDeriv ℝ j (f ∘ L) 0 v = _
  rw [h, ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]
  simp only [hL, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

theorem norm_iterated_le_jet {j r : ℕ} (hj : j ≤ r) (f : V → W) (x : V) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ j.factorial * jetNorm r f x := by
  have h : ((j.factorial : ℝ)⁻¹) * ‖iteratedFDeriv ℝ j f x‖ ≤ jetNorm r f x :=
    Finset.single_le_sum (f := fun j => ((j.factorial : ℝ)⁻¹) * ‖iteratedFDeriv ℝ j f x‖)
      (fun _ _ => by positivity) (Finset.mem_range.2 (by omega))
  calc
    _ = (j.factorial : ℝ) * (((j.factorial : ℝ)⁻¹) * ‖iteratedFDeriv ℝ j f x‖) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

theorem jet_le_of_derivatives (r : ℕ) (f : V → W) (x : V) (D : ℝ)
    (h : ∀ j ≤ r, ‖iteratedFDeriv ℝ j f x‖ ≤ D) :
    jetNorm r f x ≤ (r + 1 : ℕ) * D := by
  change (∑ j ∈ Finset.range (r + 1),
    ((j.factorial : ℝ)⁻¹) * ‖iteratedFDeriv ℝ j f x‖) ≤ _
  calc
    _ ≤ ∑ _ ∈ Finset.range (r + 1), D := by
      apply Finset.sum_le_sum
      intro j hj
      have hfac : (1 : ℝ) ≤ j.factorial := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr j.factorial_ne_zero
      exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hfac)).trans
        (h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    _ = _ := by simp

end

section

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {W : ι → Type*} [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]

theorem norm_iterated_pi_le {r : ℕ} {f : V → (i : ι) → W i} {x : V} {D : ℝ} (hD : 0 ≤ D)
    (hf : ContDiffAt ℝ r f x) (h : ∀ i, ‖iteratedFDeriv ℝ r (fun y => f y i) x‖ ≤ D) :
    ‖iteratedFDeriv ℝ r f x‖ ≤ D := by
  apply ContinuousMultilinearMap.opNorm_le_bound hD
  intro v
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  have he := (ContinuousLinearMap.proj i).iteratedFDeriv_comp_left hf le_rfl
  have he' := DFunLike.congr_fun he v
  change iteratedFDeriv ℝ r (fun y => f y i) x v = iteratedFDeriv ℝ r f x v i at he'
  rw [← he']
  exact ((iteratedFDeriv ℝ r (fun y => f y i) x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (h i) (by positivity))

end

end SigmaModel.ObsJets
