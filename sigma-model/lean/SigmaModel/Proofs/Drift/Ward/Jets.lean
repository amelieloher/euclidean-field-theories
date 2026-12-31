module

public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Chart jet operations for `DriftWardIdentity`

Taylor terms for the product with the chart height in L2353–2356.
-/

@[expose] public section

namespace SigmaModel.DriftWard

noncomputable section

open Filter Set
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem iterated_mul_eq_zero {k : ℕ} {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) (hfx : f x = 0)
    (hflat : ∀ j < k, iteratedFDeriv ℝ j g x = 0) :
    iteratedFDeriv ℝ k (fun y => f y * g y) x = 0 := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨t, ht, hgt⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨u, hu, huo, hxu⟩ := mem_nhds_iff.mp (inter_mem hs ht)
  have h := norm_iteratedFDerivWithin_mul_le (hfs.mono (fun _ hy => (hu hy).1))
    (hgt.mono (fun _ hy => (hu hy).2)) huo.uniqueDiffOn hxu (n := k) le_rfl
  simp only [iteratedFDerivWithin_of_isOpen _ huo hxu] at h
  have hz (i : ℕ) (hi : i ∈ Finset.range (k + 1)) :
      (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖ = 0 := by
    rcases Nat.eq_zero_or_pos i with rfl | hip
    · simp [iteratedFDeriv_zero_eq_comp, hfx]
    · have hik := Finset.mem_range.mp hi
      rw [hflat _ (by omega)]
      simp
  simpa [Finset.sum_eq_zero hz] using h

theorem iterated_linear_precomp {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (L : U →L[ℝ] E) {f : E → F} {x : U} {j : ℕ}
    (hf : ContDiffAt ℝ j f (L x)) :
    iteratedFDeriv ℝ j (f ∘ L) x =
      (iteratedFDeriv ℝ j f (L x)).compContinuousLinearMap fun _ => L := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨t, hts, hto, hxt⟩ := mem_nhds_iff.mp hs
  have hu := hto.preimage L.continuous
  rw [← iteratedFDerivWithin_of_isOpen j hu hxt,
    L.iteratedFDerivWithin_comp_right (hfs.mono hts) hto.uniqueDiffOn hu.uniqueDiffOn hxt le_rfl,
    iteratedFDerivWithin_of_isOpen j hto hxt]

private theorem iterated_scale (a : ℝ) {f : E → ℝ} {j : ℕ}
    (hf : ContDiffAt ℝ j f 0) (v : Fin j → E) :
    iteratedFDeriv ℝ j (fun x => f (a • x)) 0 v = a ^ j * iteratedFDeriv ℝ j f 0 v := by
  let L := a • ContinuousLinearMap.id ℝ E
  have he := iterated_linear_precomp L (x := 0) (j := j) (f := f)
    (by simpa only [map_zero] using hf)
  change iteratedFDeriv ℝ j (f ∘ L) 0 v = _
  rw [he, ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]
  change (iteratedFDeriv ℝ j f 0) (fun i => a • v i) = _
  simp only [ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

theorem iterated_even_eq_zero {f : E → ℝ} {j : ℕ} (hf : ContDiffAt ℝ j f 0)
    (he : (fun x => f (-x)) =ᶠ[𝓝 0] f) (hj : Odd j) : iteratedFDeriv ℝ j f 0 = 0 := by
  ext v
  have h := iterated_scale (-1) hf v
  simp only [neg_one_smul, hj.neg_one_pow, neg_one_mul,
    (he.iteratedFDeriv ℝ j).eq_of_nhds] at h
  change iteratedFDeriv ℝ j f 0 v = 0
  linarith

def diagonalTerm {l : ℕ} (A : E [×l]→L[ℝ] ℝ) (z : E) : ℝ :=
  A (fun _ => z) / l.factorial

theorem diagonalTerm_smooth {l : ℕ} (A : E [×l]→L[ℝ] ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (diagonalTerm A) := by
  let L : E →L[ℝ] (Fin l → E) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ E
  exact (A.contDiff.comp L.contDiff).div_const _

theorem iterated_diagonalTerm_other {l j : ℕ} (A : E [×l]→L[ℝ] ℝ) (hne : j ≠ l) :
    iteratedFDeriv ℝ j (diagonalTerm A) 0 = 0 := by
  have hfun : (fun z => diagonalTerm A ((2 : ℝ) • z)) =
      fun z => (2 : ℝ) ^ l * diagonalTerm A z := by
    funext z
    simp [diagonalTerm, A.map_smul_univ, mul_div_assoc]
  ext v
  have h := iterated_scale 2 (diagonalTerm_smooth A).contDiffAt v
  rw [hfun] at h
  change iteratedFDeriv ℝ j (fun z => (2 : ℝ) ^ l • diagonalTerm A z) 0 v = _ at h
  rw [iteratedFDeriv_const_smul_apply' (diagonalTerm_smooth A).contDiffAt] at h
  change (2 : ℝ) ^ l * iteratedFDeriv ℝ j (diagonalTerm A) 0 v =
    2 ^ j * iteratedFDeriv ℝ j (diagonalTerm A) 0 v at h
  change iteratedFDeriv ℝ j (diagonalTerm A) 0 v = 0
  have hzero : ((2 : ℝ) ^ l - 2 ^ j) * iteratedFDeriv ℝ j (diagonalTerm A) 0 v = 0 := by
    rw [sub_mul, h, sub_self]
  refine (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr fun he => ?_)
  exact hne ((pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective he).symm

theorem iterated_diagonalTerm_same {l : ℕ} {f : E → ℝ} (hf : ContDiffAt ℝ ⊤ f 0) :
    iteratedFDeriv ℝ l (diagonalTerm (iteratedFDeriv ℝ l f 0)) 0 = iteratedFDeriv ℝ l f 0 := by
  ext v
  let A := iteratedFDeriv ℝ l f 0
  change iteratedFDeriv ℝ l (fun z => A (fun _ => z) / l.factorial) 0 v = _
  simp_rw [div_eq_inv_mul]
  have hs : ContDiffAt ℝ l (fun z => A (fun _ => z)) 0 :=
    (A.contDiff.comp
      (ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ E)).contDiff).contDiffAt
  change iteratedFDeriv ℝ l (fun z => (l.factorial : ℝ)⁻¹ • A (fun _ => z)) 0 v = _
  rw [iteratedFDeriv_const_smul_apply' hs, smul_apply,
    A.iteratedFDeriv_comp_diagonal]
  simp only [A, ← Function.comp_def, hf.iteratedFDeriv_comp_perm, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
  field_simp

end

end SigmaModel.DriftWard
