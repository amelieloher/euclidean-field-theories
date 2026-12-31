module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-!
# Local jet estimates for `LiftFlatKinetic` and `LiftFlatRemainder`

Composition and finite sums for the estimates through five scaled derivatives in L3892–L3894.
-/

public section

open ContinuousLinearMap Set Filter
open scoped Topology

namespace SigmaModel.LiftFlatProof

variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem norm_jet_affine {f : F → G} (L : E →L[ℝ] F) (a : F) (x : E) (j : ℕ)
    (hf : ContDiffAt ℝ j f (a + L x)) :
    ‖iteratedFDeriv ℝ j (fun y => f (a + L y)) x‖ ≤
      ‖iteratedFDeriv ℝ j f (a + L x)‖ * ‖L‖ ^ j := by
  let f₁ := fun y => f (a + y)
  have h₁ : ContDiffAt ℝ j f₁ (L x) := hf.comp (L x) (contDiffAt_const.add contDiffAt_id)
  obtain ⟨s, hs, hd⟩ := h₁.contDiffOn le_rfl (by simp)
  obtain ⟨u, hus, hu, hux⟩ := mem_nhds_iff.mp hs
  have hpre : IsOpen (L ⁻¹' u) := hu.preimage L.continuous
  have he := L.iteratedFDerivWithin_comp_right (hd.mono hus) hu.uniqueDiffOn
    hpre.uniqueDiffOn hux (i := j) le_rfl
  rw [iteratedFDerivWithin_of_isOpen j hpre hux,
    iteratedFDerivWithin_of_isOpen j hu hux] at he
  change ‖iteratedFDeriv ℝ j (f₁ ∘ L) x‖ ≤ _
  rw [he]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
  simp [f₁, iteratedFDeriv_comp_add_left]

theorem norm_jet_sum {ι : Type*} (S : Finset ι) {f : ι → E → F} {j : ℕ} {x : E}
    (hf : ∀ i ∈ S, ContDiffAt ℝ j (f i) x) {A : ι → ℝ}
    (hA : ∀ i ∈ S, ‖iteratedFDeriv ℝ j (f i) x‖ ≤ A i) :
    ‖iteratedFDeriv ℝ j (fun y => ∑ i ∈ S, f i y) x‖ ≤ ∑ i ∈ S, A i := by
  rw [iteratedFDeriv_fun_sum_apply hf]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum hA)

theorem cd_sum {ι : Type*} (S : Finset ι) {f : ι → E → F} {j : WithTop ENat} {x : E}
    (hf : ∀ i ∈ S, ContDiffAt ℝ j (f i) x) :
    ContDiffAt ℝ j (fun y => ∑ i ∈ S, f i y) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [contDiffAt_const]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih (fun k hk => hf k (Finset.mem_insert_of_mem hk)))

theorem norm_jet_bilinear (B : F →L[ℝ] G →L[ℝ] H) {f : E → F} {g : E → G}
    {x : E} {j : ℕ} (hf : ContDiffAt ℝ j f x) (hg : ContDiffAt ℝ j g x)
    {A C a c : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hAf : ∀ i ≤ j, ‖iteratedFDeriv ℝ i f x‖ ≤ A * a ^ i)
    (hCg : ∀ i ≤ j, ‖iteratedFDeriv ℝ i g x‖ ≤ C * c ^ i) :
    ‖iteratedFDeriv ℝ j (fun y => B (f y) (g y)) x‖ ≤
      ‖B‖ * ((2 : ℝ) ^ j * A * C * max a c ^ j) := by
  obtain ⟨sf, hsf, hfs⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨sg, hsg, hgs⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨s, hss, hs, hxs⟩ := mem_nhds_iff.mp (inter_mem hsf hsg)
  have hb := B.norm_iteratedFDerivWithin_le_of_bilinear
    (hfs.mono (hss.trans inter_subset_left)) (hgs.mono (hss.trans inter_subset_right))
      hs.uniqueDiffOn hxs (n := j) le_rfl
  simp_rw [iteratedFDerivWithin_of_isOpen _ hs hxs] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg B))
  have hchoose : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  rw [← hchoose, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hij := Finset.mem_range_succ_iff.mp hi
  have hM : 0 ≤ max a c := ha.trans (le_max_left _ _)
  calc
    _ ≤ (j.choose i : ℝ) * (A * max a c ^ i) * (C * max a c ^ (j - i)) := by
      gcongr
      · exact (hAf i hij).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha (le_max_left _ _) _) hA)
      · exact (hCg (j - i) (Nat.sub_le _ _)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc (le_max_right _ _) _) hC)
    _ = _ := by
      rw [show max a c ^ j = max a c ^ i * max a c ^ (j - i) by
        rw [← pow_add, Nat.add_sub_of_le hij]]
      ring

theorem compact_jets {K : Set E} {f : E → F} (hK : IsCompact K) (r : ℕ)
    (hf : ∀ p ∈ K, ContDiffAt ℝ r f p) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ j ≤ r, ∀ p ∈ K, ‖iteratedFDeriv ℝ j f p‖ ≤ A := by
  classical
  have hc (j : Fin (r + 1)) : ContinuousOn (iteratedFDeriv ℝ j.val f) K := by
    intro p hp
    have hj : (j.val : WithTop ENat) ≤ r := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    exact ((hf p hp).continuousAt_iteratedFDeriv hj).continuousWithinAt
  choose A hA using fun j => hK.exists_bound_of_continuousOn (hc j)
  refine ⟨1 + ∑ j, max 0 (A j), le_add_of_nonneg_right (by positivity), ?_⟩
  intro j hj p hp
  let i : Fin (r + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  calc
    _ ≤ A i := hA i p hp
    _ ≤ max 0 (A i) := le_max_right _ _
    _ ≤ ∑ k, max 0 (A k) := Finset.single_le_sum (fun k _ => le_max_left _ _) (Finset.mem_univ i)
    _ ≤ _ := le_add_of_nonneg_left zero_le_one

end SigmaModel.LiftFlatProof
