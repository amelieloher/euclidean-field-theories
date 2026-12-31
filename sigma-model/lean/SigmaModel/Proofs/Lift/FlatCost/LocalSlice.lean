module

public import SigmaModel.Proofs.Lift.FlatCost.Read
public import SigmaModel.Proofs.Lift.FlatCost.Jets
import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.Geometry

/-!
# Local rescaled coordinate slices for LiftFlatCost and LiftFlatPoly (L3881, L3892–L3900)
-/

@[expose] public section

open scoped RealInnerProductSpace
open Set
namespace SigmaModel.LiftFlat

open Bg (spinProj)

noncomputable section

abbrev Slice (I : Type) (n : ℕ) := ℝ × Amb n × (I → Amb n) × (I → Amb n)

def sliceBox (I : Type) [Fintype I] (n : ℕ) : Set (Slice I n) :=
  Metric.closedBall 0 (1 / 4096) ×ˢ
    Metric.sphere 0 1 ×ˢ Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1

theorem sliceBox_compact (I : Type) [Fintype I] (n : ℕ) : IsCompact (sliceBox I n) :=
  (isCompact_closedBall _ _).prod ((isCompact_sphere _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))

def sliceOutput {I : Type} {n : ℕ} (p : Slice I n) (i : I) : Amb n :=
  spinProj p.2.1 (p.2.2.1 i)

def sliceInput {I : Type} {n : ℕ} (p : Slice I n) (i : I) : Amb n :=
  tangentRead p.1 (sliceOutput p i) (spinProj p.2.1 (p.2.2.2 i))

theorem contDiffAt_sliceOutput {I : Type} [Fintype I] {n : ℕ} (p : Slice I n) (i : I)
    (k : WithTop ℕ∞) : ContDiffAt ℝ k (fun p => sliceOutput p i) p := by
  have hx : ContDiffAt ℝ k (fun p : Slice I n => p.2.1) p := by fun_prop
  have hy : ContDiffAt ℝ k (fun p : Slice I n => p.2.2.1 i) p := by fun_prop
  exact hy.sub ((hx.inner ℝ hy).smul hx)

theorem sliceOutput_norm {I : Type} [Fintype I] {n : ℕ} {p : Slice I n}
    (hp : p ∈ sliceBox I n) (i : I) : ‖sliceOutput p i‖ ≤ 1 := by
  let e : Sph n := ⟨p.2.1, hp.2.1⟩
  have hball : p.2.2.1 ∈ Metric.closedBall (0 : I → Amb n) 1 := hp.2.2.1
  have hn : ‖p.2.2.1‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hball
  exact (proj_norm_le e _).trans ((norm_le_pi_norm p.2.2.1 i).trans hn)

theorem t_abs {I : Type} [Fintype I] {n : ℕ} {p : Slice I n} (hp : p ∈ sliceBox I n) :
    |p.1| ≤ 1 / 4096 := by
  simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hp.1

private theorem inputProj_norm {I : Type} [Fintype I] {n : ℕ} {p : Slice I n}
    (hp : p ∈ sliceBox I n) (i : I) : ‖spinProj p.2.1 (p.2.2.2 i)‖ ≤ 1 := by
  let e : Sph n := ⟨p.2.1, hp.2.1⟩
  have hball : p.2.2.2 ∈ Metric.closedBall (0 : I → Amb n) 1 := hp.2.2.2
  have hn : ‖p.2.2.2‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hball
  exact (proj_norm_le e _).trans ((norm_le_pi_norm p.2.2.2 i).trans hn)

theorem radicand_pos {t : ℝ} {n : ℕ} {v : Amb n}
    (ht : |t| ≤ 1 / 4096) (hv : ‖v‖ ≤ 3) : 0 < 1 - t * ‖v‖ ^ 2 := by
  have h : ‖v‖ ^ 2 ≤ 9 := by nlinarith [norm_nonneg v]
  have ht' := (le_abs_self t).trans ht
  have := mul_le_mul ht' h (sq_nonneg _) (by norm_num : 0 ≤ (1 / 4096 : ℝ))
  linarith

theorem contDiffAt_sliceInput {I : Type} [Fintype I] {n : ℕ} {p : Slice I n}
    (hp : p ∈ sliceBox I n) (i : I) (k : WithTop ℕ∞) :
    ContDiffAt ℝ k (fun p => sliceInput p i) p := by
  have hx : ContDiffAt ℝ k (fun p : Slice I n => p.2.1) p := by fun_prop
  have hy : ContDiffAt ℝ k (fun p : Slice I n => p.2.2.2 i) p := by fun_prop
  exact contDiffAt_tangentRead contDiffAt_fst (contDiffAt_sliceOutput p i k)
    (hy.sub ((hx.inner ℝ hy).smul hx))
    (radicand_pos (t_abs hp) ((sliceOutput_norm hp i).trans (by norm_num)))
    (radicand_pos (t_abs hp) ((inputProj_norm hp i).trans (by norm_num)))

theorem sliceInput_norm {I : Type} [Fintype I] {n : ℕ} {p : Slice I n}
    (hp : p ∈ sliceBox I n) (i : I) : ‖sliceInput p i‖ ≤ 3 := by
  let u := sliceOutput p i
  let z := spinProj p.2.1 (p.2.2.2 i)
  have hu : ‖u‖ ≤ 1 := sliceOutput_norm hp i
  have hz : ‖z‖ ≤ 1 := inputProj_norm hp i
  have h2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  have ht := t_abs hp
  have hsq : graphHeight p.1 z ^ 2 = 1 - p.1 * ‖z‖ ^ 2 :=
    Real.sq_sqrt (radicand_pos ht (hz.trans (by norm_num))).le
  have hg (v : Amb n) : 0 ≤ graphHeight p.1 v := Real.sqrt_nonneg _
  have hc : graphHeight p.1 z ≤ 3 / 2 := by
    have h := mul_le_mul_of_nonneg_right (neg_abs_le p.1) (sq_nonneg ‖z‖)
    have hh := mul_le_mul ht h2 (sq_nonneg _) (by norm_num : 0 ≤ (1 / 4096 : ℝ))
    nlinarith [hg z]
  have hi : |inner ℝ u z| ≤ 1 := (abs_real_inner_le_norm _ _).trans
    (by simpa using mul_le_mul hu hz (norm_nonneg _) (by norm_num : 0 ≤ (1 : ℝ)))
  have hδ : |p.1 * inner ℝ u z / (1 + graphHeight p.1 u)| ≤ 1 / 2 := by
    have hd : 0 < 1 + graphHeight p.1 u := by linarith [hg u]
    rw [abs_div, abs_mul, abs_of_pos hd]
    apply (div_le_iff₀ hd).2
    have hh := mul_le_mul ht hi (abs_nonneg _) (by norm_num : 0 ≤ (1 / 4096 : ℝ))
    linarith [hg u]
  change ‖z + (graphHeight p.1 z - p.1 * inner ℝ u z / (1 + graphHeight p.1 u)) • u‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have hab := abs_sub_le (graphHeight p.1 z) 0
    (p.1 * inner ℝ u z / (1 + graphHeight p.1 u))
  rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg (hg z)] at hab
  have hbound := hab.trans (add_le_add hc hδ)
  have hl := mul_le_mul hbound hu (norm_nonneg _) (by norm_num : 0 ≤ (3 / 2 + 1 / 2 : ℝ))
  linarith

theorem slice_jet {I : Type} [Fintype I] {n : ℕ} {F : Slice I n → ℝ}
    (hF : ∀ p ∈ sliceBox I n, ContDiffAt ℝ 5 F p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (L : E →L[ℝ] Slice I n) (_hL : ‖L‖ ≤ 1) (a : Slice I n)
      (p : E) (_hp : a + L p ∈ sliceBox I n),
      ContDiffAt ℝ 5 (fun q => F (a + L q)) p ∧
        ∀ j ≤ 5, ‖iteratedFDeriv ℝ j (fun q => F (a + L q)) p‖ ≤ C := by
  obtain ⟨C, hC, hc⟩ := compact_jet_bound (sliceBox_compact I n) hF
  refine ⟨C, hC, ?_⟩
  intro E _ _ L hL a p hp
  refine ⟨?_, ?_⟩
  · exact (hF _ hp).comp p (contDiffAt_const.add L.contDiff.contDiffAt)
  · intro j hj
    have hh : (j : WithTop ℕ∞) ≤ 5 := by exact_mod_cast hj
    exact (jet_affine L a F p j ((hF _ hp).of_le hh)).trans
      ((mul_le_mul (hc j hj _ hp) (pow_le_one₀ (norm_nonneg _) hL) (by positivity) hC.le).trans_eq
        (mul_one C))

end

end SigmaModel.LiftFlat
