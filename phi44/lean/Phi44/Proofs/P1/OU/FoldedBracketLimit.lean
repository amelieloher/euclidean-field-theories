module

public import Phi44.Proofs.P1.OU.FoldingSquares
public import Phi44.Defs.S1314.TorusDynamics
import Phi44.Proofs.P1.DynExist.Bridge
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Removing periodic cross terms in the corrector bracket

At fixed scale the sampled weights are absolutely summable. As the side
of the torus grows, its projection is injective on any fixed finite
cutoff. The squared periodized weight and the periodized squared weight
then have the same limit when tested against the squared corrector.
-/

open Filter MeasureTheory Topology

namespace Phi44.Proofs

/-- Testing a folded real weight agrees with testing the periodic lift. -/
public theorem ou_fold_test_real {I Y : Type*} [Fintype Y] [DecidableEq Y]
    (q : I → Y) (a : I → ℝ) (ha : Summable (fun x => |a x|)) (f : Y → ℝ) :
    (∑ y, ouFold q a y * f y) = ∑' x, a x * f (q x) := by
  have hm (y : Y) : Summable (fun x => if q x = y then a x else 0) := by
    refine ha.of_norm_bounded fun x => ?_
    rw [Real.norm_eq_abs]
    split_ifs <;> simp only [le_rfl, abs_zero, abs_nonneg]
  have hs := hasSum_sum (s := Finset.univ) fun y _ => ((hm y).hasSum.mul_right (f y))
  have he (x : I) : (∑ y : Y, (if q x = y then a x else 0) * f y) = a x * f (q x) := by
    rw [Finset.sum_eq_single (q x)]
    · simp
    · intro y _ hy
      simp only [ite_eq_right hy.symm, zero_mul]
    · simp
  exact ((show HasSum (fun x => a x * f (q x)) _ by simpa only [he, ouFold] using hs).tsum_eq).symm

private theorem ou_folded_sq_test_error {I Y Ω : Type*} [DecidableEq I] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Ω] {μ : Measure Ω}
    (q : I → Y) (J : Finset I) (hJ : Set.InjOn q (J : Set I))
    (a : I → ℂ) (ha : Summable (fun x => ‖a x‖))
    (f : Y → Ω → ℝ) (hf : ∀ y, Integrable (f y) μ) (hf₁ : ∀ y, (∫ ω, |f y ω| ∂μ) ≤ 1) :
    (∫ ω, |(∑ y, ‖ouFold q a y‖ ^ 2 * f y ω) -
      ∑' x, ‖a x‖ ^ 2 * f (q x) ω| ∂μ) ≤
      3 * (∑' x, ‖a x‖) * ∑' x, if x ∈ J then 0 else ‖a x‖ := by
  let w := fun x => ‖a x‖ ^ 2
  have hw : Summable (fun x => |w x|) := by
    refine (ha.mul_left (∑' x, ‖a x‖)).of_nonneg_of_le (fun _ => abs_nonneg _) fun x => ?_
    change |‖a x‖ ^ 2| ≤ _
    rw [abs_of_nonneg (sq_nonneg _), pow_two]
    exact mul_le_mul_of_nonneg_right (ha.le_tsum x fun _ _ => norm_nonneg _) (norm_nonneg _)
  let c := fun y => ‖ouFold q a y‖ ^ 2 - ouFold q w y
  have hEq (ω : Ω) : (∑ y, ouFold q w y * f y ω) = ∑' x, ‖a x‖ ^ 2 * f (q x) ω :=
    ou_fold_test_real q w hw (fun y => f y ω)
  simp_rw [← hEq, ← Finset.sum_sub_distrib, ← sub_mul]
  have hI : Integrable (fun ω => |∑ y, c y * f y ω|) μ :=
    (integrable_finsetSum _ (fun y _ => (hf y).const_mul _)).abs
  have hI' : Integrable (fun ω => ∑ y, |c y| * |f y ω|) μ :=
    integrable_finsetSum _ (fun y _ => (hf y).abs.const_mul _)
  refine (integral_mono hI hI' (fun ω => ?_)).trans ?_
  · simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun y => c y * f y ω) Finset.univ
  · rw [integral_finsetSum _ (fun y _ => (hf y).abs.const_mul _)]
    simp_rw [integral_const_mul]
    exact (Finset.sum_le_sum (fun y _ =>
      (mul_le_mul_of_nonneg_left (hf₁ y) (abs_nonneg _)).trans_eq (mul_one _))).trans
      (ou_fold_sq_error q J hJ a ha)

/-- For absolutely summable fixed-scale weights, the periodized bracket
and the bracket of paper line 4973 are asymptotically equal in L¹ as the
torus side tends to infinity. -/
public theorem ou_torus_folded_bracket_L1_limit
    (L : ℕ → ℕ) [∀ M, NeZero (L M)] (hL : Tendsto L atTop atTop)
    {Ω : ℕ → Type*} [∀ M, MeasurableSpace (Ω M)] (μ : ∀ M, Measure (Ω M))
    (a : Site → ℂ) (ha : Summable (fun x => ‖a x‖))
    (f : ∀ M, TorusSite (L M) → Ω M → ℝ)
    (hf : ∀ M y, Integrable (f M y) (μ M))
    (hf₁ : ∀ᶠ M in atTop, ∀ y, (∫ ω, |f M y ω| ∂μ M) ≤ 1) :
    ∀ ε > (0 : ℝ), ∀ᶠ M in atTop,
      (∫ ω, |(∑ y, ‖ouFold (toTorusSite (L M)) a y‖ ^ 2 * f M y ω) -
        ∑' x, ‖a x‖ ^ 2 * f M (toTorusSite (L M) x) ω| ∂μ M) < ε := by
  classical
  intro ε hε
  let B := ∑' x, ‖a x‖
  have hB : 0 ≤ B := tsum_nonneg fun _ => norm_nonneg _
  let δ := ε / (3 * B + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hCut : ∀ᶠ J : Finset Site in atTop, B - δ < ∑ x ∈ J, ‖a x‖ :=
    (show Tendsto (fun J : Finset Site => ∑ x ∈ J, ‖a x‖) atTop (𝓝 B) from ha.hasSum)
      (Ioi_mem_nhds (sub_lt_self _ hδ))
  obtain ⟨J, hJ⟩ := hCut.exists
  have hTail : (∑' x, if x ∈ J then 0 else ‖a x‖) < δ := by
    have hh := ha.sum_add_tsum_compl (s := J)
    rw [tsum_subtype ((J : Set Site)ᶜ) (fun x => ‖a x‖)] at hh
    simp only [Set.indicator, Set.mem_compl_iff, Finset.mem_coe, ite_not] at hh
    change _ + _ = B at hh
    linarith only [hJ, hh]
  have hInside (x : Site) : ∀ᶠ M in atTop, InTorusBox (L M) x := by
    rw [show (fun M => InTorusBox (L M) x) = fun M =>
      ∀ k : Fin 4, -(↑(L M / 2) : ℤ) ≤ x k ∧ x k < (L M : ℤ) - ↑(L M / 2) from rfl, eventually_all]
    intro k
    filter_upwards [hL.eventually_ge_atTop (2 * (x k).natAbs + 2)] with M hM
    constructor <;> omega
  have hinj : ∀ᶠ M in atTop, Set.InjOn (toTorusSite (L M)) (J : Set Site) := by
    filter_upwards [(eventually_all_finset J).mpr fun x _ => hInside x] with M hM x hx y hy he
    exact DynExist.toTorusSite_injOn (L M) (hM x hx) (hM y hy) he
  filter_upwards [hinj, hf₁] with M hM hOne
  refine (ou_folded_sq_test_error (toTorusSite (L M)) J hM a ha (f M) (hf M) hOne).trans_lt ?_
  calc
    _ ≤ 3 * B * δ := mul_le_mul_of_nonneg_left hTail.le (by positivity)
    _ < (3 * B + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one _) hδ
    _ = ε := by dsimp only [δ]; field_simp [show 3 * B + 1 ≠ 0 by positivity]

end Phi44.Proofs
