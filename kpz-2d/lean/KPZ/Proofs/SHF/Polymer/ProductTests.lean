module

public import KPZ.Defs.Plane
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Algebra.Algebra.Pi
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Algebra.Operations

/-!
# Products of tests: a Stone–Weierstrass approximation

Tool for Lemma 7.1 of the SHF paper (`paper-shf/sections/07-polymer.tex:39-45`): "the product
measure on `(ℝ⁴)^m` converges in law for the vague topology". Here vague convergence of the
product is reduced to the convergence of the pairings of the factors through an approximation of
every compactly supported continuous function on `(ℝ² × ℝ²)^r` by sums of products
`z ↦ ∏_i f_i(z_i)` of compactly supported tests, with an error controlled by a fixed product
`∏_i χ(z_i)`:

* `prodTest f z = ∏_i f_i(z_i)` and `prodSpan r`, the span of the product tests, which is closed
  under multiplication (`mul_mem_prodSpan`) and consists of compactly supported continuous
  functions (`continuous_and_hasCompactSupport_of_mem_prodSpan`);
* `exists_prodSpan_approx`: for `F` continuous with compact support there is `χ ∈ C_c`, `χ ≥ 0`,
  such that for every `ε > 0` some `G ∈ prodSpan r` has `|F - G| ≤ ε ∏_i χ(z_i)` everywhere
  (Stone–Weierstrass on a product of closed balls, and Urysohn cut-offs).
-/

open Set Filter Topology Metric
open scoped CompactlySupported

namespace KPZ.SHF.PolymerProof

variable {r : ℕ}

/-- The product test `z ↦ ∏_i f_i(z_i)` on `(ℝ² × ℝ²)^r`. -/
@[expose] public def prodTest (f : Fin r → C_c(Plane × Plane, ℝ)) :
    (Fin r → Plane × Plane) → ℝ :=
  fun z => ∏ i, f i (z i)

/-- The span of the product tests. -/
@[expose] public def prodSpan (r : ℕ) : Submodule ℝ ((Fin r → Plane × Plane) → ℝ) :=
  Submodule.span ℝ (range (prodTest (r := r)))

public theorem prodTest_mem_prodSpan (f : Fin r → C_c(Plane × Plane, ℝ)) :
    prodTest f ∈ prodSpan r :=
  Submodule.subset_span ⟨f, rfl⟩

theorem prodTest_mul (f g : Fin r → C_c(Plane × Plane, ℝ)) :
    prodTest f * prodTest g = prodTest (f * g) := by
  funext z
  simp only [prodTest, Pi.mul_apply, CompactlySupportedContinuousMap.coe_mul,
    ← Finset.prod_mul_distrib]

/-- The span of the product tests is closed under multiplication. -/
public theorem mul_mem_prodSpan {a b : (Fin r → Plane × Plane) → ℝ} (ha : a ∈ prodSpan r)
    (hb : b ∈ prodSpan r) : a * b ∈ prodSpan r := by
  have h := Submodule.mul_mem_mul ha hb
  rw [prodSpan, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨x, ⟨f, rfl⟩, y, ⟨g, rfl⟩, rfl⟩
  exact ⟨f * g, (prodTest_mul f g).symm⟩

theorem continuous_prodTest (f : Fin r → C_c(Plane × Plane, ℝ)) : Continuous (prodTest f) :=
  continuous_finsetProd _ fun i _ => (f i).continuous.comp (continuous_apply i)

theorem hasCompactSupport_prodTest (f : Fin r → C_c(Plane × Plane, ℝ)) :
    HasCompactSupport (prodTest f) := by
  refine HasCompactSupport.intro (K := univ.pi fun i => tsupport (f i))
    (isCompact_univ_pi fun i => (f i).hasCompactSupport) fun z hz => ?_
  simp only [mem_univ_pi, not_forall] at hz
  obtain ⟨i, hi⟩ := hz
  exact Finset.prod_eq_zero (Finset.mem_univ i) (image_eq_zero_of_notMem_tsupport hi)

/-- The elements of `prodSpan r` are continuous with compact support. -/
public theorem continuous_and_hasCompactSupport_of_mem_prodSpan
    {G : (Fin r → Plane × Plane) → ℝ} (hG : G ∈ prodSpan r) :
    Continuous G ∧ HasCompactSupport G := by
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    exact ⟨continuous_prodTest f, hasCompactSupport_prodTest f⟩
  | zero => exact ⟨continuous_const, HasCompactSupport.zero⟩
  | add x y _ _ hx hy => exact ⟨hx.1.add hy.1, hx.2.add hy.2⟩
  | smul c x _ hx => exact ⟨hx.1.const_smul c, hx.2.smul_left⟩

/-- A cut-off: a compactly supported continuous function with values in `[0, 1]`, equal to one on
the closed ball of radius `R` and to zero outside the ball of radius `R + 1`. -/
public theorem exists_cutoff (R : ℝ) : ∃ χ : C_c(Plane × Plane, ℝ),
    EqOn χ 1 (closedBall 0 R) ∧ EqOn χ 0 (ball 0 (R + 1))ᶜ ∧ ∀ x, χ x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨f, h1, h0, hc, hI⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_closedBall (0 : Plane × Plane) R) isOpen_ball.isClosed_compl
    (disjoint_compl_right_iff_subset.2 (closedBall_subset_ball (by linarith : R < R + 1)))
  exact ⟨⟨f, hc⟩, h1, h0, hI⟩

/-- The product of cut-offs that are one on the closed ball of radius `R` is one on the product
of these balls. -/
public theorem prodTest_const_eq_one {χ : C_c(Plane × Plane, ℝ)} {R : ℝ}
    (h1 : EqOn χ 1 (closedBall 0 R)) {z : Fin r → Plane × Plane} (hz : ∀ i, z i ∈ closedBall 0 R) :
    prodTest (fun _ => χ) z = 1 :=
  Finset.prod_eq_one fun i _ => h1 (hz i)

public theorem mem_closedBall_pi_iff {z : Fin r → Plane × Plane} {R : ℝ} (hR : 0 ≤ R) :
    z ∈ closedBall (0 : Fin r → Plane × Plane) R ↔ ∀ i, z i ∈ closedBall 0 R := by
  simp only [mem_closedBall_zero_iff]
  exact pi_norm_le_iff_of_nonneg hR

section StoneWeierstrass

variable (r) (R : ℝ)

/-- The compact product of closed balls `B_R^r`. -/
abbrev ballPi : Set (Fin r → Plane × Plane) := univ.pi fun _ => closedBall 0 R

instance : CompactSpace (ballPi r R) :=
  isCompact_iff_compactSpace.1 (isCompact_univ_pi fun _ => isCompact_closedBall _ _)

/-- The restrictions of the elements of `prodSpan r` to `B_R^r`, as a subalgebra. -/
def restrictSubalgebra : Subalgebra ℝ C(ballPi r R, ℝ) where
  carrier := {g | ∃ G ∈ prodSpan r, ∀ x : ballPi r R, g x = G x}
  mul_mem' := by
    rintro a b ⟨G, hG, hGa⟩ ⟨H, hH, hHb⟩
    exact ⟨G * H, mul_mem_prodSpan hG hH, fun x => by simp [hGa x, hHb x]⟩
  add_mem' := by
    rintro a b ⟨G, hG, hGa⟩ ⟨H, hH, hHb⟩
    exact ⟨G + H, Submodule.add_mem _ hG hH, fun x => by simp [hGa x, hHb x]⟩
  algebraMap_mem' c := by
    obtain ⟨χ, h1, -, -⟩ := exists_cutoff R
    refine ⟨c • prodTest (fun _ => χ), Submodule.smul_mem _ c (prodTest_mem_prodSpan _),
      fun x => ?_⟩
    have hx : ∀ i, x.1 i ∈ closedBall 0 R := fun i => x.2 i (mem_univ i)
    simp [prodTest_const_eq_one h1 hx]

theorem restrictSubalgebra_separatesPoints : (restrictSubalgebra r R).SeparatesPoints := by
  intro x y hxy
  have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  obtain ⟨χ, h1, -, -⟩ := exists_cutoff R
  obtain ⟨φ, hφ1, hφ0, hφc, -⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := x.1 i)) (isClosed_singleton (x := y.1 i))
    (disjoint_singleton.2 hi)
  let f : Fin r → C_c(Plane × Plane, ℝ) := Function.update (fun _ => χ) i ⟨φ, hφc⟩
  have hcont : Continuous fun w : ballPi r R => prodTest f w.1 :=
    (continuous_prodTest f).comp continuous_subtype_val
  refine ⟨fun w => prodTest f w.1, ⟨⟨fun w => prodTest f w.1, hcont⟩,
    ⟨prodTest f, prodTest_mem_prodSpan f, fun _ => rfl⟩, rfl⟩, ?_⟩
  have hx : prodTest f x.1 = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    by_cases hj : j = i
    · subst hj
      simp only [f, Function.update_self, CompactlySupportedContinuousMap.coe_mk]
      exact hφ1 rfl
    · simp only [f, Function.update_of_ne hj]
      exact h1 (x.2 j (mem_univ j))
  have hy : prodTest f y.1 = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [f, Function.update_self, CompactlySupportedContinuousMap.coe_mk]
    exact hφ0 rfl
  simp only [hx, hy]
  norm_num

end StoneWeierstrass

/-- **Approximation by sums of product tests.** For `F` continuous with compact support on
`(ℝ² × ℝ²)^r` there is a compactly supported continuous `χ ≥ 0` such that for every `ε > 0` some
`G` in the span of the product tests satisfies `|F(z) - G(z)| ≤ ε ∏_i χ(z_i)` for all `z`. -/
public theorem exists_prodSpan_approx {F : (Fin r → Plane × Plane) → ℝ} (hF : Continuous F)
    (hFc : HasCompactSupport F) :
    ∃ χ : C_c(Plane × Plane, ℝ), (∀ x, 0 ≤ χ x) ∧ ∀ ε : ℝ, 0 < ε →
      ∃ G ∈ prodSpan r, ∀ z, |F z - G z| ≤ ε * prodTest (fun _ => χ) z := by
  obtain ⟨R₀, hR₀⟩ := hFc.isCompact.isBounded.subset_closedBall 0
  set R := max R₀ 0 with hR
  have hR0 : 0 ≤ R := le_max_right _ _
  have hsupp : ∀ z, F z ≠ 0 → ∀ i, z i ∈ closedBall 0 R := by
    intro z hz
    have hz' : z ∈ closedBall (0 : Fin r → Plane × Plane) R :=
      closedBall_subset_closedBall (le_max_left _ _) (hR₀ (subset_tsupport F hz))
    exact (mem_closedBall_pi_iff hR0).1 hz'
  obtain ⟨χ, hχ1, hχ0, hχI⟩ := exists_cutoff R
  obtain ⟨χ', hχ'1, -, hχ'I⟩ := exists_cutoff (R + 1)
  refine ⟨χ', fun x => (hχ'I x).1, fun ε hε => ?_⟩
  let Fr : C(ballPi r (R + 1), ℝ) := ⟨fun w => F w.1, hF.comp continuous_subtype_val⟩
  obtain ⟨⟨g, G, hG, hGg⟩, hgF⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      (restrictSubalgebra r (R + 1)) (restrictSubalgebra_separatesPoints r (R + 1)) Fr ε hε
  refine ⟨G * prodTest (fun _ => χ), mul_mem_prodSpan hG (prodTest_mem_prodSpan _), fun z => ?_⟩
  have hFχ : F z = F z * prodTest (fun _ => χ) z := by
    by_cases hz : F z = 0
    · simp [hz]
    · rw [prodTest_const_eq_one hχ1 (hsupp z hz), mul_one]
  have hprod0 : 0 ≤ prodTest (fun _ => χ') z :=
    Finset.prod_nonneg fun i _ => (hχ'I _).1
  by_cases hzK : ∀ i, z i ∈ closedBall 0 (R + 1)
  · have hχ'z : prodTest (fun _ => χ') z = 1 := prodTest_const_eq_one hχ'1 hzK
    have hχz : 0 ≤ prodTest (fun _ => χ) z ∧ prodTest (fun _ => χ) z ≤ 1 :=
      ⟨Finset.prod_nonneg fun i _ => (hχI _).1,
        Finset.prod_le_one₀ (fun i _ => (hχI _).1) fun i _ => (hχI _).2⟩
    have hgz : |G z - F z| < ε := by
      have := (ContinuousMap.norm_coe_le_norm ((g : C(ballPi r (R + 1), ℝ)) - Fr)
        ⟨z, fun i _ => hzK i⟩).trans_lt hgF
      simpa [Fr, hGg, Real.norm_eq_abs] using this
    rw [hχ'z, mul_one, Pi.mul_apply, hFχ, ← sub_mul, abs_mul, abs_sub_comm,
      abs_of_nonneg hχz.1]
    calc |G z - F z| * prodTest (fun _ => χ) z ≤ |G z - F z| * 1 :=
          mul_le_mul_of_nonneg_left hχz.2 (abs_nonneg _)
      _ ≤ ε := by rw [mul_one]; exact hgz.le
  · push Not at hzK
    obtain ⟨i, hi⟩ := hzK
    have hχz : prodTest (fun _ => χ) z = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) (hχ0 ?_)
      intro hb
      exact hi (ball_subset_closedBall hb)
    have hFz : F z = 0 := by rw [hFχ, hχz, mul_zero]
    rw [Pi.mul_apply, hχz, mul_zero, hFz, sub_zero, abs_zero]
    exact mul_nonneg hε.le hprod0

end KPZ.SHF.PolymerProof
