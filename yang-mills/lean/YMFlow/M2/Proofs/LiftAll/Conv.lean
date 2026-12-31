module
public import YMFlow.M2.Statements.Linear
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Torus.XU1

/-!
# LiftAll: convergence of the right side of (e.longlift)

`mnorm_symbolK_sub_le`: `|Ŷ₁(q) - Ŷ₂(q)| ≤ ‖Y₁ - Y₂‖_ν` (entrywise, `ν ≥ 0`) for kernels with summable rows.
`tendsto_of_mnorm`: matrices converge when the entrywise norm of the difference tends to zero.
`longlift_tendsto`: the right side of (e.longlift) is continuous in `(C(k), K̂(ℓk))`.
`finsum_row_le` and `coe_nnnorm_eq` are copied from M2 `Proofs/KmAll/Kern.lean` (not imported).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.LiftAll

open YMFlow Matrix Filter Topology
open scoped ENNReal NNReal

/-- A finite part of a row sum of `|Y|` is at most the norm (`ν ≥ 0`). -/
private theorem finsum_abs_le {Y : Kern} {ν β : ℝ} (hν : 0 ≤ ν) (hβ : 0 ≤ β)
    (h : Y.wnorm ν ≤ ENNReal.ofReal β) (e : Link ℤ) (s : Finset (Link ℤ)) :
    ∑ e' ∈ s, |Y e e'| ≤ β := by
  have h1 := (Lib.Torus.finsum_row_le Y ν e s).trans h
  rw [ENNReal.ofReal_le_ofReal_iff hβ] at h1
  refine le_trans (Finset.sum_le_sum fun e' _ => ?_) h1
  have : 1 ≤ Real.exp (ν * ldist e e') := Real.one_le_exp (by positivity)
  nlinarith [abs_nonneg (Y e e')]

private theorem summable_term {Y : Kern} (hY : ∀ e, Summable (Y e)) (q : Dir → ℝ) (i j : Dir) :
    Summable fun z : Pt ℤ => (Y (0, i) (z, j) : ℂ) * Complex.exp (Complex.I * ∑ a, (q a : ℂ) * (z a : ℂ)) := by
  have hinj : Function.Injective fun z : Pt ℤ => ((z, j) : Link ℤ) := fun a b h => (Prod.mk.inj h).1
  have hs : Summable fun z : Pt ℤ => |Y (0, i) (z, j)| :=
    ((hY (0, i)).comp_injective hinj).abs
  refine Summable.of_norm_bounded hs fun z => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, exp_I_sum_eq_ewave, norm_ewave, mul_one]

/-- `|Ŷ₁(q) - Ŷ₂(q)| ≤ ‖Y₁ - Y₂‖_ν` for kernels with summable rows. -/
theorem mnorm_symbolK_sub_le {Y₁ Y₂ : Kern} (h₁ : ∀ e, Summable (Y₁ e)) (h₂ : ∀ e, Summable (Y₂ e))
    {ν β : ℝ} (hν : 0 ≤ ν) (hβ : 0 ≤ β) (h : (Y₁ - Y₂).wnorm ν ≤ ENNReal.ofReal β) (q : Dir → ℝ) :
    mnorm (Y₁.symbolK q - Y₂.symbolK q) ≤ β := by
  refine Lib.Misc.mnorm_le hβ fun i j => ?_
  have hinj : Function.Injective fun z : Pt ℤ => ((z, j) : Link ℤ) := fun a b h => (Prod.mk.inj h).1
  set D : Kern := Y₁ - Y₂
  have hfin : ∀ t : Finset (Pt ℤ), ∑ z ∈ t, |D (0, i) (z, j)| ≤ β := by
    intro t
    have := finsum_abs_le hν hβ h (0, i) (t.map ⟨_, hinj⟩)
    rwa [Finset.sum_map] at this
  have hsD : Summable fun z : Pt ℤ => |D (0, i) (z, j)| :=
    summable_of_sum_le (fun _ => abs_nonneg _) hfin
  have htD : ∑' z : Pt ℤ, |D (0, i) (z, j)| ≤ β := tsum_le_of_sum_le' hβ hfin
  simp only [Matrix.sub_apply, Kern.symbolK, Matrix.of_apply]
  rw [← (summable_term h₁ q i j).tsum_sub (summable_term h₂ q i j)]
  have e : ∀ z : Pt ℤ, (Y₁ (0, i) (z, j) : ℂ) * Complex.exp (Complex.I * ∑ a, (q a : ℂ) * (z a : ℂ)) -
      (Y₂ (0, i) (z, j) : ℂ) * Complex.exp (Complex.I * ∑ a, (q a : ℂ) * (z a : ℂ)) =
      (D (0, i) (z, j) : ℂ) * ewave q z := by
    intro z
    rw [exp_I_sum_eq_ewave, ← sub_mul]
    simp [D]
  simp_rw [e]
  have hn : ∀ z : Pt ℤ, ‖(D (0, i) (z, j) : ℂ) * ewave q z‖ = |D (0, i) (z, j)| := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_ewave, mul_one]
  refine (norm_tsum_le_tsum_norm (hsD.congr fun z => (hn z).symm)).trans ?_
  simp_rw [hn]
  exact htD

/-- Matrices converge when the entrywise norm of the difference is bounded by a null sequence. -/
theorem tendsto_of_mnorm {X : ℕ → Matrix Dir Dir ℂ} {X' : Matrix Dir Dir ℂ} {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (h : ∀ n, mnorm (X n - X') ≤ r n) :
    Tendsto X atTop (𝓝 X') := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun n => (Lib.Misc.norm_entry_le_mnorm (X n - X') i j).trans (h n)) hr

/-- The right side of (e.longlift) converges with `C(k)` and `K̂(ℓk)`. -/
theorem longlift_tendsto (p : BlockParams) (j : ℕ) (B : Field ℤ ℝ) (k : Dir → ℝ)
    {Km Kmj : ℕ → Kern} {K₁ K₂ : Kern}
    (hC : Tendsto (fun n => (Km n).transInv k) atTop (𝓝 (K₁.transInv k)))
    (hK : Tendsto (fun n => (Kmj n).symbolK (((p.b : ℝ) ^ j) • k)) atTop
      (𝓝 (K₂.symbolK (((p.b : ℝ) ^ j) • k)))) :
    Tendsto (fun n => M2.LiftAll.longliftOf p (Km n) (Kmj n) j B k) atTop
      (𝓝 (M2.LiftAll.longliftOf p K₁ K₂ j B k)) := by
  unfold M2.LiftAll.longliftOf
  have hc : Continuous fun XY : Matrix Dir Dir ℂ × Matrix Dir Dir ℂ =>
      XY.1 *ᵥ ((That p.b p.r j (realK k))ᴴ *ᵥ
        (XY.2 *ᵥ fourierField B (((p.b : ℝ) ^ j) • k))) :=
    continuous_fst.matrix_mulVec (continuous_const.matrix_mulVec
      (continuous_snd.matrix_mulVec continuous_const))
  have h2 := (hc.tendsto ((K₁.transInv k), (K₂.symbolK (((p.b : ℝ) ^ j) • k)))).comp
    (hC.prodMk_nhds hK)
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply]

end YMFlow.M2.Proofs.LiftAll
