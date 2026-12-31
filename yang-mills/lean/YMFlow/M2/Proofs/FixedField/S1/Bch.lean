module

public import YMFlow.Lib.SUChart.SUChart06
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Matrix.Normed
public import YMFlow.Lib.SUChart.SUChart01

/-!
# l.fixedfield, Step 1: the product logarithm `bch(x, y) = log(e^x e^y)` near `0`

`bchL` is `C^∞` at `0`, vanishes at `0`, and `exp(bch(x, y)) = exp x exp y` near `0`; `expSU` is injective
near `0`. `Bch` is the same link by link on fields over a finite set of links.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius Topology
open Filter

open YMFlow.Lib.SUChart (Mat contDiffAt_lg contDiff_exp_mat eventually_expSU_lg eventually_logSU_expSU iota lg
  lmat_one mat_zero)

namespace YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ}

/-- `(x, y) ↦ e^x e^y` as a matrix. -/
def expProd (N : ℕ) (p : Lie N × Lie N) : Mat N := NormedSpace.exp p.1.mat * NormedSpace.exp p.2.mat

/-- `bch(x, y) = log(e^x e^y)`. -/
def bchL (N : ℕ) (p : Lie N × Lie N) : Lie N := lg N (expProd N p)

theorem contDiff_expProd {n : WithTop ℕ∞} : ContDiff ℝ n (expProd N) :=
  (contDiff_exp_mat.comp ((iota N).contDiff.comp contDiff_fst)).mul
    (contDiff_exp_mat.comp ((iota N).contDiff.comp contDiff_snd))

theorem expProd_zero : expProd N 0 = 1 := by
  simp [expProd, mat_zero]

theorem contDiffAt_bchL : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bchL N) 0 := by
  have h := contDiffAt_lg (N := N)
  rw [← expProd_zero] at h
  exact h.comp (0 : Lie N × Lie N) contDiff_expProd.contDiffAt

theorem bchL_zero : bchL N 0 = 0 := by
  simp [bchL, expProd_zero, lg, lmat_one]

theorem eventually_expSU_bchL :
    ∀ᶠ p in 𝓝 (0 : Lie N × Lie N), expSU (bchL N p) = expSU p.1 * expSU p.2 := by
  have ht : Tendsto (expProd N) (𝓝 0) (𝓝 1) := by
    rw [← expProd_zero]; exact (contDiff_expProd (n := 0)).continuous.tendsto 0
  filter_upwards [ht.eventually eventually_expSU_lg] with p hp
  rw [bchL, hp (expSU p.1 * expSU p.2).2]
  rfl

theorem eventually_expSU_inj :
    ∀ᶠ p in 𝓝 (0 : Lie N × Lie N), expSU p.1 = expSU p.2 → p.1 = p.2 := by
  have h1 : Tendsto (fun p : Lie N × Lie N => p.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto' _ _ rfl
  have h2 : Tendsto (fun p : Lie N × Lie N => p.2) (𝓝 0) (𝓝 0) := continuous_snd.tendsto' _ _ rfl
  filter_upwards [h1.eventually eventually_logSU_expSU, h2.eventually eventually_logSU_expSU]
    with p hp1 hp2 he
  rw [← hp1, he, hp2]

/-! ## Link by link -/

variable {ι : Type} [Fintype ι]

/-- The linear map `(A, L) ↦ (A_e, L_e)`. -/
def pairE (e : ι) : (ι → Lie N) × (ι → Lie N) →L[ℝ] Lie N × Lie N :=
  ((ContinuousLinearMap.proj e).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((ContinuousLinearMap.proj e).comp (ContinuousLinearMap.snd ℝ _ _))

/-- `Bch(A, L)_e = bch(A_e, L_e)`. -/
def Bch (p : (ι → Lie N) × (ι → Lie N)) : ι → Lie N := fun e => bchL N (p.1 e, p.2 e)

theorem contDiffAt_Bch (n : ℕ) : ContDiffAt ℝ n (Bch (N := N) (ι := ι)) 0 := by
  refine contDiffAt_pi.2 fun e => ?_
  have h : ContDiffAt ℝ n (bchL N) (pairE e 0) := by
    rw [map_zero]; exact contDiffAt_bchL.of_le (WithTop.coe_le_coe.2 le_top)
  exact h.comp _ (pairE e).contDiff.contDiffAt

omit [Fintype ι] in
theorem Bch_zero : Bch (N := N) (ι := ι) 0 = 0 := by
  funext e; exact bchL_zero

theorem eventually_expSU_Bch : ∀ᶠ p in 𝓝 (0 : (ι → Lie N) × (ι → Lie N)),
    ∀ e, expSU (Bch p e) = expSU (p.1 e) * expSU (p.2 e) := by
  refine eventually_all.2 fun e => ?_
  have ht : Tendsto (pairE (N := N) e) (𝓝 0) (𝓝 0) := by
    have := (pairE (N := N) (ι := ι) e).continuous.tendsto 0
    rwa [map_zero] at this
  exact ht.eventually eventually_expSU_bchL

end YMFlow.M2.Proofs.FixedField.S1
