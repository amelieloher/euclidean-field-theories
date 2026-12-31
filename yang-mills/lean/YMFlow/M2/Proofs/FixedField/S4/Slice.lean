module

public import YMFlow.M2.Proofs.FixedField.S4.FaaLim
public import YMFlow.M1.Defs.Derivs
public import YMFlow.Defs.Lattice
public import YMFlow.Lib.Taylor.Taylor02

/-!
# l.fixedfield, helper: convergence of slice derivatives of `Ψ(F_1, …, F_m)`

`dirDeriv` of a sub-slice is a derivative of the slice in unit directions (`dirDeriv_sub`). For finitely many
functions `F_i` on `ℤ⁴` and `F^L_i` on the tori, smooth along slices, with the values and the slice derivatives of
order `≤ n` of `F^L_i` along `p(fs)` converging to those of `F_i` along `fs`, and `Ψ` `C^n` at `(F_i(0))_i`, the
slice derivatives of `Ψ(F^L)` converge to that of `Ψ(F)` (`slice_tendsto`, from `faa_tendsto`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

open YMFlow.Lib.Taylor (iteratedFDeriv_comp_clm_at)

namespace YMFlow.M2.Proofs.FixedField.S4

open YMFlow

variable {N : ℕ} {R : Type} [CommRing R] [DecidableEq R]

/-- `s ↦ Σ_j s_j e_{v j}`. -/
def subL {n k : ℕ} (v : Fin k → Fin n) : (Fin k → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ∑ j, (ContinuousLinearMap.proj j).smulRight (Pi.single (v j) (1 : ℝ))

theorem subL_single {n k : ℕ} (v : Fin k → Fin n) (j : Fin k) :
    subL v (Pi.single j 1) = Pi.single (v j) 1 := by
  simp only [subL, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply]
  rw [Finset.sum_eq_single j (fun j' _ hj' => by simp [hj']) (by simp)]
  simp

omit [CommRing R] in
/-- The derivative of a sub-slice. -/
theorem dirDeriv_sub {n k : ℕ} (F : Field R (Lie N) → ℝ) (es : Fin n → Link R) (Xs : Fin n → Lie N)
    (v : Fin k → Fin n)
    (hF : ContDiffAt ℝ k (fun t : Fin n → ℝ => F (0 + ∑ i, t i • atLink (es i) (Xs i))) 0) :
    iteratedFDeriv ℝ k (fun t : Fin n → ℝ => F (0 + ∑ i, t i • atLink (es i) (Xs i))) 0
        (fun j => Pi.single (v j) 1) = dirDeriv F 0 (fun j => es (v j)) (fun j => Xs (v j)) := by
  have hcomp : (fun s : Fin k → ℝ => F (0 + ∑ j, s j • atLink (es (v j)) (Xs (v j)))) =
      (fun t : Fin n → ℝ => F (0 + ∑ i, t i • atLink (es i) (Xs i))) ∘ subL v := by
    funext s
    simp only [Function.comp_apply]
    congr 2
    simp only [subL, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (v j) (fun i _ hi => by simp [Ne.symm hi]) (by simp)]
    simp
  have hF' : ContDiffAt ℝ k (fun t : Fin n → ℝ => F (0 + ∑ i, t i • atLink (es i) (Xs i))) (subL v 0) := by
    rw [map_zero]; exact hF
  unfold dirDeriv
  rw [hcomp, iteratedFDeriv_comp_clm_at (subL v) hF' le_rfl, map_zero]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, subL_single]

/-- A component of the derivative of a curve in `ι → ℝ`. -/
theorem iteratedFDeriv_pi_apply {ι : Type} [Fintype ι] {n k : ℕ} {c : (Fin n → ℝ) → (ι → ℝ)}
    (hc : ContDiffAt ℝ k c 0) (w : Fin k → Fin n → ℝ) (i : ι) :
    iteratedFDeriv ℝ k c 0 w i = iteratedFDeriv ℝ k (fun t => c t i) 0 w := by
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).iteratedFDeriv_comp_left hc
    (i := k) le_rfl
  have h2 := congrArg (fun M => M w) h
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    ContinuousLinearMap.proj_apply] at h2
  exact h2.symm

/-- **Convergence of slice derivatives.** -/
theorem slice_tendsto {ι : Type} [Fintype ι] {n : ℕ} (Ψ : (ι → ℝ) → ℝ) (Fz : ι → Field ℤ (Lie N) → ℝ)
    (FT : (Lc : ℕ+) → ι → Field (Torus Lc) (Lie N) → ℝ) (fs : Fin n → Link ℤ) (Ys : Fin n → Lie N)
    (hΨ : ContDiffAt ℝ n Ψ (fun i => Fz i 0)) (hz : ∀ i, SmoothSlicesAt n (Fz i) 0)
    (hT : ∀ᶠ Lc in atTop, ∀ i, SmoothSlicesAt n (FT Lc i) 0)
    (h0 : ∀ i, Tendsto (fun Lc => FT Lc i 0) atTop (𝓝 (Fz i 0)))
    (hd : ∀ i, ∀ k ≤ n, ∀ v : Fin k → Fin n,
      Tendsto (fun Lc => dirDeriv (FT Lc i) 0 (fun j => projLink Lc (fs (v j))) (fun j => Ys (v j))) atTop
        (𝓝 (dirDeriv (Fz i) 0 (fun j => fs (v j)) (fun j => Ys (v j))))) :
    Tendsto (fun Lc => dirDeriv (fun B => Ψ fun i => FT Lc i B) 0 (fun j => projLink Lc (fs j)) Ys) atTop
      (𝓝 (dirDeriv (fun B => Ψ fun i => Fz i B) 0 fs Ys)) := by
  set c : (Fin n → ℝ) → (ι → ℝ) := fun t i => Fz i (0 + ∑ j, t j • atLink (fs j) (Ys j)) with hcdef
  set cs : ℕ+ → (Fin n → ℝ) → (ι → ℝ) := fun Lc t i =>
    FT Lc i (0 + ∑ j, t j • atLink (projLink Lc (fs j)) (Ys j)) with hcsdef
  have hc : ContDiffAt ℝ n c 0 := contDiffAt_pi.2 fun i => hz i n fs Ys
  have hcs : ∀ᶠ Lc in atTop, ContDiffAt ℝ n (cs Lc) 0 := by
    filter_upwards [hT] with Lc h
    exact contDiffAt_pi.2 fun i => h i n _ Ys
  have hc0 : c 0 = fun i => Fz i 0 := by
    funext i
    simp [hcdef]
  have hcs0 : ∀ Lc, cs Lc 0 = fun i => FT Lc i 0 := fun Lc => by
    funext i
    simp [hcsdef]
  have hd' : ∀ k ≤ n, ∀ v : Fin k → Fin n,
      Tendsto (fun Lc => iteratedFDeriv ℝ k (cs Lc) 0 (fun j => Pi.single (v j) 1)) atTop
        (𝓝 (iteratedFDeriv ℝ k c 0 (fun j => Pi.single (v j) 1))) := by
    intro k hk v
    have hkn : (k : WithTop ℕ∞) ≤ n := by exact_mod_cast hk
    have hck : ContDiffAt ℝ k c 0 := hc.of_le hkn
    refine tendsto_pi_nhds.2 fun i => ?_
    rw [iteratedFDeriv_pi_apply hck, dirDeriv_sub (Fz i) fs Ys v ((hz i n fs Ys).of_le hkn)]
    refine (hd i k hk v).congr' ?_
    filter_upwards [hT] with Lc h
    rw [iteratedFDeriv_pi_apply ((contDiffAt_pi.2 fun i => h i n _ Ys).of_le hkn),
      dirDeriv_sub (FT Lc i) _ Ys v ((h i n _ Ys).of_le hkn)]
  have h0' : Tendsto (fun Lc => cs Lc 0) atTop (𝓝 (c 0)) := by
    simp only [hcs0, hc0]
    exact tendsto_pi_nhds.2 h0
  have hΨ' : ContDiffAt ℝ n Ψ (c 0) := by rw [hc0]; exact hΨ
  exact faa_tendsto hΨ' hc hcs h0' hd'

end YMFlow.M2.Proofs.FixedField.S4
