module

public import YMFlow.M2.Proofs.Remainder.RemG
public import YMFlow.M2.Proofs.Remainder.Mx
import YMFlow.Lib.Misc.Misc19
import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor28

/-!
# The first derivative of `𝓡_m` at `A = 0` vanishes term by term (x.remainder, `FirstDeriv`)

For a term `g(exp(sA))` with `g` invariant under the constant gauge transformations, the derivative
at `0` in the direction `X` at `e` is `s Dg(1)[X δ_e]`, a linear functional of `X` invariant under
`Ad_V`; it is `0` by the commutant lemma (M1 `Commutant`, part (4)).
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.Remainder

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem dirDeriv_one_eq {g : Field ℤ (SU N) → ℝ} {Z : Finset (Link ℤ)}
    (hg : DependsOn g (Z : Set (Link ℤ))) (hk : ContDiffAt ℝ 1 (chart g Z 1) 0) (e : Link ℤ)
    (X : Lie N) :
    dirDeriv (fun A => g (expField A)) 0 ![e] ![X] = fderiv ℝ (chart g Z 1) 0 (Lib.Taylor.atZ Z e X) := by
  unfold dirDeriv
  rw [Lib.Taylor.slice_fun_eq hg]
  have h0 : ContDiffAt ℝ ((1 : ℕ) : WithTop ℕ∞) (chart g Z 1) (Lib.Taylor.sliceZ Z ![e] ![X] 0) := by
    rw [map_zero]; simpa using hk
  rw [Lib.Taylor.iteratedFDeriv_comp_clm_at _ h0 le_rfl, map_zero]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [iteratedFDeriv_one_apply]
  congr 1
  rw [Lib.Taylor.sliceZ_apply]
  simp [Pi.single_apply]

theorem fderiv_chart_ad {g : Field ℤ (SU N) → ℝ} {Z : Finset (Link ℤ)}
    (hk : ContDiffAt ℝ 1 (chart g Z 1) 0)
    (hconj : ∀ (V : SU N) U, g (gaugeAct (fun _ => V) U) = g U) (V : SU N) (B : Z → Lie N) :
    fderiv ℝ (chart g Z 1) 0 (Lib.Taylor.adZ Z V B) = fderiv ℝ (chart g Z 1) 0 B := by
  have hd : DifferentiableAt ℝ (chart g Z 1) (Lib.Taylor.adZ Z V 0) := by
    rw [map_zero]; exact hk.differentiableAt one_ne_zero
  have e1 := fderiv_comp (0 : Z → Lie N) hd (Lib.Taylor.adZ Z V).differentiableAt
  have e2 : chart g Z 1 ∘ Lib.Taylor.adZ Z V = chart g Z 1 := funext fun a => Lib.Taylor.chart_adZ Z hconj V a
  rw [e2, map_zero, ContinuousLinearMap.fderiv] at e1
  conv_rhs => rw [e1]
  rfl

theorem dirDeriv_first_zero {g : Field ℤ (SU N) → ℝ} {Z : Finset (Link ℤ)}
    (hg : DependsOn g (Z : Set (Link ℤ))) (hk : ContDiffAt ℝ 1 (chart g Z 1) 0)
    (hconj : ∀ (V : SU N) U, g (gaugeAct (fun _ => V) U) = g U) {s : ℝ} (hs : s ≠ 0)
    (e : Link ℤ) (X : Lie N) :
    dirDeriv (fun A => g (expField (s • A))) 0 ![e] ![X] = 0 := by
  rw [dirDeriv_smul (fun A => g (expField A)) hs, dirDeriv_one_eq hg hk]
  let f : Lie N →ₗ[ℝ] ℝ := (fderiv ℝ (chart g Z 1) 0).toLinearMap ∘ₗ Lib.Taylor.atZL Z e
  have hf : f = 0 := (Lib.Misc.commutant N).2.2.2 f fun V X => by
    show fderiv ℝ (chart g Z 1) 0 (Lib.Taylor.atZ Z e (adSU V X)) = fderiv ℝ (chart g Z 1) 0 (Lib.Taylor.atZ Z e X)
    rw [Lib.Taylor.atZ_adZ, fderiv_chart_ad hk hconj]
  have h1 : f X = 0 := by rw [hf]; rfl
  rw [show fderiv ℝ (chart g Z 1) 0 (Lib.Taylor.atZ Z e X) = f X from rfl, h1, mul_zero]

/-- The clause `FirstDeriv`. -/
theorem firstDeriv : M2.Remainder.FirstDeriv N ε K := by
  intro q c' Cj' F m hm W i e X
  have hβ := (F.adm m hm).three_le
  have hs : F.βs m ^ (-(1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
  have e1 : F.remTerm m hm q W i =
      fun A => remG F m hm q W i (expField (F.βs m ^ (-(1 : ℝ) / 2) • A)) :=
    funext (remTerm_eq F m hm q W i)
  rw [e1]
  exact dirDeriv_first_zero (remG_dep F m hm q W i)
    (((remG_ck F m hm q W i) 1).of_le (by norm_num)) (fun V U => remG_gauge F m hm q W i _ U) hs e X

end YMFlow.M2.Proofs.Remainder
