module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Convergence of the jets of a logarithm

General facts used for `RegularFreeEnergy` (P2:L2602–2604, L2697). If the values of the
derivatives of `f a` at a point, on all subtuples of a tuple of directions, converge to those
of `g`, and `g` is positive there, then the derivative of `log (f a)` on the tuple converges to
that of `log g`. The second form is for free energies: it removes the area constant.
-/

public section

open Filter
open scoped Topology

namespace SigmaModel.RegularFreeEnergy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : Type*} {l : Filter α}

/-- Faà di Bruno: the derivative of a logarithm depends continuously on the derivatives of the
function, one tuple of directions at a time. -/
theorem tendsto_iteratedFDeriv_log {f : α → E → ℝ} {g : E → ℝ} {x : E} {k : ℕ}
    (hf : ∀ᶠ a in l, ContDiffAt ℝ k (f a) x) (hg : ContDiffAt ℝ k g x) (hx : 0 < g x)
    (v : Fin k → E)
    (h : ∀ j ≤ k, ∀ σ : Fin j → Fin k,
      Tendsto (fun a => iteratedFDeriv ℝ j (f a) x (v ∘ σ)) l
        (𝓝 (iteratedFDeriv ℝ j g x (v ∘ σ)))) :
    Tendsto (fun a => iteratedFDeriv ℝ k (fun y => Real.log (f a y)) x v) l
      (𝓝 (iteratedFDeriv ℝ k (fun y => Real.log (g y)) x v)) := by
  have hval : Tendsto (fun a => f a x) l (𝓝 (g x)) := by
    simpa using h 0 (Nat.zero_le _) Fin.elim0
  have hlog : ∀ y : ℝ, 0 < y → ContDiffAt ℝ k Real.log y :=
    fun y hy => Real.contDiffAt_log.2 hy.ne'
  have key : ∀ u : E → ℝ, ContDiffAt ℝ k u x → 0 < u x →
      iteratedFDeriv ℝ k (fun y => Real.log (u y)) x v =
        ∑ c : OrderedFinpartition k, iteratedFDeriv ℝ c.length Real.log (u x)
          (fun m => iteratedFDeriv ℝ (c.partSize m) u x (v ∘ c.emb m)) := by
    intro u hu hu0
    have e := iteratedFDeriv_comp (𝕜 := ℝ) (g := Real.log) (f := u) (x := x) (n := k)
      (hlog _ hu0) hu (i := k) le_rfl
    rw [show (fun y => Real.log (u y)) = Real.log ∘ u from rfl, e]
    simp only [FormalMultilinearSeries.taylorComp, sum_apply]
    rfl
  have hlim : Tendsto (fun a => ∑ c : OrderedFinpartition k,
      iteratedFDeriv ℝ c.length Real.log (f a x)
        (fun m => iteratedFDeriv ℝ (c.partSize m) (f a) x (v ∘ c.emb m))) l
      (𝓝 (∑ c : OrderedFinpartition k, iteratedFDeriv ℝ c.length Real.log (g x)
        (fun m => iteratedFDeriv ℝ (c.partSize m) g x (v ∘ c.emb m)))) := by
    refine tendsto_finsetSum _ fun c _ => ?_
    have h1 : Tendsto (fun a => iteratedFDeriv ℝ c.length Real.log (f a x)) l
        (𝓝 (iteratedFDeriv ℝ c.length Real.log (g x))) :=
      ((hlog _ hx).continuousAt_iteratedFDeriv (k := c.length)
        (by exact_mod_cast c.length_le)).tendsto.comp hval
    have h2 : Tendsto (fun a => fun m => iteratedFDeriv ℝ (c.partSize m) (f a) x (v ∘ c.emb m)) l
        (𝓝 (fun m => iteratedFDeriv ℝ (c.partSize m) g x (v ∘ c.emb m))) :=
      tendsto_pi_nhds.2 fun m => h _ (c.partSize_le m) (c.emb m)
    exact (continuous_eval.tendsto _).comp (h1.prodMk_nhds h2)
  rw [key g hg hx]
  refine hlim.congr' ?_
  filter_upwards [hf, hval.eventually (lt_mem_nhds hx)] with a ha ha0
  exact (key _ ha ha0).symm

/-- If the derivatives of `exp (-b * H a)` converge to `A` times those of `exp (-b * F)`, then
the derivatives of positive order of `H a` converge to those of `F`. -/
theorem tendsto_iteratedFDeriv_of_exp {H : α → E → ℝ} {F : E → ℝ} {x : E} {k : ℕ}
    {b A : ℝ} (hb : b ≠ 0) (hA : 0 < A) (hk : k ≠ 0)
    (hH : ∀ᶠ a in l, ContDiffAt ℝ k (H a) x) (hF : ContDiffAt ℝ k F x) (v : Fin k → E)
    (h : ∀ j ≤ k, ∀ σ : Fin j → Fin k,
      Tendsto (fun a => iteratedFDeriv ℝ j (fun y => Real.exp (-b * H a y)) x (v ∘ σ)) l
        (𝓝 (A * iteratedFDeriv ℝ j (fun y => Real.exp (-b * F y)) x (v ∘ σ)))) :
    Tendsto (fun a => iteratedFDeriv ℝ k (H a) x v) l (𝓝 (iteratedFDeriv ℝ k F x v)) := by
  have hexp : ∀ u : E → ℝ, ContDiffAt ℝ k u x →
      ContDiffAt ℝ k (fun y => Real.exp (-b * u y)) x :=
    fun u hu => (contDiffAt_const.mul hu).exp
  have hsmul : ∀ (j : ℕ) (u : E → ℝ), ContDiffAt ℝ j u x →
      iteratedFDeriv ℝ j (fun y => A * u y) x = A • iteratedFDeriv ℝ j u x :=
    fun j u hu => iteratedFDeriv_const_smul_apply' (a := A) hu
  have hlim := tendsto_iteratedFDeriv_log (l := l) (f := fun a y => Real.exp (-b * H a y))
    (g := fun y => A * Real.exp (-b * F y)) (x := x) (k := k)
    (hH.mono fun a ha => hexp _ ha) (contDiffAt_const.mul (hexp _ hF))
    (mul_pos hA (Real.exp_pos _)) v (fun j hj σ => by
      rw [hsmul j _ ((hexp _ hF).of_le (by exact_mod_cast hj))]
      exact h j hj σ)
  have hscale : ∀ u : E → ℝ, ContDiffAt ℝ k u x →
      iteratedFDeriv ℝ k (fun y => -b * u y) x v = -b * iteratedFDeriv ℝ k u x v := by
    intro u hu
    rw [show (fun y => -b * u y) = (fun y => (-b) • u y) from rfl,
      iteratedFDeriv_const_smul_apply' hu]
    rfl
  have hR : iteratedFDeriv ℝ k (fun y => Real.log (A * Real.exp (-b * F y))) x v =
      -b * iteratedFDeriv ℝ k F x v := by
    have e : (fun y => Real.log (A * Real.exp (-b * F y))) =
        (fun _ => Real.log A) + fun y => -b * F y := by
      funext y
      rw [Pi.add_apply, Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hF' : ContDiffAt ℝ k (fun y => -b * F y) x := contDiffAt_const.mul hF
    rw [e, iteratedFDeriv_add_apply contDiffAt_const hF', iteratedFDeriv_const_of_ne hk]
    simpa using hscale F hF
  rw [hR] at hlim
  have h2 : Tendsto (fun a => -b * iteratedFDeriv ℝ k (H a) x v) l
      (𝓝 (-b * iteratedFDeriv ℝ k F x v)) := by
    refine hlim.congr' ?_
    filter_upwards [hH] with a ha
    simp only [Real.log_exp]
    exact hscale _ ha
  have h3 := h2.const_mul (-b)⁻¹
  simpa only [inv_mul_cancel_left₀ (neg_ne_zero.2 hb)] using h3

end SigmaModel.RegularFreeEnergy
