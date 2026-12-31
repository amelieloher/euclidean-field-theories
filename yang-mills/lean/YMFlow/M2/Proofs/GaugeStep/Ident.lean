module

public import YMFlow.M2.Proofs.GaugeStep.Qeval
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc12
public import YMFlow.Lib.Taylor.Taylor11
import YMFlow.Lib.Taylor.Taylor38

/-!
# The identities of one term (l.gauge, helper)

* `chain_id`: the chain rule of order three for `G_q^{Ψ} ∘ Q = G_q^{A} ∘ snd` at `0`.
* `term_id2` (`σ = 1`, Step 4 of the paper): the third derivative of the term at `A` at the links
  `e₁, e₂, e₃` in terms of the derivatives at `Ψ_1(A)`, all acting at single links.
* `term_id1` (`σ = 0`, Step 3 of the paper): the derivative of (e.orbit) twice differentiated, in the forms
  summed in `Terms`.
-/

public section

noncomputable section

open Filter Topology Set
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GaugeStep

open YMFlow YMFlow.M2

variable {N : ℕ} {β : ℝ}

section Ident

variable {c₁ : ℝ} (h : SUF N c₁) (R : WeaklyLocal N β) (q : Pt ℤ × Finset (Link ℤ)) (t σ : ℝ)
  (A : Field ℤ (Lie N)) (φ : Pt ℤ → Lie N) (ht : t = β ^ (-(1 : ℝ) / 2)) (htp : 0 < t)
  (hz : ∀ f, ‖zs t σ A φ f‖ ≤ c₁ / 6)
include h ht htp hz

theorem chain_id (c a b : ℝ × (Lib.Misc.supp q → Lie N)) :
    iteratedFDeriv ℝ 3 (Lib.Taylor.Gt R q (Lib.Misc.supp q) A) 0 ![c.2, a.2, b.2] =
      iteratedFDeriv ℝ 3 (Lib.Taylor.Gt R q (Lib.Misc.supp q) (Psi t σ A φ)) 0
          ![fderiv ℝ (Qs t σ A φ (Lib.Misc.supp q)) 0 c, fderiv ℝ (Qs t σ A φ (Lib.Misc.supp q)) 0 a,
            fderiv ℝ (Qs t σ A φ (Lib.Misc.supp q)) 0 b] +
        iteratedFDeriv ℝ 2 (Lib.Taylor.Gt R q (Lib.Misc.supp q) (Psi t σ A φ)) 0
          ![iteratedFDeriv ℝ 2 (Qs t σ A φ (Lib.Misc.supp q)) 0 ![c, a], fderiv ℝ (Qs t σ A φ (Lib.Misc.supp q)) 0 b] +
        iteratedFDeriv ℝ 2 (Lib.Taylor.Gt R q (Lib.Misc.supp q) (Psi t σ A φ)) 0
          ![iteratedFDeriv ℝ 2 (Qs t σ A φ (Lib.Misc.supp q)) 0 ![c, b], fderiv ℝ (Qs t σ A φ (Lib.Misc.supp q)) 0 a] +
        iteratedFDeriv ℝ 2 (Lib.Taylor.Gt R q (Lib.Misc.supp q) (Psi t σ A φ)) 0
          ![fderiv ℝ (Qs t σ A φ (Lib.Misc.supp q)) 0 c, iteratedFDeriv ℝ 2 (Qs t σ A φ (Lib.Misc.supp q)) 0 ![a, b]] +
        fderiv ℝ (Lib.Taylor.Gt R q (Lib.Misc.supp q) (Psi t σ A φ)) 0
          (iteratedFDeriv ℝ 3 (Qs t σ A φ (Lib.Misc.supp q)) 0 ![c, a, b]) := by
  have hG := Lib.Taylor.Gt_contDiff h.log h.pos R q (subset_refl _) A
  have hG' := Lib.Taylor.Gt_contDiff h.log h.pos R q (subset_refl _) (Psi t σ A φ)
  rw [← iter_snd hG c a b,
    ((Qs_loc h t σ A φ R q ht htp hz).iteratedFDeriv ℝ 3).eq_of_nhds.symm,
    chain3 hG' (Qs_contDiffAt h t σ A φ (Lib.Misc.supp q) hz) c a b, Qs_zero]

/-- **The identity of Step 4** (`σ = 1`). -/
theorem term_id2 (e₁ e₂ e₃ : Link ℤ) (X₁ X₂ X₃ : Lie N) :
    Mq R q A ![e₁, e₂, e₃] ![X₁, X₂, X₃] =
      Mq R q (Psi t σ A φ) ![e₁, e₂, e₃]
          ![K1 t σ A φ e₁ (mid t X₁), K1 t σ A φ e₂ (mid t X₂), K1 t σ A φ e₃ (mid t X₃)] +
        Mq R q (Psi t σ A φ) ![e₁, e₃]
          ![if e₂ = e₁ then K2 t σ A φ e₁ (mid t X₁) (mid t X₂) else 0, K1 t σ A φ e₃ (mid t X₃)] +
        Mq R q (Psi t σ A φ) ![e₁, e₂]
          ![if e₃ = e₁ then K2 t σ A φ e₁ (mid t X₁) (mid t X₃) else 0, K1 t σ A φ e₂ (mid t X₂)] +
        Mq R q (Psi t σ A φ) ![e₁, e₂]
          ![K1 t σ A φ e₁ (mid t X₁), if e₃ = e₂ then K2 t σ A φ e₂ (mid t X₂) (mid t X₃) else 0] +
        Mq R q (Psi t σ A φ) ![e₁]
          ![if e₂ = e₁ ∧ e₃ = e₁ then K3 t σ A φ e₁ (mid t X₁) (mid t X₂) (mid t X₃) else 0] := by
  have h1 := chain_id h R q t σ A φ ht htp hz (dA (Lib.Misc.supp q) e₁ X₁) (dA (Lib.Misc.supp q) e₂ X₂)
    (dA (Lib.Misc.supp q) e₃ X₃)
  rw [d1A h t σ A φ _ hz, d1A h t σ A φ _ hz, d1A h t σ A φ _ hz, d2AA h t σ A φ _ hz,
    d2AA h t σ A φ _ hz, d2AA h t σ A φ _ hz, d3AAA h t σ A φ _ hz, fderiv_eq_iter1] at h1
  rw [Mq_apply3, Mq_apply3, Mq_apply2, Mq_apply2, Mq_apply2, Mq_apply1]
  exact h1

omit hz in
/-- **The identity of Step 3** (`σ = 0`): with `V_f = K1(wv_f)`, `Y₁ = K2_e(wv_e, X)`,
`Y₂ = K2(wv, Y)`, `Y₃ = K2_e(X, Y_e)`, `Y₄ = K3_e(wv_e, X, Y_e)`, the sum of the five forms vanishes. -/
theorem term_id1 (hz : ∀ f, ‖zs t 0 A φ f‖ ≤ c₁ / 6) (hA : ∀ f, t * ‖A f‖ < c₁ / 3) (e : Link ℤ) (X : Lie N) (Y : Field ℤ (Lie N)) :
    iteratedFDeriv ℝ 3 (Lib.Taylor.Gt R q (Lib.Misc.supp q) A) 0 ![atL (Lib.Misc.supp q) e X, Lib.Misc.rT (Lib.Misc.supp q) Y,
        Lib.Misc.rT (Lib.Misc.supp q) (fun f => K1 t 0 A φ f (wv t φ f))] +
      iteratedFDeriv ℝ 2 (Lib.Taylor.Gt R q (Lib.Misc.supp q) A) 0
        ![atL (Lib.Misc.supp q) e (K2 t 0 A φ e (wv t φ e) (mid t X)), Lib.Misc.rT (Lib.Misc.supp q) Y] +
      iteratedFDeriv ℝ 2 (Lib.Taylor.Gt R q (Lib.Misc.supp q) A) 0
        ![atL (Lib.Misc.supp q) e X, Lib.Misc.rT (Lib.Misc.supp q) (fun f => K2 t 0 A φ f (wv t φ f) (mid t (Y f)))] +
      iteratedFDeriv ℝ 2 (Lib.Taylor.Gt R q (Lib.Misc.supp q) A) 0
        ![atL (Lib.Misc.supp q) e (K2 t 0 A φ e (mid t X) (mid t (Y e))),
          Lib.Misc.rT (Lib.Misc.supp q) (fun f => K1 t 0 A φ f (wv t φ f))] +
      iteratedFDeriv ℝ 1 (Lib.Taylor.Gt R q (Lib.Misc.supp q) A) 0
        ![atL (Lib.Misc.supp q) e (K3 t 0 A φ e (wv t φ e) (mid t X) (mid t (Y e)))] = 0 := by
  have hc1 : 0 < c₁ := h.log.1
  have hPsi : Psi t 0 A φ = A := Psi_zero h t A φ htp fun f => by linarith [hA f]
  have hG := Lib.Taylor.Gt_contDiff h.log h.pos R q (subset_refl _) A
  have h1 := chain_id h R q t 0 A φ ht htp hz (dS (Lib.Misc.supp q)) (dA (Lib.Misc.supp q) e X) (dY (Lib.Misc.supp q) Y)
  have hX : K1 t 0 A φ e (mid t X) = X := K1_mid_zero h htp A φ e (hA e) X
  have hY : (fun f => K1 t 0 A φ f (mid t (Y f))) = Y := funext fun f => K1_mid_zero h htp A φ f (hA f) _
  rw [d1S h t 0 A φ _ hz, d1A h t 0 A φ _ hz, d1Y h t 0 A φ _ hz, d2SA h t 0 A φ _ hz,
    d2SY h t 0 A φ _ hz, d2AY h t 0 A φ _ hz, d3SAY h t 0 A φ _ hz, hX, hY, hPsi,
    fderiv_eq_iter1] at h1
  have h0 : iteratedFDeriv ℝ 3 (Lib.Taylor.Gt R q (Lib.Misc.supp q) A) 0
      ![(dS (Lib.Misc.supp q)).2, (dA (Lib.Misc.supp q) e X).2, (dY (Lib.Misc.supp q) Y).2] = 0 :=
    ContinuousMultilinearMap.map_coord_zero _ (0 : Fin 3) rfl
  rw [h0] at h1
  rw [sym3 hG.contDiffAt, sym2 (hG.contDiffAt.of_le (by norm_num)) (Lib.Misc.rT (Lib.Misc.supp q) _) (atL (Lib.Misc.supp q) e X),
    sym2 (hG.contDiffAt.of_le (by norm_num)) (Lib.Misc.rT (Lib.Misc.supp q) _) (atL (Lib.Misc.supp q) e _)] at h1
  exact h1.symm

end Ident

end YMFlow.M2.Proofs.GaugeStep
