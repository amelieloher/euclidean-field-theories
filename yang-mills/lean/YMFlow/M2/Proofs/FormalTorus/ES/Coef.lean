module

public import YMFlow.M2.Proofs.FormalTorus.ES.Avg
public import YMFlow.M2.Proofs.FormalTorus.TB.Per
public import YMFlow.M2.Proofs.FormalTorus.SB.Seed
public import YMFlow.Lib.Majorant.Majorant01
public import YMFlow.Lib.Majorant.Majorant04
import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.Misc.Misc12

/-!
# x.formaltorus, helper: the comparison of the coefficients `FormalTorus.PartCoef`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function MeasureTheory

namespace YMFlow.M2.Proofs.FormalTorus.ES

open YMFlow YMFlow.M2 FZ

variable {N : ℕ} {ε : ℝ}

/-- The two covariances `perGammaZ`, `gammaZ` of one level, with majorants independent of the level and the torus. -/
theorem two_level (K : Construction N ε) (Kq : Kern) {c C ν κ : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hΓ : ∀ e e', |Kq.gamma K.params e e'| ≤ C * Real.exp (-(c * ldist e e')))
    (hJ : ∀ e f, |Kq.jmap K.params e f| ≤ C * Real.exp (-(c * pdist e.1 (coarseZ K.params.b f.1))))
    (hν : ν ≤ c / 2) (hκ : 0 ≤ κ) (hκc : κ ≤ c / 2) (Lf : ℕ+) :
    Two (posZ K.b) ν κ (Lib.Majorant.mGc c C * ENNReal.ofReal (Real.exp (-(κ * (Lf : ℝ))))) (gammaZ K Kq) (perGammaZ K Kq Lf)
      (jZ K Kq) (Lib.Majorant.Gm K.b c C) (fun _ _ => ENNReal.ofReal (C + (Lib.Majorant.mGc c C).toReal)) (Lib.Majorant.Sm K.b c C) (Lib.Majorant.SJm K.b c C)
      (ENNReal.ofReal (C + (Lib.Majorant.mGc c C).toReal)) (1 + ENNReal.ofReal C) (1 + ENNReal.ofReal C) (1 + Lib.Majorant.mGc c C)
      (Lib.Majorant.mGc c C) (1 + Lib.Majorant.mGc c C) where
  hp := FZ.dom_K K Kq hc hC hΓ hJ _ fun x y =>
    (TB.per_bound K Kq hc hC hΓ Lf x y).trans (le_add_of_nonneg_left hC)
  h0 := FZ.dom_K K Kq hc hC hΓ hJ _ fun x y => by
    have h1 : C * Real.exp (-(c * ldist x.1 y.1)) ≤ C * 1 := mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc.le (Nat.cast_nonneg _)))) hC
    have h2 : |gammaZ K Kq x y| ≤ C * Real.exp (-(c * ldist x.1 y.1)) := hΓ x.1 y.1
    have h3 : 0 ≤ (Lib.Majorant.mGc c C).toReal := ENNReal.toReal_nonneg
    linarith
  hE x y := TB.per_err K Kq hc hC hΓ Lf hκ hκc x y
  hδ := ENNReal.mul_ne_top (Lib.Majorant.mGc_ne_top c C) ENNReal.ofReal_ne_top
  hG := Lib.Majorant.rowG hc hC hν
  hS := Lib.Majorant.rowS K.b_pos.ne' hc hC hν
  hJ := Lib.Majorant.rowSJ K.b_pos.ne' hc hC hν

theorem coef_proof (K : Construction N ε) (hKm : KmAll.Stmt N ε K) (hFl : _root_.YMFlow.Fluctuation.Stmt N ε K) :
    _root_.YMFlow.M2.FormalTorus.PartCoef N ε K := by
  intro n Fd d j ν hν
  obtain ⟨c, C, hc, hC, hdec⟩ := Lib.Misc.decay_Km K hKm hFl
  have hFc := Lib.Misc.flow_c_pos Fd
  set ν₁ := min ν (min (c / 2) (Fd.c / 2))
  have hν₁ : 0 < ν₁ := lt_min hν (lt_min (by linarith) (by linarith))
  have h1 : ν₁ ≤ ν := min_le_left _ _
  have h2 : ν₁ ≤ c / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : ν₁ ≤ Fd.c / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨YB, hYB, hY⟩ := SB.seed_ybound Fd j hν₁.le h3
  have hM : 1 + Lib.Majorant.mGc c C ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, Lib.Majorant.mGc_ne_top c C⟩
  obtain ⟨C₀, hC₀, hb⟩ := dA_le (ν := ν₁) (ν' := ν₁ / 2) (κ := ν₁ / 4) (g := ENNReal.ofReal (C + (Lib.Majorant.mGc c C).toReal))
    (smax := 1 + ENNReal.ofReal C) (sJ := 1 + ENNReal.ofReal C) N (posZ K.b) (by linarith) (by linarith)
    (by linarith) ENNReal.ofReal_ne_top (Lib.Majorant.mGc_ne_top c C) le_self_add hM le_self_add hM hYB j d
  set A := ((Fintype.card (LieIdx N) : ℝ≥0∞) + 1) ^ d
  have hA : A ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩)
  refine ⟨ν₁ / 2, ν₁ / 4, (C₀ * (Lib.Majorant.mGc c C * A)).toReal, by linarith, by linarith, ?_⟩
  intro H m' Lc Lf f _ hf hwf
  obtain ⟨hΓ, hJ⟩ := hdec m'
  set e := ENNReal.ofReal (Real.exp (-(ν₁ / 4 * (Lf : ℝ))))
  have hF : Lib.Majorant.FN (posZ K.b) ν₁ (fun d s => ‖f.toFine K.b d s‖ₑ) ≤ A :=
    (Lib.Majorant.FN_toFine_le K.b f d hf).trans (mul_le_of_le_one_right zero_le ((Lib.Majorant.wnorm_mono h1 f).trans hwf))
  have hT := two_level K (Kseq K.params m') hc hC hΓ hJ h2 (κ := ν₁ / 4) (by linarith) (by linarith) Lf
  have hmain := hb _ _ _ _ _ _ _ _ (fun i => seedZ K H n (actionForms (Fd.W m')) i) _ (f.toFine K.b) _ hT
    (fun _ _ _ => le_rfl) (hY H m') (fun _ _ => le_rfl) (Lib.Majorant.toFine_degLE K.b hf) (ne_top_of_le_ne_top hA hF)
  refine (Lib.Majorant.wnorm_le_FN K.b_pos.ne' (by linarith) _).trans ?_
  have hle : Lib.Majorant.FN (posZ K.b ∘ Sum.inr) (ν₁ / 2) (fun d s =>
      ‖(formalAvgZPer (gammaZ K (Kseq K.params m')) (perGammaZ K (Kseq K.params m') Lf) (jZ K (Kseq K.params m'))
        (fun i => seedZ K H n (actionForms (Fd.W m')) i) j (f.toFine K.b) - avgLevel K H n Fd.W m' f j) d s‖ₑ) ≤
      C₀ * (Lib.Majorant.mGc c C * e * A) := by
    unfold avgLevel
    rw [← avgPer_self]
    exact hmain.trans (mul_le_mul_right (mul_le_mul_right hF _) _)
  refine hle.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top hC₀ (ENNReal.mul_ne_top (Lib.Majorant.mGc_ne_top c C) hA))]
  ring

end YMFlow.M2.Proofs.FormalTorus.ES
