module

public import SigmaModel.Statements.Lift.Moments
public import SigmaModel.Proofs.Loc.FreeMoment.Scales

/-! LiftOffsetBound, L4096–L4109. Combine the two complementary offset estimates. -/

public section

open MeasureTheory
open scoped ENNReal
namespace SigmaModel

theorem LiftOffsetBound.proof_of (hNear : LiftOffsetNear.Stmt)
    (hFar : LiftOffsetFar.Stmt) : LiftOffsetBound.Stmt := by
  classical
  intro n hn φ A F L inst hL hdy K CL σ d c C hr hc hC P Dlog H M₀ hP hH hM₀
    Dcut hDcut hfar p a h hp ha hh
  obtain ⟨Mn, hMn, hn'⟩ := hNear n hn φ A F L hL hdy K CL σ d c C hr hc hC
    P Dlog H M₀ hP hH hM₀ Dcut hDcut hfar p a h hp ha hh
  obtain ⟨Mf, hMf, hf'⟩ := hFar n hn φ A F L hL hdy K CL σ d c C hr hc hC
    P Dlog H M₀ hP hH hM₀ Dcut hDcut hfar p a h hp ha hh
  refine ⟨max Mn Mf, hMn.trans_le (le_max_left _ _), ?_⟩
  intro Jorder Cjet Cerror hCe
  obtain ⟨Wn, Pn, hWn, hPn, hn'⟩ := hn' Jorder Cjet Cerror hCe
  obtain ⟨Wf, Pf, hWf, hPf, hf'⟩ := hf' Jorder Cjet Cerror hCe
  refine ⟨Wn + Wf, max Pn Pf, add_pos hWn hWf, hPn.trans_le (le_max_left _ _), ?_⟩
  intro Pper hPper
  obtain ⟨Bn, hBn, hn'⟩ := hn' Pper ((le_max_left _ _).trans hPper)
  obtain ⟨Bf, hBf, hf'⟩ := hf' Pper ((le_max_right _ _).trans hPper)
  refine ⟨max Bn Bf, hBn.trans_le (le_max_left _ _), ?_⟩
  intro s β b B Y κ Cfree J m₀ t w it iw hform hκ htower hist hB
  dsimp only
  intro i hi D hmatch hlocal horder hupper hspec herr
  have hb : 1 ≤ b i := (LocFreeMoment.chordStrengthBounds hn hL hist.1 hH
    hist.2.1.le).2.1 i (Nat.le_of_lt i.isLt)
  have weaken (M : ℝ) (hM : M ≤ max Mn Mf) :
      ENNReal.ofReal (Cerror * (b i) ^ (-max Mn Mf)) ≤
        ENNReal.ofReal (Cerror * (b i) ^ (-M)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hb (neg_le_neg hM)) hCe.le)
  have hn'' := hn' s β b B Y κ Cfree J m₀ t w hform hκ htower hist
    ((le_max_left _ _).trans hB) i hi D hmatch hlocal horder hupper hspec
    (fun α => ⟨(herr α).1, (herr α).2.trans (weaken Mn (le_max_left _ _))⟩)
  have hf'' := hf' s β b B Y κ Cfree J m₀ t w hform hκ htower hist
    ((le_max_right _ _).trans hB) i hi D hmatch hlocal horder hupper hspec
    (fun α => ⟨(herr α).1, (herr α).2.trans (weaken Mf (le_max_right _ _))⟩)
  intro τ
  have hsum := add_le_add (hn'' τ) (hf'' τ)
  unfold TorusChain.liftOffsetNormOn at hsum ⊢
  simp only [Finset.filter_true] at ⊢
  simp only [← not_le] at hsum
  rw [Finset.sum_filter_add_sum_filter_not] at hsum
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul] at hsum
  exact hsum

end SigmaModel
