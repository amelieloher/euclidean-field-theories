module

public import SigmaModel.Statements.Point.Tail
public import SigmaModel.Statements.Excess.Count
public import SigmaModel.Statements.Excess.Rectangle
public import SigmaModel.Proofs.Excess.RealTime.RealTime

/-! # PointTailSpectrum, L7822–L7829
The half-width excited count controls every excited eigenvalue, and the
nonnegative cylinder rate bounds the shortened normalized trace by the pressure excess.
-/

public section

namespace SigmaModel

private theorem excited_term_le {n w : ℕ} {β : ℝ} (S : CountSpectrum n β w)
    {t : ℝ} (hs : Summable (fun i : {i : S.Index // i ≠ S.top} => S.weight i.val ^ t))
    (i : S.Index) (hi : i ≠ S.top) :
    S.weight i ^ t ≤ S.excited t := by
  exact hs.le_tsum ⟨i, hi⟩ (fun j _ =>
    Real.rpow_nonneg (div_nonneg (S.isEigenbasis j.val).1.1 S.norm_pos.le) t)


private theorem gap_of_half_count {n R : ℕ} {β A d r : ℝ}
    (S : CountSpectrum n β R) (hR : 3 ≤ R)
    (hd : 0 < d) (hr : 0 < r)
    (hlarge : (2 * A / d) * r ≤ R)
    (hs : Summable (fun i : {i : S.Index // i ≠ S.top} =>
      S.weight i.val ^ (((R + 1) / 2 : ℕ) : ℝ)))
    (hcount : S.excited (((R + 1) / 2 : ℕ) : ℝ) ≤ A * Real.exp (-(d * R / r))) :
    ∀ i, i ≠ S.top → S.weight i ≤ Real.exp (-(d / 2) / r) := by
  intro i hi
  let m : ℝ := ((R + 1) / 2 : ℕ)
  have hm' : (R + 1) / 2 ≤ R := by omega
  have hm : m ≤ R := by dsimp [m]; exact_mod_cast hm'
  have hmpos' : 0 < (R + 1) / 2 := by omega
  have hmpos : 0 < m := by dsimp [m]; exact_mod_cast hmpos'
  have hAr : 2 * A ≤ d * R / r := by
    have h := (le_div_iff₀ hr).2 hlarge
    have h' := (div_le_iff₀ hd).1 h
    calc
      2 * A ≤ R / r * d := h'
      _ = d * R / r := by ring
  have hAexp : A ≤ Real.exp (d * R / r / 2) := by
    calc
      A ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith [hAr])
  have hpow : S.weight i ^ m ≤ (Real.exp (-(d / 2) / r)) ^ m := by
    calc
      _ ≤ S.excited m := excited_term_le S hs i hi
      _ ≤ A * Real.exp (-(d * R / r)) := hcount
      _ ≤ Real.exp (d * R / r / 2) * Real.exp (-(d * R / r)) :=
        mul_le_mul_of_nonneg_right hAexp (Real.exp_nonneg _)
      _ = Real.exp (-(d / 2) / r * R) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(d / 2) / r * m) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hm
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hr.le))
      _ = _ := Real.exp_mul _ _
  exact (Real.rpow_le_rpow_iff
    (div_nonneg (S.isEigenbasis i).1.1 S.norm_pos.le)
    (Real.exp_nonneg _) hmpos).1 hpow


private theorem shortened_trace_le {n R : ℕ} {β p t C : ℝ}
    (S : CountSpectrum n β R) (hrate : 0 ≤ S.rate p) (ht : 0 ≤ t)
    (hexc : 0 ≤ S.excited t) (hpressure : S.realExcess p t ≤ C) :
    1 + S.excited t ≤ Real.exp C := by
  apply (Real.log_le_iff_le_exp (by linarith : 0 < 1 + S.excited t)).1
  unfold CountSpectrum.realExcess at hpressure
  linarith [mul_nonneg ht hrate]


theorem PointTailSpectrum.proof_of (htrace : CountTrace.Stmt) (hwindow : CountWindow.Stmt) :
    PointTailSpectrum.Stmt := by
  intro n hn a ha
  obtain ⟨A, d, β₁, hA, hd, hβ₁, htrace⟩ := htrace n hn
  obtain ⟨C₀, β₂, _, hβ₂, hwindow⟩ := hwindow n hn a ha
  refine ⟨d / 2, Real.exp C₀, max A (2 * A / d), max β₁ β₂,
    by positivity, Real.exp_pos _, hA.trans_le (le_max_left _ _),
    hβ₁.trans_le (le_max_left _ _), ?_⟩
  intro β p hβ hthreshold hp R _ hR haR D
  dsimp only
  let S := D β hβ R hR
  have hr : 0 < rBeta n β := Real.exp_pos _
  have hβ₁' := (le_max_left β₁ β₂).trans hthreshold
  have hβ₂' := (le_max_right β₁ β₂).trans hthreshold
  obtain ⟨hrate, hsum, _, _, _, _, hint⟩ :=
    CountRealTime.proof n hn β p hβ hp R hR S
  have hR' : (3 : ℝ) ≤ R := by exact_mod_cast hR
  constructor
  · intro hlarge
    have hlarge₁ : A * rBeta n β ≤ R :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le).trans hlarge
    have hlarge₂ : (2 * A / d) * rBeta n β ≤ R :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le).trans hlarge
    have hm : (2 : ℝ) ≤ ↑((R + 1) / 2 : ℕ) := by
      exact_mod_cast (show 2 ≤ (R + 1) / 2 by omega)
    have hsquare : 0 ≤ excess n β p R R := by
      rw [← hint R hR]
      exact (hsum R (by linarith)).2.2
    have hbound := (htrace β p hβ₁' hp D R hR hlarge₁).2
    have hbound' : excess n β p R R + S.excited (↑((R + 1) / 2 : ℕ) : ℝ) ≤
        A * Real.exp (-(d * R / rBeta n β)) := by
      simpa [CountFamily.s, CountFamily.eval, hβ, hR, S] using hbound
    exact gap_of_half_count S hR hd hr hlarge₂ (hsum _ hm).1 (by linarith)
  · intro t ht hshort htR
    let _ : NeZero t := ⟨by omega⟩
    have ht' : (3 : ℝ) ≤ t := by exact_mod_cast ht
    have htR' : (t : ℝ) ≤ R := by exact_mod_cast htR
    have hshort' : 3 * (R : ℝ) ≤ 4 * (t : ℝ) := by exact_mod_cast hshort
    have hpressure := (hwindow β p hβ₂' hp R haR).2 t R
      (by linarith) (by linarith) (by linarith) (by linarith)
    have hreal : S.realExcess p t ≤ C₀ := by
      rw [hint t ht]
      exact hpressure.2
    exact shortened_trace_le S hrate (by linarith) (hsum t (by linarith)).2.1 hreal

end SigmaModel
