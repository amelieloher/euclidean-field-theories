module

public import SigmaModel.Statements.Tilt.PathTerm
public import SigmaModel.Statements.Tilt.FailRuns
public import SigmaModel.Statements.Tilt.Recorded
public import SigmaModel.Statements.Tilt.DescentRuns
public import SigmaModel.Statements.Tilt.LargeRules
public import SigmaModel.Proofs.Tilt.PathTerm.Family
public import SigmaModel.Proofs.Screen.PairScore.Geometry

/-!
# `TiltPathTerm`: one family of translated paths (P2:L5719–5733)

Hölder's inequality with exponents `s/p, 2q', 2q', q'`, where `s = (1+p)/2` and
`q' = 2(1+p)/(1-p)`, for "a uniform anchor, then the descent of the anchor". The endpoint and
the margins come from `TiltMarginChain`, the gains of both runs from `TiltPathGain`, the
failures from `TiltFailRuns`; the laws of the two runs are `TiltDescentRuns` with the records of
`TiltRecordedReference`, and `TiltFiniteGlue` extends the couplings of the records.

The order of the constants: `K, c₁, K'` depend on the rules, `C, Cs, C₀, p`; the size of the
errors, and with it `δ'`, the entropy rate and the cutoffs, also on `i, j, m, δ`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory SigmaModel.Compact SigmaModel.Stiff
  SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel

open TiltPathTerm in
/-- `TiltPathTerm` (P2:L5719–5733) from all its suppliers; `TiltPathTerm.proof_of` supplies
those which are proved. -/
theorem TiltPathTerm.of_suppliers (hMargin : TiltMarginChain.Stmt) (hGain : TiltPathGain.Stmt)
    (hFail : TiltFailRuns.Stmt) (hRec : TiltRecordedReference.Stmt)
    (hRuns : TiltDescentRuns.Stmt) : TiltPathTerm.Stmt := by
  have hboth := forLargeRules_and hGain
    (calRules_mono (Q := fun r => FreeInput r → _) (fun _ _ h _ => h) hFail)
  refine forLargeRules_mono (fun r hv h C P Cs hC hCs => ?_) hboth
  obtain ⟨⟨Hg, hHg, hgain⟩, Hf, c, _, hc, hfail⟩ := h
  refine ⟨max Hg Hf, le_max_of_le_left hHg, fun H hH C₀ c₀ hC₀ hc₀ p hp hp1 => ?_⟩
  -- the exponents
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (1+p)/2 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (1-p)/(2*(1+p)) := ⟨_, rfl⟩
  have hp0 : 0 < p := by linarith
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha1 : a < 1 := by rw [ha]; linarith
  have hpa : p ≤ a := by rw [ha]; linarith
  have he0 : 0 < e := by rw [he]; exact div_pos (by linarith) (by linarith)
  have he1 : e ≤ 1 := by
    rw [he, div_le_one (by linarith)]; linarith
  have hsum : p/a + 2*e = 1 := by
    have : 1 + p ≠ 0 := by positivity
    rw [ha, he]; field_simp; ring
  have hq1 : 1 ≤ p/e := by
    rw [one_le_div he0, he, div_le_iff₀ (by linarith)]; nlinarith
  obtain ⟨Kg, hKg, hgain⟩ := hgain H ((le_max_left _ _).trans hH) (p/e) hq1
  have hCL : 0 < r.CL := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCs0 : 0 < Cs a := hCs a ha0 ha1
  have hK0 : 0 ≤ C * max (Cs a) 1 * 2 * Kg := by
    have : 0 ≤ C := by linarith
    have : 0 ≤ Kg := by linarith
    positivity
  have hK0' : 0 ≤ Kg * ((r.CL^2)⁻¹)^(5/4*p - 2) * C₀^p := by
    have : 0 ≤ Kg := by linarith
    positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ,
      K = C * max (Cs a) 1 * 2 * Kg + Kg * ((r.CL^2)⁻¹)^(5/4*p - 2) * C₀^p + 1 := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  have hKstep : C * max (Cs a) 1 * 2 * Kg ≤ K := by rw [hK]; linarith
  have hKpre : Kg * ((r.CL^2)⁻¹)^(5/4*p - 2) * C₀^p ≤ K := by rw [hK]; linarith
  refine ⟨K, c*e, 2*P, hK1, mul_pos hc he0, fun j i hij N₀ m δ hδ => ?_⟩
  -- the size of the errors
  obtain ⟨U, hUdef⟩ : ∃ U : ℝ,
      U = 1 + C₀^p + Kg^(1+(i-j)) * (max 1 (r.CL^2 * (H+i)))^2 := ⟨_, rfl⟩
  obtain ⟨U₁, hU₁def⟩ : ∃ U₁ : ℝ,
      U₁ = (max 1 (K * (max 1 (r.CL * (H+i)))^(2*P)))^(m*(i-j)) := ⟨_, rfl⟩
  have hC₀p : 0 ≤ C₀^p := Real.rpow_nonneg hC₀.le _
  have hKgx : 0 ≤ Kg^(1+(i-j)) * (max 1 (r.CL^2 * (H+i)))^2 := by
    have : 0 ≤ Kg := by linarith
    positivity
  have hU1 : 1 ≤ U := by rw [hUdef]; linarith
  have hUX : C₀^p ≤ U := by rw [hUdef]; linarith
  have hUY : Kg^(1+(i-j)) * (max 1 (r.CL^2 * (H+i)))^2 ≤ U := by rw [hUdef]; linarith
  have hU₁0 : 0 < U₁ := by
    rw [hU₁def]; exact pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
  have hM : 0 < U₁ * (7 * U^2) := by
    have : 0 < U := by linarith
    positivity
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = min 1 (δ / (U₁ * (7 * U^2))) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [htdef]; exact lt_min one_pos (div_pos hδ hM)
  have ht1 : t ≤ 1 := by rw [htdef]; exact min_le_left _ _
  have htδ : U₁ * (7 * U^2 * t) ≤ δ := by
    have h : t ≤ δ / (U₁ * (7 * U^2)) := by rw [htdef]; exact min_le_right _ _
    calc U₁ * (7 * U^2 * t) = t * (U₁ * (7 * U^2)) := by ring
      _ ≤ δ := (le_div_iff₀ hM).mp h
  obtain ⟨εf, hεfdef⟩ : ∃ εf : ℝ,
      εf = (t^(1/e) / 2^(m*(i-j)))^2 / (1+(i-j : ℕ)*m^2) := ⟨_, rfl⟩
  have hη : 0 < t^(1/e) := Real.rpow_pos_of_pos ht0 _
  have hεf : 0 < εf := by rw [hεfdef]; positivity
  refine ⟨t^(1/p), Real.rpow_pos_of_pos ht0 _, fun k hk => ?_⟩
  obtain ⟨h₀, β₀, ε, hh₀, hβ₀, hε, hU⟩ := hgain j i hij N₀ (t^(1/e)) hη k hk
  refine ⟨h₀, β₀, min ε εf, hh₀, hβ₀, lt_min hε hεf, ?_⟩
  intro s hs D hsH hβ hj E hE hsupp o h hh h2h T _ hkl
  have hklg : klDiv T E.P ≤ ENNReal.ofReal (ε*(h:ℝ)^2) := hkl.trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))
  have hgain' := hU s hs D hsH hβ hj E hE hsupp o h hh h2h T hklg
  intro hks hi ik ii ij G κ hκ π hπ Q hQ γ N q b hpath hcard hq hb hinter hend
  have hklne : klDiv T E.P ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
  -- the anchors
  have hside : h ≤ s.sideAt true (Fin.last s.J : Fin (s.J+1)) := by
    rw [Fin.val_last]; omega
  have hGcard : G.card = h^2 :=
    ScreenPairScore.square_card (Or.inr hside) (Or.inr hside) o
  have hh0 : 0 < h := by omega
  have hGpos : 0 < G.card := by rw [hGcard]; exact pow_pos hh0 2
  have hKL : (klDiv T E.P).toReal / G.card ≤
      (t^(1/e) / 2^(m*(i-j)))^2 / (1+(i-j : ℕ)*m^2) := by
    have h2 : (0:ℝ) < (h:ℝ)^2 := by
      have : (0:ℝ) < h := by exact_mod_cast hh0
      positivity
    have h1 : (klDiv T E.P).toReal ≤ εf * (h:ℝ)^2 :=
      ENNReal.toReal_le_of_le_ofReal (mul_nonneg hεf.le h2.le) (hkl.trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _) h2.le)))
    have h3 : (G.card : ℝ) = (h:ℝ)^2 := by rw [hGcard]; push_cast; rfl
    rw [h3, ← hεfdef, div_le_iff₀ h2]
    exact h1
  have hik : ik ≤ ii := by
    change s.J - k ≤ s.J - i
    omega
  exact family_bound hMargin hRec hRuns hv C P Cs hC H C₀ c₀ p a e c Kg K hp0 hp1.le ha0 ha1
    hpa he0 he1 hsum hCs0 hKg hc.le hC₀.le hc₀.le hK1 hKstep hKpre i j m hij δ t U U₁ ht0.le
    ht1 hU1 hUX hUY hU₁def.symm.le htδ hsH E hE T hklne hi hj ik ii ij rfl rfl hik G hGpos hKL
    (fun P' hP' A _ _ hA prescr N' d h1 h2 π' hπ' =>
      hfail s hs D (by rw [hsH]; exact (le_max_right _ _).trans hH) E hE P' hP' ik T hklne A hA
        prescr N' d h1 h2 π' hπ')
    N₀ (hgain' hks hi) κ hκ π hπ Q hQ γ N q b hpath hcard hq hb hinter hend

end SigmaModel
