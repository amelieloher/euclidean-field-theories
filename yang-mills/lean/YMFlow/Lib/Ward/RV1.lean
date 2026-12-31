module

public import YMFlow.Lib.Ward.PK3
public import YMFlow.Lib.SUChart.SUChart06

/-!
# YMFlow.Lib.Ward.RV1

Library subject `Ward`: the coupling lemmas of `YMFlow.Lib.Ward.PK2`/`PK3` (`contDiffAt_Q`, `cpT_sm`,
`cpT_inv`, `cpT_cv`) with the hypothesis `CpTau.fl` alone, at the one value of `t` used, in place of the whole `CpTau`
(whose field `im` is l.image): `absSU (expSU (t • fineX K.b X)) ≤ K.δ₀ / 2`. This holds for every small `t`
(`fl_of_small`, `exists_fl`). The recorded modules are unchanged.
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {ε : ℝ} (K : Construction N ε) (X : Lie N)

/-- `CpTau.fl` at `t` holds as soon as `|t| ‖X/b²‖ ≤ δ₀/2`. -/
theorem fl_of_small {t : ℝ} (ht : |t| * ‖fineX K.b X‖ ≤ K.δ₀ / 2) :
    absSU (expSU (t • fineX K.b X)) ≤ K.δ₀ / 2 := by
  refine (YMFlow.Lib.SUChart.absSU_expSU_le (YMFlow.Lib.Misc.K_N_pos K) _).trans ?_
  rwa [norm_smul, Real.norm_eq_abs]

/-- **The range of `t` of `CpTau.fl`**: it holds for all small `t`. -/
theorem exists_fl : ∃ τ : ℝ, 0 < τ ∧ ∀ t : ℝ, |t| < τ → absSU (expSU (t • fineX K.b X)) ≤ K.δ₀ / 2 := by
  have hd := K.δ₀_pos
  refine ⟨K.δ₀ / 2 / (‖fineX K.b X‖ + 1), by positivity, fun t ht => fl_of_small K X ?_⟩
  rw [lt_div_iff₀ (by positivity)] at ht
  nlinarith [abs_nonneg t, norm_nonneg (fineX K.b X)]

/-- `contDiffAt_Q` with `CpTau.fl` at `t` only. -/
theorem contDiffAt_Q_fl (f : Link ℤ) {t : ℝ} (hfl : absSU (expSU (t • fineX K.b X)) ≤ K.δ₀ / 2) (a b : Fin N) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : ℝ × (cpK K f → Lie N) =>
      (coarseQ K (transField (fineX K.b X) q.1 (jFine (YMFlow.Lib.Taylor.extK (cpK K f) q.2))) f).1 a b) (t, 0) := by
  have hd := K.δ₀_pos
  obtain ⟨δ₁, h1, hs⟩ := K.q_smooth
  have hc := hs f.2 (translate (coarseZ K.b f.1) (magField (fineX K.b X) t)) fun p _ => by
    rw [YMFlow.Lib.OneStep.hol_translate, YMFlow.Lib.Misc.magField_eq]
    have := YMFlow.Lib.Misc.hol_magA_le (YMFlow.Lib.Misc.K_N_pos K) (fineX K.b X) t 0 (K.δ₀ / 2) (by positivity) hfl
      (p.1 + coarseZ K.b f.1, p.2)
    linarith
  have hc' : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chartSU (K.q f.2) (ballLinks (K.R₀ * K.b))
      (translate (coarseZ K.b f.1) (magField (fineX K.b X) t))) (inQ K X f t (t, 0)) := by rw [inQ_zero]; exact hc
  have h2 := hc'.comp (t, 0) (contDiffAt_inQ K X f t)
  have h3 := contDiffAt_pi.1 (contDiffAt_pi.1 h2 a) b
  exact h3.congr_of_eventuallyEq ((coarseQ_eq_chart K X f t).mono fun q hq => hq a b)

/-- **`cpT_sm` with `CpTau.fl` at `t` only**: the coupling at `f` is smooth in `(t, A)` near `(t, 0)`. -/
theorem cpT_sm_fl (f : Link ℤ) {t : ℝ} (hfl : absSU (expSU (t • fineX K.b X)) ≤ K.δ₀ / 2) (n : ℕ) : ContDiffAt ℝ n
    (fun q : ℝ × (cpK K f → Lie N) => cpT K X f q.1 (YMFlow.Lib.Taylor.extK (cpK K f) q.2)) (t, 0) := by
  have h : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : ℝ × (cpK K f → Lie N) => 1 - (∑ a, ∑ b,
      Complex.reCLM ((transField X q.1 (jCoarse (YMFlow.Lib.Taylor.extK (cpK K f) q.2)) f).1 a b *
        Complex.conjCLE ((coarseQ K (transField (fineX K.b X) q.1
          (jFine (YMFlow.Lib.Taylor.extK (cpK K f) q.2))) f).1 a b))) / N) (t, 0) := by
    refine contDiffAt_const.sub (ContDiffAt.div_const ?_ _)
    refine ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ?_
    refine Complex.reCLM.contDiff.contDiffAt.comp (t, 0) ?_
    exact (contDiff_V K X f a b).contDiffAt.mul
      (Complex.conjCLE.contDiff.contDiffAt.comp (t, 0) (contDiffAt_Q_fl K X f hfl a b))
  refine (h.of_le (by exact_mod_cast le_top)).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  exact rho_mul_inv _ _

/-- **`cpT_cv` with `CpTau.fl` at `t` only**: the coupling is covariant under the coarse magnetic translations. -/
theorem cpT_cv_fl (u : Pt ℤ) (f : Link ℤ) {t : ℝ} (hfl : absSU (expSU (t • fineX K.b X)) ≤ K.δ₀ / 2) :
    ∃ S : Set (JLink → Lie N), YMFlow.Lib.Taylor.SliceNhd S 0 ∧ ∀ A ∈ S, cpT K X (YMFlow.Lib.Misc.tl u f) t A =
      cpT K X f t fun i => YMFlow.Lib.SUChart.matActLin (YMFlow.Lib.Taylor.phT X t u ((jointLinkSites K.b).pos i))
        (A ((jointLinkSites K.b).shift u i)) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  let L : (JLink → Lie N) → JLink → Lie N := fun A i =>
    YMFlow.Lib.SUChart.matActLin (YMFlow.Lib.Taylor.phT X t u ((jointLinkSites K.b).pos i))
      (A ((jointLinkSites K.b).shift u i))
  have hL : ∀ {m : ℕ} (F : Fin m → JLink → Lie N) (y : Fin m → ℝ),
      L (0 + ∑ i, y i • F i) = 0 + ∑ i, y i • L (F i) := by
    intro m F y
    funext i
    simp only [L, Pi.add_apply, Pi.zero_apply, zero_add, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul]
  refine ⟨{A | FlB K (fineX K.b X) t f (jFine (L A))}, fun m F => ?_, fun A hA => ?_⟩
  · have := sliceNhd_flB K X t f m fun i => L (F i)
    filter_upwards [this] with y hy
    show FlB K _ t f (jFine (L _))
    rw [hL]; exact hy
  · have e1 : jFine (L A) = YMFlow.Lib.Taylor.trP (fineX K.b X) t (coarseZ K.b u) (jFine A) := by
      funext e
      show YMFlow.Lib.SUChart.matActLin (YMFlow.Lib.Taylor.phT X t u ((K.b : ℝ)⁻¹ • midpt e)) _ = matAct _ _
      rw [phT_fine hb, YMFlow.Lib.SUChart.matActL_apply]; rfl
    have e2 : jCoarse (L A) = YMFlow.Lib.Taylor.trP X t u (jCoarse A) := by
      funext e
      show YMFlow.Lib.SUChart.matActLin (YMFlow.Lib.Taylor.phT X t u (midpt e)) _ = matAct _ _
      rw [YMFlow.Lib.SUChart.matActL_apply]; rfl
    have hg : (fun y => YMFlow.Lib.SUChart.gaugeG (fineX K.b X) (-(t * ((coarseZ K.b u : Pt ℤ) 0 : ℤ))) 0
        (coarseZ K.b y)) = YMFlow.Lib.SUChart.gaugeG X (-(t * (u 0 : ℝ))) 0 := by
      funext y
      unfold YMFlow.Lib.SUChart.gaugeG fineX
      rw [smul_smul]
      congr 2
      have : (K.b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
      simp only [coarseZ]; push_cast; field_simp; ring
    have h1 : transField X t (jCoarse A) (YMFlow.Lib.Misc.tl u f) =
        gaugeAct (YMFlow.Lib.SUChart.gaugeG X (-(t * (u 0 : ℝ))) 0) (transField X t (jCoarse (L A))) f := by
      rw [e2, ← YMFlow.Lib.Taylor.translate_transField]; rfl
    have h2 : coarseQ K (transField (fineX K.b X) t (jFine A)) (YMFlow.Lib.Misc.tl u f) =
        gaugeAct (YMFlow.Lib.SUChart.gaugeG X (-(t * (u 0 : ℝ))) 0)
          (coarseQ K (transField (fineX K.b X) t (jFine (L A)))) f := by
      rw [coarseQ_shift, YMFlow.Lib.Taylor.translate_transField, ← e1, coarseQ_gauge K hfl hA, hg]
    show cpT K X (YMFlow.Lib.Misc.tl u f) t A = cpT K X f t (L A)
    unfold cpT
    rw [h1, h2]
    exact rho_gauge _ _ _ _

end YMFlow.Lib.Ward
