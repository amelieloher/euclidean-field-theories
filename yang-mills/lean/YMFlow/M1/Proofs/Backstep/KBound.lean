module

public import YMFlow.M1.Proofs.Backstep.Decay
public import YMFlow.M1.Statements.Gauss
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Misc.Misc01

/-!
# Backstep, helper: the torus kernels `Γ^Λ`, `J^Λ` of `K̃` against `Γ`, `J` of `K`

By 4.9(vi) the torus kernels are the period sums of those of `ℤ⁴`; the terms `v ≠ 0` are
exponentially small in the side; by 4.9(v) the kernels of `K̃` and `K` differ by `C‖K̃ - K‖_ν`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Backstep

open YMFlow

theorem C_nonneg_of_bound {c C : ℝ} {p : BlockParams} {K : Kern}
    (h : ∀ e e', |K.gamma p e e'| ≤ C * Real.exp (-(c * ldist e e'))) : 0 ≤ C := by
  have h0 := h ((0 : Pt ℤ), 0) ((0 : Pt ℤ), 0)
  by_contra hneg
  have : C * Real.exp (-(c * ldist ((0 : Pt ℤ), (0 : Dir)) ((0 : Pt ℤ), (0 : Dir)))) < 0 :=
    mul_neg_of_neg_of_pos (not_le.1 hneg) (Real.exp_pos _)
  linarith [abs_nonneg (K.gamma p ((0 : Pt ℤ), 0) ((0 : Pt ℤ), 0))]

theorem coarseZ_add_smul (b : ℕ) (x v : Pt ℤ) (L : ℕ) :
    coarseZ b (x + (L : ℤ) • v) = coarseZ b x + ((b * L : ℕ) : ℤ) • v := by
  funext α
  simp only [coarseZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem pdist_coarseZ_le (b : ℕ) (x : Pt ℤ) : (pdist (coarseZ b x) 0 : ℝ) ≤ b * pdist x 0 := by
  obtain ⟨k, hk⟩ := exists_coord_pdist (coarseZ b x) 0
  rw [hk]
  have h1 := Lib.LatticeSym.natAbs_le_pdist x 0 k
  simp only [coarseZ, Pi.zero_apply, sub_zero, Int.natAbs_mul, Int.natAbs_natCast] at h1 ⊢
  have : (((b * (x k).natAbs : ℕ)) : ℝ) ≤ ((b * pdist x 0 : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left b h1
  push_cast at this ⊢
  exact this

/-- The difference of a torus kernel entry and the `ℤ⁴` kernel entry, through 4.9(v). -/
theorem abs_diff_of_partV {C w : ℝ} {a b : ℝ} (hC : 0 ≤ C) (hw : 0 ≤ w) {W : ENNReal}
    (hW : W ≤ ENNReal.ofReal w) {x : ℝ} (hx : x ≤ 0)
    (h : ENNReal.ofReal |a - b| ≤ ENNReal.ofReal (C * Real.exp x) * W) : |a - b| ≤ C * w := by
  have hle : ENNReal.ofReal (C * Real.exp x) * W ≤ ENNReal.ofReal (C * w) := by
    calc ENNReal.ofReal (C * Real.exp x) * W ≤ ENNReal.ofReal C * ENNReal.ofReal w := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hW
          have : Real.exp x ≤ 1 := Real.exp_le_one_iff.2 hx
          nlinarith
      _ = ENNReal.ofReal (C * w) := (ENNReal.ofReal_mul hC).symm
  have h1 := h.trans hle
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1

variable {p : BlockParams} {c C η ν' w : ℝ} {Kt Km : Kern}

/-- `|J^Λ(e mod L_f, g mod L_c) - J_K(e, g)| ≤ C S(c) e^{-c(L_c - 1 - |e| - b|g|)} + C w`. -/
theorem jmapT_sub_le (hc : 0 < c) (hb : 1 ≤ p.b) {Lc Lf : ℕ+} (hLf : (Lf : ℕ) = p.b * Lc)
    (hIt : Fluctuation.PartI p c C Kt) (hVI : Fluctuation.PartVI p c C Kt)
    (hV : Fluctuation.PartV p η ν' c C Kt) (hKm : InClass η ν' Km) (hw : 0 ≤ w)
    (hW : (Kt - Km).wnorm ν' ≤ ENNReal.ofReal w) (e g : Link ℤ) :
    |jmapT p Lc Lf Kt (projLink Lf e) (projLink Lc g) - Km.jmap p e g| ≤
      C * Lib.Misc.Sp c * Real.exp (-(c * ((Lc : ℕ) - 1 - (pdist e.1 0 + p.b * pdist g.1 0)))) + C * w := by
  have hC := C_nonneg_of_bound hIt.2.2.2.1
  have hper := (hVI Lc Lf hLf).2.2.2.2.2.1 e g
  set D : ℝ := pdist e.1 0 + p.b * pdist g.1 0 with hD
  have htail := tail_le hc (fun v => Kt.jmap p e (g.1 + (Lc : ℤ) • v, g.2))
    (M := p.b * Lc) (D := D) (Nat.one_le_iff_ne_zero.2 (by positivity)) (fun v => by
      refine (hIt.2.2.2.2.1 e _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
      have h1 := smul_pdist_le e.1 (coarseZ p.b g.1) v (p.b * Lc)
      have h2 := pdist_triangle0 e.1 (coarseZ p.b g.1)
      have h3 := pdist_coarseZ_le p.b g.1
      show -(c * (pdist e.1 (coarseZ p.b (g.1 + (Lc : ℤ) • v)) : ℝ)) ≤ _
      rw [coarseZ_add_smul]
      have h4 : ((p.b * Lc : ℕ) : ℝ) * pdist v 0 - D ≤
          (pdist e.1 (coarseZ p.b g.1 + ((p.b * Lc : ℕ) : ℤ) • v) : ℝ) := by linarith
      have := mul_le_mul_of_nonneg_left h4 hc.le
      linarith)
  have hdiff := abs_diff_of_partV hC hw hW (x := -(c * pdist e.1 (coarseZ p.b g.1)))
    (by have : (0 : ℝ) ≤ pdist e.1 (coarseZ p.b g.1) := by positivity
        nlinarith) ((hV Km hKm).2.1 e g)
  have hb' : (1 : ℝ) ≤ p.b := by exact_mod_cast hb
  have hmono : Real.exp (-(c * (((p.b * Lc : ℕ) : ℝ) - 1 - D))) ≤
      Real.exp (-(c * (((Lc : ℕ) : ℝ) - 1 - D))) := by
    refine Real.exp_le_exp.2 ?_
    have : ((Lc : ℕ) : ℝ) ≤ ((p.b * Lc : ℕ) : ℝ) := by
      push_cast
      have : (0 : ℝ) ≤ (Lc : ℕ) := by positivity
      nlinarith
    nlinarith
  rw [hper]
  have hsplit : ∑' v : Pt ℤ, Kt.jmap p e (g.1 + (Lc : ℤ) • v, g.2) - Km.jmap p e g =
      (∑' v : Pt ℤ, Kt.jmap p e (g.1 + (Lc : ℤ) • v, g.2) - Kt.jmap p e (g.1 + (Lc : ℤ) • 0, g.2)) +
        (Kt.jmap p e g - Km.jmap p e g) := by
    simp only [smul_zero, add_zero]
    ring
  rw [hsplit]
  have hSp := Lib.Misc.Sp_nonneg c
  calc _ ≤ |∑' v : Pt ℤ, Kt.jmap p e (g.1 + (Lc : ℤ) • v, g.2) -
        Kt.jmap p e (g.1 + (Lc : ℤ) • 0, g.2)| + |Kt.jmap p e g - Km.jmap p e g| := abs_add_le _ _
    _ ≤ _ := by
        refine add_le_add (htail.2.trans ?_) hdiff
        exact mul_le_mul_of_nonneg_left hmono (by positivity)

/-- `|Γ^Λ(e mod L_f, e' mod L_f) - Γ_K(e, e')| ≤ C S(c) e^{-c(L_f - 1 - |e| - |e'|)} + C w`. -/
theorem gammaT_sub_le (hc : 0 < c) {Lc Lf : ℕ+} (hLf : (Lf : ℕ) = p.b * Lc)
    (hIt : Fluctuation.PartI p c C Kt) (hVI : Fluctuation.PartVI p c C Kt)
    (hV : Fluctuation.PartV p η ν' c C Kt) (hKm : InClass η ν' Km) (hw : 0 ≤ w)
    (hW : (Kt - Km).wnorm ν' ≤ ENNReal.ofReal w) (e e' : Link ℤ) :
    |gammaT p Lc Lf Kt (projLink Lf e) (projLink Lf e') - Km.gamma p e e'| ≤
      C * Lib.Misc.Sp c * Real.exp (-(c * ((Lf : ℕ) - 1 - (pdist e.1 0 + pdist e'.1 0)))) + C * w := by
  have hC := C_nonneg_of_bound hIt.2.2.2.1
  have hper := (hVI Lc Lf hLf).2.2.2.2.1 e e'
  set D : ℝ := pdist e.1 0 + pdist e'.1 0 with hD
  have htail := tail_le hc (fun v => Kt.gamma p e (e'.1 + (Lf : ℤ) • v, e'.2))
    (M := Lf) (D := D) (Nat.one_le_iff_ne_zero.2 (by positivity)) (fun v => by
      refine (hIt.2.2.2.1 e _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
      have h1 := smul_pdist_le e.1 e'.1 v Lf
      have h2 := pdist_triangle0 e.1 e'.1
      show -(c * (pdist e.1 (e'.1 + (Lf : ℤ) • v) : ℝ)) ≤ _
      have h4 : ((Lf : ℕ) : ℝ) * pdist v 0 - D ≤ (pdist e.1 (e'.1 + ((Lf : ℕ) : ℤ) • v) : ℝ) := by
        linarith
      have := mul_le_mul_of_nonneg_left h4 hc.le
      linarith)
  have hdiff := abs_diff_of_partV hC hw hW (x := -(c * ldist e e'))
    (by have : (0 : ℝ) ≤ ldist e e' := by positivity
        nlinarith) ((hV Km hKm).1 e e')
  rw [hper]
  have hsplit : ∑' v : Pt ℤ, Kt.gamma p e (e'.1 + (Lf : ℤ) • v, e'.2) - Km.gamma p e e' =
      (∑' v : Pt ℤ, Kt.gamma p e (e'.1 + (Lf : ℤ) • v, e'.2) -
        Kt.gamma p e (e'.1 + (Lf : ℤ) • 0, e'.2)) + (Kt.gamma p e e' - Km.gamma p e e') := by
    simp only [smul_zero, add_zero]
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add htail.2 hdiff)

end YMFlow.M1.Backstep
