module

public import YMFlow.M2.Proofs.TorusMoment.TorusBound
import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.Resolvent.Resolvent04
import YMFlow.Lib.Taylor.Taylor26

/-!
# (e.pererror): `|ā_m - β_m| ≤ C β_m exp(-c P/(1 + log² β_m))` with `c = K.c/40`
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TorusMoment

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem exp_cP8_le {c P l : ℝ} (hc : 0 < c) (hP : 0 ≤ P) (hl : 0 ≤ l) :
    Real.exp (-(c * P / 8)) ≤ Real.exp (-(c / 40 * P / (1 + l))) := by
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  have h1 : c / 40 * P / (1 + l) ≤ c / 40 * P := div_le_self (by positivity) (by linarith)
  linarith [mul_nonneg hc.le hP]

/-- The constant of (e.pererror). -/
def cPer (K : Construction N ε) (Cp : ℝ) : ℝ :=
  16 / K.c ^ 2 * (Lib.Resolvent.const K.c 2 * K.Cj 2) + Cp * (1600 / K.c ^ 2) * 14 ^ 14 + 1

theorem cPer_pos (K : Construction N ε) {Cp : ℝ} (hCp : 0 ≤ Cp) : 0 < cPer K Cp := by
  have := K.c_pos
  have := K.Cj_pos 2
  have := Lib.Resolvent.const_pos K.c_pos 2
  unfold cPer
  positivity

theorem pererror (hComp : _root_.YMFlow.M2.Composed.Stmt N ε K) {Cp : ℝ} (hCp : 0 ≤ Cp)
    (hOrd : ∀ (F : Flow K) (m : ℕ) (hm : F.Def m) (e : Link (Torus (F.side m))),
      ∑ X ∈ Finset.univ.filter (fun X : Finset (Link (Torus (F.side m))) =>
          e ∈ X ∧ (((F.side m : ℕ+) : ℕ) : ℝ) / 10 ≤ (sdiam X : ℝ)),
        ∑' es : Fin 1 → Link (Torus (F.side m)),
          ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e es : Fin (1 + 1) → Link (Torus (F.side m))) : ℝ)) ^ (1 : ℝ)) *
            M2.grpCoef ((F.adm m hm).E X) X 1 (Fin.cons e es : Fin (1 + 1) → Link (Torus (F.side m))) ≤
        ENNReal.ofReal (bigB Cp (F.βs m) K.c (((F.side m : ℕ+) : ℕ) : ℝ)))
    (F : Flow K) (m : ℕ) (hm : F.Def m) :
    |F.abar m hm - F.βs m| ≤ cPer K Cp * F.βs m *
      Real.exp (-(K.c / 40 * ((F.side m : ℕ) : ℝ) / (1 + Real.log (F.βs m) ^ 2))) := by
  rw [abar_split hComp F m hm (F.adm m hm).W (fun U => rfl)]
  set P : ℝ := (((F.side m : ℕ+) : ℕ) : ℝ)
  set X := Real.exp (-(K.c / 40 * P / (1 + Real.log (F.βs m) ^ 2)))
  have hβ : 3 ≤ (F.βs m) := (F.adm m hm).three_le
  have hc := K.c_pos
  have hP0 : 0 ≤ P := by positivity
  set Es := ∑ x : Pt (Torus (F.side m)), ((CoordAbs.cabs (x 0) : ℕ) : ℝ) ^ 2 *
    blockScalar (fun B => iteratedFDeriv ℝ 2 (Lib.Taylor.psiE (F.adm m hm)) 0 ![B, B]) ((0 : Pt (Torus (F.side m))), (1 : Dir)) (x, 1)
  have hW := torMom_W K.two_le_N (F.adm m hm).W (K.Cj_pos 2).le K.C (F.adm m hm).W_second.2 (F.side m)
  have hE := Emom_le (F.adm m hm) (Lib.Misc.side_ge_four F m) _ (by unfold bigB; have := Real.log_nonneg (show (1:ℝ) ≤ (F.βs m) by linarith); have := hCp; positivity) (hOrd F m hm)
  have hE2 := bigB_le hCp hβ hc hP0 (Cp := Cp)
  have hX := exp_cP8_le hc hP0 (sq_nonneg (Real.log (F.βs m)))
  have hA : 0 ≤ 16 / K.c ^ 2 * (Lib.Resolvent.const K.c 2 * K.Cj 2) := by
    have := K.Cj_pos 2; have := Lib.Resolvent.const_pos K.c_pos 2; positivity
  have h1 : |(F.βs m) * (torMom (F.adm m hm).W.kernel (F.side m) - 1)| ≤ 16 / K.c ^ 2 * (Lib.Resolvent.const K.c 2 * K.Cj 2) * (F.βs m) * X := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    calc (F.βs m) * |torMom (F.adm m hm).W.kernel (F.side m) - 1|
        ≤ (F.βs m) * (16 / K.c ^ 2 * Real.exp (-(K.c * P / 8)) * (Lib.Resolvent.const K.c 2 * K.Cj 2)) :=
          mul_le_mul_of_nonneg_left hW (by linarith)
      _ ≤ (F.βs m) * (16 / K.c ^ 2 * X * (Lib.Resolvent.const K.c 2 * K.Cj 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX (by positivity)) ?_
          have := K.Cj_pos 2; have := Lib.Resolvent.const_pos K.c_pos 2; positivity
      _ = _ := by ring
  have h2 : |-(1 / 2) * Es| ≤ Cp * (1600 / K.c ^ 2) * 14 ^ 14 * (F.βs m) * X := by
    rw [abs_mul]
    have : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [this]
    calc 1 / 2 * |Es| ≤ 1 / 2 * (P ^ 2 * bigB Cp (F.βs m) K.c P) := by
          exact mul_le_mul_of_nonneg_left hE (by norm_num)
      _ ≤ 1 / 2 * (Cp * (3200 / K.c ^ 2) * 14 ^ 14 * (F.βs m) * X) :=
          mul_le_mul_of_nonneg_left hE2 (by norm_num)
      _ = _ := by ring
  have hXp : 0 ≤ (F.βs m) * X := by positivity
  calc |(F.βs m) * torMom (F.adm m hm).W.kernel (F.side m) + -(1 / 2) * Es - (F.βs m)|
      = |(F.βs m) * (torMom (F.adm m hm).W.kernel (F.side m) - 1) + -(1 / 2) * Es| := by ring_nf
    _ ≤ |(F.βs m) * (torMom (F.adm m hm).W.kernel (F.side m) - 1)| + |-(1 / 2) * Es| := abs_add_le _ _
    _ ≤ 16 / K.c ^ 2 * (Lib.Resolvent.const K.c 2 * K.Cj 2) * (F.βs m) * X + Cp * (1600 / K.c ^ 2) * 14 ^ 14 * (F.βs m) * X :=
        add_le_add h1 h2
    _ ≤ cPer K Cp * (F.βs m) * X := by
        unfold cPer
        nlinarith

end YMFlow.M2.Proofs.TorusMoment
