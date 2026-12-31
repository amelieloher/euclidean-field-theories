module

public import SigmaModel.Statements.JoinCont.LinearCut

/-!
`JoinContCutChart`, P2:L4129, L4137–4141 (C4): the reciprocal cut of the contracted
field is the rational profile of the reflected, translated and rescaled finite chart.
With `z = (joinStereo w - y) / η` the contraction is the inverse stereographic image of `z`,
and the second action multiplies its reciprocal coordinate by `l`.
-/

public section

namespace SigmaModel
namespace JoinContCutChart

/-- The contraction written in the rescaled finite coordinate `(a, b)`. The variable `s`
is `1 - w 2`, and `hrel` is the unit length of `w`. -/
private theorem contract_eq (w : Amb 3) (y : E2) (η s a b : ℝ) (hη : 0 < η) (hs : 0 < s)
    (h2 : w 2 = 1 - s) (h0 : w 0 = s * (y 0 + η * a)) (h1 : w 1 = s * (y 1 + η * b))
    (hrel : s * ((y 0 + η * a) ^ 2 + (y 1 + η * b) ^ 2) = 2 - s) :
    halfSpaceMobius y η w = WithLp.toLp 2
      ![2 * a / (a ^ 2 + b ^ 2 + 1), 2 * b / (a ^ 2 + b ^ 2 + 1),
        (a ^ 2 + b ^ 2 - 1) / (a ^ 2 + b ^ 2 + 1)] := by
  have hN : 0 < a ^ 2 + b ^ 2 + 1 := by positivity
  have hd : halfSpaceMobiusDenom y η w = s * η ^ 2 * (a ^ 2 + b ^ 2 + 1) := by
    have hi : inner ℝ (WithLp.toLp 2 ![w 0, w 1] : E2) y = w 0 * y 0 + w 1 * y 1 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    have hy : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [halfSpaceMobiusDenom]
    rw [hi, hy, h0, h1, h2]
    linear_combination -hrel
  have e0 : 2 * η * (w 0 - y 0 * (1 - w 2)) / (s * η ^ 2 * (a ^ 2 + b ^ 2 + 1)) =
      2 * a / (a ^ 2 + b ^ 2 + 1) := by
    rw [h0, h2]
    field_simp
    ring
  have e1 : 2 * η * (w 1 - y 1 * (1 - w 2)) / (s * η ^ 2 * (a ^ 2 + b ^ 2 + 1)) =
      2 * b / (a ^ 2 + b ^ 2 + 1) := by
    rw [h1, h2]
    field_simp
    ring
  have e2 : (s * η ^ 2 * (a ^ 2 + b ^ 2 + 1) - 2 * η ^ 2 * (1 - w 2)) /
      (s * η ^ 2 * (a ^ 2 + b ^ 2 + 1)) = (a ^ 2 + b ^ 2 - 1) / (a ^ 2 + b ^ 2 + 1) := by
    rw [h2]
    field_simp
    ring
  simp only [halfSpaceMobius, hd, e0, e1, e2]

/-- The reciprocal multiplier acting on the inverse stereographic image of `(a, b)`. -/
private theorem cut_eq (a b l : ℝ) (h : a ^ 2 + b ^ 2 + l ^ 2 ≠ 0) :
    halfSpaceMobius 0 l (WithLp.toLp 2
      ![2 * a / (a ^ 2 + b ^ 2 + 1), 2 * b / (a ^ 2 + b ^ 2 + 1),
        (a ^ 2 + b ^ 2 - 1) / (a ^ 2 + b ^ 2 + 1)]) =
      joinChartProfile l (joinConj (WithLp.toLp 2 ![a, b])) := by
  have hN : a ^ 2 + b ^ 2 + 1 ≠ 0 := by positivity
  have hu : ‖joinConj (WithLp.toLp 2 ![a, b])‖ ^ 2 = a ^ 2 + b ^ 2 := by
    simp [joinConj, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hd : halfSpaceMobiusDenom 0 l (WithLp.toLp 2
      ![2 * a / (a ^ 2 + b ^ 2 + 1), 2 * b / (a ^ 2 + b ^ 2 + 1),
        (a ^ 2 + b ^ 2 - 1) / (a ^ 2 + b ^ 2 + 1)]) =
      2 * (a ^ 2 + b ^ 2 + l ^ 2) / (a ^ 2 + b ^ 2 + 1) := by
    simp only [halfSpaceMobiusDenom, inner_zero_right, norm_zero, Matrix.cons_val]
    field_simp
    ring
  have c0 : joinConj (WithLp.toLp 2 ![a, b]) 0 = a := by simp [joinConj]
  have c1 : joinConj (WithLp.toLp 2 ![a, b]) 1 = -b := by simp [joinConj]
  ext i
  fin_cases i <;>
    simp only [halfSpaceMobius, joinChartProfile, hd, hu, c0, c1, PiLp.toLp_apply,
      PiLp.zero_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;>
    field_simp <;> ring

end JoinContCutChart

open JoinContCutChart in
theorem JoinContCutChart.proof : JoinContCutChart.Stmt := by
  intro w y η l hη hw h
  have hunit : (w : Amb 3) 0 ^ 2 + (w : Amb 3) 1 ^ 2 + (w : Amb 3) 2 ^ 2 = 1 := by
    have hn : ‖(w : Amb 3)‖ ^ 2 = 1 := by simp
    rw [EuclideanSpace.norm_sq_eq] at hn
    simpa [Fin.sum_univ_three] using hn
  have hs : 0 < 1 - (w : Amb 3) 2 := by
    have hle : (w : Amb 3) 2 ≤ 1 := by
      nlinarith [sq_nonneg ((w : Amb 3) 0), sq_nonneg ((w : Amb 3) 1)]
    exact sub_pos.2 (lt_of_le_of_ne hle hw)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = η⁻¹ * (joinStereo (w : Amb 3) 0 - y 0) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = η⁻¹ * (joinStereo (w : Amb 3) 1 - y 1) := ⟨_, rfl⟩
  have hz : η⁻¹ • (joinStereo (w : Amb 3) - y) = WithLp.toLp 2 ![a, b] := by
    ext i
    fin_cases i <;> simp [ha, hb]
  have h0 : (w : Amb 3) 0 = (1 - (w : Amb 3) 2) * (y 0 + η * a) := by
    have : joinStereo (w : Amb 3) 0 = (1 - (w : Amb 3) 2)⁻¹ * (w : Amb 3) 0 := by
      simp [joinStereo]
    rw [ha, this]
    field_simp
    ring
  have h1 : (w : Amb 3) 1 = (1 - (w : Amb 3) 2) * (y 1 + η * b) := by
    have : joinStereo (w : Amb 3) 1 = (1 - (w : Amb 3) 2)⁻¹ * (w : Amb 3) 1 := by
      simp [joinStereo]
    rw [hb, this]
    field_simp
    ring
  have hrel : (1 - (w : Amb 3) 2) * ((y 0 + η * a) ^ 2 + (y 1 + η * b) ^ 2) =
      2 - (1 - (w : Amb 3) 2) := by
    apply mul_left_cancel₀ hs.ne'
    calc _ = ((1 - (w : Amb 3) 2) * (y 0 + η * a)) ^ 2 +
          ((1 - (w : Amb 3) 2) * (y 1 + η * b)) ^ 2 := by ring
      _ = (w : Amb 3) 0 ^ 2 + (w : Amb 3) 1 ^ 2 := by rw [← h0, ← h1]
      _ = _ := by linear_combination hunit
  have hne : a ^ 2 + b ^ 2 + l ^ 2 ≠ 0 := by
    intro h'
    have hl : l = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg l]
    have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg l]
    have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg l]
    refine h.elim (fun h => h hl) (fun h => h ?_)
    have : η⁻¹ • (joinStereo (w : Amb 3) - y) = 0 := by
      rw [hz, ha0, hb0]
      ext i
      fin_cases i <;> simp
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left (inv_ne_zero hη.ne'))
  rw [contract_eq (w : Amb 3) y η (1 - (w : Amb 3) 2) a b hη hs (by ring) h0 h1 hrel,
    cut_eq a b l hne, hz]

end SigmaModel
