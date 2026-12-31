module

public import YMFlow.M3.Proofs.TwoVertices.Finish
public import YMFlow.M3.Proofs.TwoVertices.Conj23
public import YMFlow.Lib.Misc.Misc06
import YMFlow.Lib.Taylor.Taylor06
import YMFlow.Lib.Taylor.Taylor17

/-!
# l.twovertices, helper: part (ii), the quadruples

The comparison summand `S₀` of (ii): the first vertex at `t = 0` alone, the lines replaced by the leads with the
first label at the cell point `0` (`gII`, `S0II`). At a small pair in the shell every line gives the quadruple
`(L, L, |s| f(-m'), |s| f(-m'))` (`lineQII`), so `|T - S₀| ≤ CΨS₁S₂S₃R⁴R⁻¹(...)` (`five_QB`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.TwoVertices

open YMFlow YMFlow.M3

variable {N : ℕ} {b : ℕ}

/-- The slot `a` of a configuration. -/
def sl {k : ℕ} (a : Fin 3) : Fin (k + 3) := Fin.castLE (by omega) a

theorem sl0 {k : ℕ} : (sl 0 : Fin (k + 3)) = 0 := castLE0 _
theorem sl1 {k : ℕ} : (sl 1 : Fin (k + 3)) = 1 := castLE1 _
theorem sl2 {k : ℕ} : (sl 2 : Fin (k + 3)) = 2 := castLE2 _

/-- **Bounds from five quadruples.** -/
theorem five_QB {W B R : ℝ} {f₁₁ f₁₀ f₀₁ f₀₀ : Fin 5 → Fin 3 → ℝ} {A : Fin 5 → ℝ} (hR : 1 ≤ R)
    (h : ∀ (k : Fin 5) (j : Fin 3), QB (A k * (R ^ 2) ^ (j : ℕ)) R⁻¹ (f₁₁ k j) (f₁₀ k j) (f₀₁ k j) (f₀₀ k j))
    (hB : |W| * (3 ^ 5 * (9 ^ 5 * (A 0 * A 1 * A 2 * A 3 * A 4))) ≤ B) :
    |W * (coefProd f₁₀ 2 - coefProd f₀₀ 2)| ≤ B * R ^ 4 * R⁻¹ ∧
      |W * (coefProd f₀₁ 2 - coefProd f₀₀ 2)| ≤ B * R ^ 4 * R⁻¹ ∧
      |W * (coefProd f₁₁ 2 - coefProd f₁₀ 2 - coefProd f₀₁ 2 + coefProd f₀₀ 2)| ≤ B * R ^ 4 * R⁻¹ ^ 2 := by
  have hR0 : 0 < R := by linarith
  have hQ := QB.coefProd (inv_nonneg.mpr hR0.le) (inv_le_one_of_one_le₀ hR) (by positivity) h 2
  rw [prod_five] at hQ
  obtain ⟨-, h2, h3, h4⟩ := hQ
  set Q := 3 ^ 5 * (9 ^ 5 * (A 0 * A 1 * A 2 * A 3 * A 4))
  have e : (R ^ 2) ^ 2 = R ^ 4 := by ring
  rw [e] at h2 h3 h4
  have hW := abs_nonneg W
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_mul]
  · calc |W| * |coefProd f₁₀ 2 - coefProd f₀₀ 2| ≤ |W| * (Q * R ^ 4 * R⁻¹) := mul_le_mul_of_nonneg_left h2 hW
      _ = |W| * Q * R ^ 4 * R⁻¹ := by ring
      _ ≤ B * R ^ 4 * R⁻¹ := by gcongr
  · calc |W| * |coefProd f₀₁ 2 - coefProd f₀₀ 2| ≤ |W| * (Q * R ^ 4 * R⁻¹) := mul_le_mul_of_nonneg_left h3 hW
      _ = |W| * Q * R ^ 4 * R⁻¹ := by ring
      _ ≤ B * R ^ 4 * R⁻¹ := by gcongr
  · calc |W| * |coefProd f₁₁ 2 - coefProd f₁₀ 2 - coefProd f₀₁ 2 + coefProd f₀₀ 2|
        ≤ |W| * (Q * R ^ 4 * R⁻¹ ^ 2) := mul_le_mul_of_nonneg_left h4 hW
      _ = |W| * Q * R ^ 4 * R⁻¹ ^ 2 := by ring
      _ ≤ B * R ^ 4 * R⁻¹ ^ 2 := by gcongr

theorem sq_six_le {Z : ℝ} (hZ : 1 ≤ Z) : (1 + 36 * Z ^ 2) ^ 2 * (1 + 6 * Z ^ 2) ≤ 37 ^ 2 * 7 * Z ^ 6 := by
  have h1 : 1 + 36 * Z ^ 2 ≤ 37 * Z ^ 2 := by nlinarith
  have h2 : 1 + 6 * Z ^ 2 ≤ 7 * Z ^ 2 := by nlinarith
  calc (1 + 36 * Z ^ 2) ^ 2 * (1 + 6 * Z ^ 2) ≤ (37 * Z ^ 2) ^ 2 * (7 * Z ^ 2) := by gcongr
    _ = _ := by ring

/-! ## The line of (ii) -/

/-- **The quadruple of a line in (ii).** -/
theorem lineQII (hb : 1 ≤ b) (X : Lie N) {L : ℝ → TKer N JSite JSite}
    {f : Option Dir → ℝ → Fin 3 → TwoVertices.STyp → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ}
    {Fn : TwoVertices.STyp → TwoVertices.STyp → LieIdx N → LieIdx N → ℝ → Fin 3 → (Dir → ℝ) → ℝ}
    {R Mu D : ℝ} (hR : 2 ≤ R) (hMu : 0 ≤ Mu) (hD : 0 ≤ D) (h16 : 16 * D ≤ R)
    (hrep : ∀ (j : Fin 3) s s' α β,
      R / 4 ≤ enorm4 ((jointSiteSites b).pos s - (jointSiteSites b).pos s') →
      enorm4 ((jointSiteSites b).pos s - (jointSiteSites b).pos s') ≤ 4 * R →
      taylorCoeff j (fun t => (L R - TwoVertices.lineLead b X f R).frame X (jointSiteSites b) (jointSiteSites b)
        t s s' α β) = Fn (sType b s) (sType b s') α β R j ((jointSiteSites b).pos s - (jointSiteSites b).pos s'))
    (hG : ∀ (s s' : JSite) (α β : LieIdx N) (j : ℕ), j ≤ 2 →
      AnnB (Fn (sType b s) (sType b s') α β R (f3 j)) R (Mu * R⁻¹ * (R ^ 2) ^ j))
    (hf : ∀ (o : Option Dir) (s' : JSite) (γ β : LieIdx N) (j : ℕ), j ≤ 2 →
      AnnB (f o R (f3 j) (sType b s') γ β) R (Mu * (R ^ 2) ^ j))
    (sl₁ sl₂ : JSlot N) {Y : Dir → ℝ} (hY1 : R / 2 ≤ enorm4 Y) (hY2 : enorm4 Y ≤ 3 * R)
    (hm : enorm4 ((jointSiteSites b).pos sl₁.1) ≤ D) (hm' : enorm4 ((jointSiteSites b).pos sl₂.1 - Y) ≤ D)
    (j : Fin 3) :
    QB (KLm X * (1 + 36 * (1 + D) ^ 2) ^ 2 * (Mu + 6 * Mu * (1 + D) ^ 2) * (R ^ 2) ^ (j : ℕ)) R⁻¹
      ((L R).lab j sl₁ sl₂) ((L R).lab j sl₁ sl₂)
      (sLen b sl₁.1 * lineModel X (Lib.Misc.kU 0 ((jointSiteSites b).pos sl₂.1))
        (fun i γ => f (sDir sl₁.1) R (f3 i) (sType b sl₂.1) γ sl₂.2 (-(jointSiteSites b).pos sl₂.1)) j sl₁.2)
      (sLen b sl₁.1 * lineModel X (Lib.Misc.kU 0 ((jointSiteSites b).pos sl₂.1))
        (fun i γ => f (sDir sl₁.1) R (f3 i) (sType b sl₂.1) γ sl₂.2 (-(jointSiteSites b).pos sl₂.1)) j sl₁.2) := by
  set m := (jointSiteSites b).pos sl₁.1
  set m' := (jointSiteSites b).pos sl₂.1
  have hR0 : 0 < R := by linarith
  have hε : 0 ≤ R⁻¹ := inv_nonneg.mpr hR0.le
  -- the annuli
  have e1 : m - m' + Y = m - (m' - Y) := by abel
  have ha1 := ann_of hY1 hY2 (P := m) (Q := m') (by rw [e1]; exact (enorm4_sub_le _ _).trans (by linarith))
  have e2 : 0 - m' + Y = -(m' - Y) := by abel
  have ha2 := ann_of hY1 hY2 (P := 0) (Q := m') (by rw [e2, Lib.Taylor.enorm4_neg]; linarith)
  have hm'R : enorm4 m' ≤ D + 3 * R := by
    have e3 : m' = (m' - Y) + Y := by abel
    rw [e3]; exact (Lib.Taylor.enorm4_add_le _ _).trans (by linarith)
  have hS : ∀ i : ℕ, i ≤ 2 → ∀ γ : LieIdx N, QB (Mu * (R ^ 2) ^ i) R⁻¹
      (Fn (sType b sl₁.1) (sType b sl₂.1) γ sl₂.2 R (f3 i) (m - m'))
      (Fn (sType b sl₁.1) (sType b sl₂.1) γ sl₂.2 R (f3 i) (m - m')) 0 0 := by
    intro i hi γ
    refine QB.small1 (by positivity) hε ?_
    refine ((hG sl₁.1 sl₂.1 γ sl₂.2 i hi).abs_le (by linarith [ha1.1]) (by linarith [ha1.2])).trans
      (le_of_eq (by ring))
  have hq := slot_quad X (p := 0) (u := m) (p' := m') (u' := 0) (c := sLen b sl₁.1) hR hD h16
    (by simpa using ha2.1) (by simpa using ha2.2) (by rw [Lib.Misc.enorm4_zero, zero_add]; nlinarith) hm
    (by rw [Lib.Misc.enorm4_zero]; exact hD) (by rw [abs_of_nonneg (sLen_nonneg _)]; exact sLen_le_one hb _) hS
    (f := fun i γ z => f (sDir sl₁.1) R (f3 i) (sType b sl₂.1) γ sl₂.2 z)
    (fun i hi γ => hf (sDir sl₁.1) sl₂.1 γ sl₂.2 i hi) j (by omega) sl₁.2
  simp only [zero_add, add_zero, zero_sub] at hq
  have hL : (L R).lab j sl₁ sl₂ = lineModel X (Lib.Misc.kU m m') (fun i γ => Fn (sType b sl₁.1) (sType b sl₂.1) γ sl₂.2 R
      (f3 i) (m - m') + sLen b sl₁.1 * f (sDir sl₁.1) R (f3 i) (sType b sl₂.1) γ sl₂.2 (m - m')) j sl₁.2 := by
    rw [show (L R).lab j sl₁ sl₂ = L R j sl₁.1 sl₂.1 sl₁.2 sl₂.2 from rfl, raw_line X _ _ (L R) j]
    refine lineModel_congr X _ _ _ fun i hi γ => ?_
    have hi2 : i ≤ 2 := le_trans hi (by omega)
    have h1 := tc_frame_split X (jointSiteSites b) (jointSiteSites b) (L R) (TwoVertices.lineLead b X f R)
      sl₁.1 sl₂.1 (f3 i) γ sl₂.2
    have h2 := tc_frame_lineLead (b := b) X f R sl₁.1 sl₂.1 (f3 i) γ sl₂.2
    have h3 := hrep (f3 i) sl₁.1 sl₂.1 γ sl₂.2 (by linarith [ha1.1]) (by linarith [ha1.2])
    rw [fin3_cast hi2] at h1 h2 h3
    rw [h1, h2, h3]
  rw [hL, ← lineModel_const_mul]
  exact hq

end YMFlow.M3.Proofs.TwoVertices
