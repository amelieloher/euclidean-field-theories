module

public import YMFlow.M3.Proofs.TwoVertices.PartIIR2
public import YMFlow.Lib.Misc.Misc06

/-!
# l.twovertices, helper: part (iii), the lines

The line `L_a` at a pair against its leads `c f(m - Y)`, `c f(0 - m')`, `c f(0 - Y)` (`c = |s||s'|`): the four
values form a quadruple with the mixed difference of order `R⁻²` (`lineQIII`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.TwoVertices

open YMFlow YMFlow.M3

variable {N : ℕ} {b : ℕ}

/-- The leads of (iii) with the second label at the cell point `Y` (as a function of the second slot). -/
def g10 (b : ℕ) (X : Lie N) {k₁ : ℕ}
    (f : Fin 3 → Option Dir → Option Dir → ℝ → Fin 3 → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ) (R : ℝ)
    (c₁ : Fin (k₁ + 3) → JSlot N) (Y : Dir → ℝ) : Fin 3 → Fin 3 → Option Dir → LieIdx N → ℝ := fun a j o' β =>
  sLen b (c₁ (sl a)).1 * lineModel X (Lib.Misc.kU ((jointSiteSites b).pos (c₁ (sl a)).1) Y)
    (fun i γ => f a (sDir (c₁ (sl a)).1) o' R (f3 i) γ β ((jointSiteSites b).pos (c₁ (sl a)).1 - Y)) j (c₁ (sl a)).2

/-- The leads of (iii) with the first label at `0` (as a function of the first slot). -/
def g01 (b : ℕ) (X : Lie N) {k₂ : ℕ}
    (f : Fin 3 → Option Dir → Option Dir → ℝ → Fin 3 → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ) (R : ℝ)
    (c₂ : Fin (k₂ + 3) → JSlot N) : Fin 3 → Fin 3 → Option Dir → LieIdx N → ℝ := fun a j o α =>
  sLen b (c₂ (sl a)).1 * lineModel X (Lib.Misc.kU 0 ((jointSiteSites b).pos (c₂ (sl a)).1))
    (fun i γ => f a o (sDir (c₂ (sl a)).1) R (f3 i) γ (c₂ (sl a)).2 (0 - (jointSiteSites b).pos (c₂ (sl a)).1)) j α

/-- The leads of (iii) with the labels at `0` and `Y` (as a function of the first slot). -/
def g00 (b : ℕ) (X : Lie N) {k₂ : ℕ}
    (f : Fin 3 → Option Dir → Option Dir → ℝ → Fin 3 → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ) (R : ℝ)
    (c₂ : Fin (k₂ + 3) → JSlot N) (Y : Dir → ℝ) : Fin 3 → Fin 3 → Option Dir → LieIdx N → ℝ := fun a j o α =>
  sLen b (c₂ (sl a)).1 * lineModel X (Lib.Misc.kU 0 Y)
    (fun i γ => f a o (sDir (c₂ (sl a)).1) R (f3 i) γ (c₂ (sl a)).2 (0 - Y)) j α

theorem lineFac_g10 {k₁ k₂ : ℕ} (X : Lie N)
    (f : Fin 3 → Option Dir → Option Dir → ℝ → Fin 3 → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ) (R : ℝ)
    (c₁ : Fin (k₁ + 3) → JSlot N) (Y : Dir → ℝ) (c₂ : Fin (k₂ + 3) → JSlot N) (a : Fin 3) (r₁ : Fin (k₁ + 3))
    (r₂ : Fin (k₂ + 3)) (h : sl a = r₁) (j : Fin 3) :
    lineFac b (g10 b X f R c₁ Y) c₂ a r₂ j = lineModel X (Lib.Misc.kU ((jointSiteSites b).pos (c₁ r₁).1) Y)
      (fun i γ => sLen b (c₁ r₁).1 * sLen b (c₂ r₂).1 * f a (sDir (c₁ r₁).1) (sDir (c₂ r₂).1) R (f3 i) γ (c₂ r₂).2
        ((jointSiteSites b).pos (c₁ r₁).1 - Y)) j (c₁ r₁).2 := by
  subst h
  rw [lineModel_const_mul]
  unfold lineFac g10
  ring

theorem lineFac_g01 {k₁ k₂ : ℕ} (X : Lie N)
    (f : Fin 3 → Option Dir → Option Dir → ℝ → Fin 3 → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ) (R : ℝ)
    (c₁ : Fin (k₁ + 3) → JSlot N) (c₂ : Fin (k₂ + 3) → JSlot N) (a : Fin 3) (r₁ : Fin (k₁ + 3))
    (r₂ : Fin (k₂ + 3)) (h : sl a = r₂) (j : Fin 3) :
    lineFac b (g01 b X f R c₂) c₁ a r₁ j = lineModel X (Lib.Misc.kU 0 ((jointSiteSites b).pos (c₂ r₂).1))
      (fun i γ => sLen b (c₁ r₁).1 * sLen b (c₂ r₂).1 * f a (sDir (c₁ r₁).1) (sDir (c₂ r₂).1) R (f3 i) γ (c₂ r₂).2
        (0 - (jointSiteSites b).pos (c₂ r₂).1)) j (c₁ r₁).2 := by
  subst h
  rw [lineModel_const_mul]
  unfold lineFac g01
  ring

theorem lineFac_g00 {k₁ k₂ : ℕ} (X : Lie N)
    (f : Fin 3 → Option Dir → Option Dir → ℝ → Fin 3 → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ) (R : ℝ)
    (c₁ : Fin (k₁ + 3) → JSlot N) (c₂ : Fin (k₂ + 3) → JSlot N) (Y : Dir → ℝ) (a : Fin 3) (r₁ : Fin (k₁ + 3))
    (r₂ : Fin (k₂ + 3)) (h : sl a = r₂) (j : Fin 3) :
    lineFac b (g00 b X f R c₂ Y) c₁ a r₁ j = lineModel X (Lib.Misc.kU 0 Y)
      (fun i γ => sLen b (c₁ r₁).1 * sLen b (c₂ r₂).1 * f a (sDir (c₁ r₁).1) (sDir (c₂ r₂).1) R (f3 i) γ (c₂ r₂).2
        (0 - Y)) j (c₁ r₁).2 := by
  subst h
  rw [lineModel_const_mul]
  unfold lineFac g00
  ring

theorem sLen2_le (hb : 1 ≤ b) (s s' : JSite) : |sLen b s * sLen b s'| ≤ 1 := by
  rw [abs_of_nonneg (mul_nonneg (sLen_nonneg _) (sLen_nonneg _))]
  exact mul_le_one₀ (sLen_le_one hb _) (sLen_nonneg _) (sLen_le_one hb _)

/-- **The quadruple of a line in (iii).** -/
theorem lineQIII (hb : 1 ≤ b) (X : Lie N) {L : ℝ → TKer N JSite JSite}
    {f : Option Dir → Option Dir → ℝ → Fin 3 → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ}
    {Fn : TwoVertices.STyp → TwoVertices.STyp → LieIdx N → LieIdx N → ℝ → Fin 3 → (Dir → ℝ) → ℝ}
    {R Mu D : ℝ} (hR : 2 ≤ R) (hMu : 0 ≤ Mu) (hD : 0 ≤ D) (h16 : 16 * D ≤ R)
    (hrep : ∀ (j : Fin 3) s s' α β,
      R / 4 ≤ enorm4 ((jointSiteSites b).pos s - (jointSiteSites b).pos s') →
      enorm4 ((jointSiteSites b).pos s - (jointSiteSites b).pos s') ≤ 4 * R →
      taylorCoeff j (fun t => (L R - TwoVertices.lineLead2 b X f R).frame X (jointSiteSites b) (jointSiteSites b)
        t s s' α β) = Fn (sType b s) (sType b s') α β R j ((jointSiteSites b).pos s - (jointSiteSites b).pos s'))
    (hG : ∀ (s s' : JSite) (α β : LieIdx N) (j : ℕ), j ≤ 2 →
      AnnB (Fn (sType b s) (sType b s') α β R (f3 j)) R (Mu * R⁻¹ ^ 2 * (R ^ 2) ^ j))
    (hf : ∀ (o o' : Option Dir) (γ β : LieIdx N) (j : ℕ), j ≤ 2 →
      AnnB (f o o' R (f3 j) γ β) R (Mu * (R ^ 2) ^ j))
    (sl₁ sl₂ : JSlot N) {Y : Dir → ℝ} (hY1 : R / 2 ≤ enorm4 Y) (hY2 : enorm4 Y ≤ 3 * R)
    (hm : enorm4 ((jointSiteSites b).pos sl₁.1) ≤ D) (hm' : enorm4 ((jointSiteSites b).pos sl₂.1 - Y) ≤ D)
    (j : Fin 3) :
    QB (KLm X * (1 + 36 * (1 + D) ^ 2) ^ 2 * (Mu + 6 * Mu * (1 + D) ^ 2) * (R ^ 2) ^ (j : ℕ)) R⁻¹
      ((L R).lab j sl₁ sl₂)
      (lineModel X (Lib.Misc.kU ((jointSiteSites b).pos sl₁.1) Y) (fun i γ => sLen b sl₁.1 * sLen b sl₂.1 *
        f (sDir sl₁.1) (sDir sl₂.1) R (f3 i) γ sl₂.2 ((jointSiteSites b).pos sl₁.1 - Y)) j sl₁.2)
      (lineModel X (Lib.Misc.kU 0 ((jointSiteSites b).pos sl₂.1)) (fun i γ => sLen b sl₁.1 * sLen b sl₂.1 *
        f (sDir sl₁.1) (sDir sl₂.1) R (f3 i) γ sl₂.2 (0 - (jointSiteSites b).pos sl₂.1)) j sl₁.2)
      (lineModel X (Lib.Misc.kU 0 Y) (fun i γ => sLen b sl₁.1 * sLen b sl₂.1 *
        f (sDir sl₁.1) (sDir sl₂.1) R (f3 i) γ sl₂.2 (0 - Y)) j sl₁.2) := by
  set m := (jointSiteSites b).pos sl₁.1
  set m' := (jointSiteSites b).pos sl₂.1
  have hR0 : 0 < R := by linarith
  have hε : 0 ≤ R⁻¹ := inv_nonneg.mpr hR0.le
  -- the annuli
  have e1 : m - m' + Y = m - (m' - Y) := by abel
  have ha1 := ann_of hY1 hY2 (P := m) (Q := m') (by rw [e1]; exact (enorm4_sub_le _ _).trans (by linarith))
  have e2 : (0 : Dir → ℝ) - Y + Y = 0 := by abel
  have ha2 := ann_of hY1 hY2 (P := 0) (Q := Y) (by rw [e2, Lib.Misc.enorm4_zero]; linarith)
  have hS : ∀ i : ℕ, i ≤ 2 → ∀ γ : LieIdx N, QB (Mu * (R ^ 2) ^ i) R⁻¹
      (Fn (sType b sl₁.1) (sType b sl₂.1) γ sl₂.2 R (f3 i) (m - m')) 0 0 0 := by
    intro i hi γ
    refine QB.small12 (by positivity) hε ?_
    refine ((hG sl₁.1 sl₂.1 γ sl₂.2 i hi).abs_le (by linarith [ha1.1]) (by linarith [ha1.2])).trans
      (le_of_eq (by ring))
  have hpp : enorm4 (0 : Dir → ℝ) + enorm4 Y ≤ 4 * R * (1 + D) := by rw [Lib.Misc.enorm4_zero]; nlinarith
  have hq := slot_quad X (p := 0) (u := m) (p' := Y) (u' := m' - Y) (c := sLen b sl₁.1 * sLen b sl₂.1) hR hD h16
    ha2.1 ha2.2 hpp hm hm' (sLen2_le hb _ _) hS
    (f := fun i γ z => f (sDir sl₁.1) (sDir sl₂.1) R (f3 i) γ sl₂.2 z)
    (fun i hi γ => hf (sDir sl₁.1) (sDir sl₂.1) γ sl₂.2 i hi) j (by omega) sl₁.2
  have e3 : Y + (m' - Y) = m' := add_sub_cancel Y m'
  simp only [e3, zero_add] at hq
  have hL : (L R).lab j sl₁ sl₂ = lineModel X (Lib.Misc.kU m m') (fun i γ => Fn (sType b sl₁.1) (sType b sl₂.1) γ sl₂.2 R
      (f3 i) (m - m') + sLen b sl₁.1 * sLen b sl₂.1 * f (sDir sl₁.1) (sDir sl₂.1) R (f3 i) γ sl₂.2 (m - m'))
      j sl₁.2 := by
    rw [show (L R).lab j sl₁ sl₂ = L R j sl₁.1 sl₂.1 sl₁.2 sl₂.2 from rfl, raw_line X _ _ (L R) j]
    refine lineModel_congr X _ _ _ fun i hi γ => ?_
    have hi2 : i ≤ 2 := le_trans hi (by omega)
    have h1 := tc_frame_split X (jointSiteSites b) (jointSiteSites b) (L R) (TwoVertices.lineLead2 b X f R)
      sl₁.1 sl₂.1 (f3 i) γ sl₂.2
    have h2 := tc_frame_lineLead2 (b := b) X f R sl₁.1 sl₂.1 (f3 i) γ sl₂.2
    have h3 := hrep (f3 i) sl₁.1 sl₂.1 γ sl₂.2 (by linarith [ha1.1]) (by linarith [ha1.2])
    rw [fin3_cast hi2] at h1 h2 h3
    rw [h1, h2, h3]
  rw [hL]
  exact hq

/-- **The leads of (iii) are bounded.** -/
theorem leadIII_le (X : Lie N) {f : Option Dir → Option Dir → ℝ → Fin 3 → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ}
    {R Mu : ℝ} (hb : 1 ≤ b) (hR : 2 ≤ R)
    (hf : ∀ (o o' : Option Dir) (γ β : LieIdx N) (j : ℕ), j ≤ 2 →
      AnnB (f o o' R (f3 j) γ β) R (Mu * (R ^ 2) ^ j))
    (sl₁ sl₂ : JSlot N) {Y P Q : Dir → ℝ} (hY1 : R / 2 ≤ enorm4 Y) (hY2 : enorm4 Y ≤ 3 * R)
    (hP : enorm4 P ≤ R / 16) (hQ : enorm4 (Q - Y) ≤ R / 16) (j : Fin 3) :
    |lineModel X (Lib.Misc.kU P Q) (fun i γ => sLen b sl₁.1 * sLen b sl₂.1 *
        f (sDir sl₁.1) (sDir sl₂.1) R (f3 i) γ sl₂.2 (P - Q)) j sl₁.2| ≤
      (KLm X * 37 ^ 2 * 6 * Mu) * (R ^ 2) ^ (j : ℕ) :=
  lineVal X (c := sLen b sl₁.1 * sLen b sl₂.1) hR hY1 hY2 hP hQ (sLen2_le hb _ _)
    (f := fun i γ z => f (sDir sl₁.1) (sDir sl₂.1) R (f3 i) γ sl₂.2 z)
    (fun i hi γ => hf (sDir sl₁.1) (sDir sl₂.1) γ sl₂.2 i hi) j (by omega) sl₁.2

/-- **A crude bound of a product of five factors.** -/
theorem crude_piece {W B R : ℝ} {x : Fin 5 → Fin 3 → ℝ} {A : Fin 5 → ℝ} (hR : 1 ≤ R)
    (h : ∀ (k : Fin 5) (j : Fin 3), |x k j| ≤ A k * (R ^ 2) ^ (j : ℕ))
    (h5 : |W| * (3 ^ 5 * (9 ^ 5 * (A 0 * A 1 * A 2 * A 3 * A 4))) ≤ B) :
    |W * coefProd x 2| ≤ B * R ^ 4 := by
  have hcp := coefProd_le (pow_nonneg (zero_le_one.trans hR) 2) h 2
  rw [prod_five] at hcp
  rw [abs_mul]
  calc |W| * |coefProd x 2| ≤ |W| * (3 ^ 5 * (9 ^ 5 * (A 0 * A 1 * A 2 * A 3 * A 4)) * (R ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hcp (abs_nonneg _)
    _ = |W| * (3 ^ 5 * (9 ^ 5 * (A 0 * A 1 * A 2 * A 3 * A 4))) * (R ^ 2) ^ 2 := (mul_assoc _ _ _).symm
    _ ≤ B * (R ^ 2) ^ 2 := mul_le_mul_of_nonneg_right h5 (pow_nonneg (sq_nonneg R) 2)
    _ = B * R ^ 4 := by ring

end YMFlow.M3.Proofs.TwoVertices
