module

public import YMFlow.M1.Proofs.Fe.LieF
public import YMFlow.M1.Proofs.Fe.Gauss
public import YMFlow.M1.Proofs.Fe.Count
public import YMFlow.M1.Statements.Gauss
public import YMFlow.Lib.Graphs.Graphs01

public section

namespace YMFlow.M1.Fe

open YMFlow MvPolynomial MeasureTheory

/-- The constant of the moment bound after rescaling. -/
@[expose] noncomputable def M0 (K : ℕ → ℝ) (CJ : ℝ) (d : ℕ) : ℝ :=
  1 + ∑ l ∈ Finset.range (d + 1), 2 ^ l * ((2 + CJ) ^ l + K l + 1)

theorem M0_nonneg (K : ℕ → ℝ) (hK : ∀ l, 0 ≤ K l) {CJ : ℝ} (hCJ : 0 ≤ CJ) (d : ℕ) :
    0 ≤ M0 K CJ d := by
  unfold M0
  refine add_nonneg zero_le_one (Finset.sum_nonneg fun l _ => ?_)
  have := hK l
  positivity

theorem Mb_le (K : ℕ → ℝ) (hK : ∀ l, 0 ≤ K l) {CJ : ℝ} (hCJ : 0 ≤ CJ) (d : ℕ) {R c β : ℝ}
    (hR : 1 ≤ R) (hc0 : 0 ≤ c) (hc : c ≤ (2 + CJ) * R) (hβ0 : 0 ≤ β) (hβ : β ≤ R) :
    Mb K d c β ≤ M0 K CJ d * R ^ d := by
  have hR0 : 0 ≤ R := by linarith
  have hRd : ∀ l ≤ d, R ^ l ≤ R ^ d := fun l hl => pow_le_pow_right₀ hR hl
  have h1 : (1 : ℝ) ≤ R ^ d := one_le_pow₀ hR
  unfold Mb M0
  rw [add_mul, one_mul, Finset.sum_mul]
  refine add_le_add h1 (Finset.sum_le_sum fun l hl => ?_)
  have hl' : l ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hcl : c ^ l ≤ (2 + CJ) ^ l * R ^ d := by
    calc c ^ l ≤ ((2 + CJ) * R) ^ l := pow_le_pow_left₀ hc0 hc l
      _ = (2 + CJ) ^ l * R ^ l := mul_pow _ _ _
      _ ≤ (2 + CJ) ^ l * R ^ d := mul_le_mul_of_nonneg_left (hRd l hl') (by positivity)
  have hbl : β ^ l ≤ R ^ d := (pow_le_pow_left₀ hβ0 hβ l).trans (hRd l hl')
  have hKl : K l ≤ K l * R ^ d := le_mul_of_one_le_right (hK l) h1
  have : c ^ l + K l + β ^ l ≤ ((2 + CJ) ^ l + K l + 1) * R ^ d := by nlinarith
  calc 2 ^ l * (c ^ l + K l + β ^ l) ≤ 2 ^ l * (((2 + CJ) ^ l + K l + 1) * R ^ d) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = 2 ^ l * ((2 + CJ) ^ l + K l + 1) * R ^ d := by ring

theorem ldist_self_torus {L : ℕ+} (e : Link (Torus L)) : ldist e e = 0 := by
  simp [ldist, pdist, CoordAbs.cabs]

theorem gdata_of_partVI (hMom : Facts.Gauss.MomentStmt) {N : ℕ} {p : BlockParams} {c C : ℝ}
    {Kf : Kern} (hVI : Fluctuation.PartVI p c C Kf) (hc : 0 < c) (hb : 0 < p.b) (Lc Lf : ℕ+)
    (h : (Lf : ℕ) = p.b * Lc) :
    GData (N := N) (b := p.b) (jmapT p Lc Lf Kf) (gammaT p Lc Lf Kf) (Kmom C)
      (4 * |C| * Lib.Graphs.B1 (c / 4) ^ 4) := by
  obtain ⟨hpd, -, -, -, -, -, -, -, hg, hj, -⟩ := hVI Lc Lf h
  have hC : ∀ e, gammaT p Lc Lf Kf e e ≤ C := fun e => by
    have := (le_abs_self _).trans (hg e e)
    simpa [ldist_self_torus] using this
  obtain ⟨hz, hm⟩ := zeta_data (N := N) (b := p.b) hMom (gammaT p Lc Lf Kf)
    (gammaT_posSemidef p Lc Lf Kf hpd) C hC
  exact ⟨hz, hm, Kmom_nonneg C, by have := Lib.Graphs.B1_nonneg (c / 4); positivity,
    jmap_rowsum p Lc Lf Kf h hb hc hj⟩

end YMFlow.M1.Fe
