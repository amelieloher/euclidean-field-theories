module

public import SigmaModel.Proofs.Excess.Slope.Family
public import SigmaModel.Proofs.Excess.Slope.Grid
public import SigmaModel.Proofs.Excess.RealTime.RealTime
public import SigmaModel.Proofs.Excess.Spectra.CountSpectra
public import SigmaModel.Proofs.Excess.Small.RemainderBound
public import SigmaModel.Proofs.Excess.Width.CountWidthWindow
public import SigmaModel.Proofs.Excess.Small.WidthSeed
public import SigmaModel.Proofs.Loc.RectanglePressure.Pressure
public import SigmaModel.Statements.Excess.Slope
public import SigmaModel.Statements.Mass.Cylinder

/-! CountInitialWidth, t.count.trace Step 1 (L7231–L7247).
-/

public section

open Filter
open scoped Topology

namespace SigmaModel

open CountSlopeAux in
theorem CountInitialWidth.proof_of (hslope : CountSlope.Stmt) (hcyl : MassCylinder.Stmt) :
    CountInitialWidth.Stmt := by
  intro n hn
  obtain ⟨D⟩ := CountSpectra.proof n hn
  obtain ⟨p, hp⟩ : ∃ p : ℝ → ℝ, ∀ β, 0 < β → IsPressure n β (p β) := by
    classical
    refine ⟨fun β => if hβ : 0 < β then (LocPressureExists.proof n hn β hβ).choose else 0,
      fun β hβ => ?_⟩
    simpa [hβ] using (LocPressureExists.proof n hn β hβ).choose_spec
  obtain ⟨L₁, hL₁, hslope⟩ := hslope n hn
  obtain ⟨L₂, -, hcyl⟩ := hcyl n hn
  let L := 2 ^ (max L₁ L₂)
  have hLm : max L₁ L₂ < L := Nat.lt_two_pow_self
  have hL2 : 2 ≤ L := by omega
  have hdy : IsDyadic L := ⟨_, rfl⟩
  obtain ⟨H₁, -, hslope⟩ := hslope L (by omega) hdy
  obtain ⟨H₂, -, hcyl⟩ := hcyl L (by omega) hdy
  let H := max H₁ H₂
  obtain ⟨C, C', δ, hC, hC', hδ, hδ1, hslope⟩ := hslope H (le_max_left _ _)
  obtain ⟨j₀, A₀, c, b₁, -, hc, -, hcyl⟩ := hcyl H (le_max_right _ _)
  let h : ℝ → ℕ := fun β => L ^ gridTop n L H β
  obtain ⟨c₁, c₂, hc₁, hc₂, hgrid⟩ := grid_compare hn hL2 H
  have hh : Tendsto h atTop atTop := tendsto_gridLength hn hc₁ hgrid
  obtain ⟨B, hB, hrem⟩ := CountRemainderBound.proof 1 C C' δ one_pos hC hC' hδ hδ1
  obtain ⟨A, hA, hwin⟩ := CountWidthWindow.proof h D.s 1 B δ one_pos hB hδ hδ1 hh (by
    intro U hU
    obtain ⟨⟨G, hG⟩, hall⟩ := hslope D p hp U hU
    obtain ⟨hS, hN, hdec⟩ := hall G hG
    exact ⟨G, fun X hX Y hY => (hN X hX Y hY).2,
      hrem U h (D.g p) G hG hS (fun X hX => hdec X (by linarith))⟩)
  obtain ⟨K₀, -, hseed⟩ := CountWidthSeed.proof A δ (c * c₁) hA hδ hδ1 (by positivity)
  let K : ℝ := max (max K₀ 16) A₀
  have hK₀ : K₀ ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK16 : 16 ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hKA : (A₀ : ℝ) ≤ K := le_max_right _ _
  have hLj : (1 : ℝ) ≤ (L : ℝ) ^ j₀ := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))
  obtain ⟨e, he, he'⟩ := exists_nat_pow_near (x := K * (L : ℝ) ^ j₀) (y := 2)
    (by nlinarith) (by norm_num)
  have hev : ∀ᶠ β in atTop, ∀ D' : CountFamily n, ∃ b : ℕ, 8 ≤ b ∧ Even b ∧
      (b : ℝ) ≤ 2 * K * c₂ * rBeta n β ∧ D'.ratio β ((b : ℝ) / 2) b ≤ 1 / 100 := by
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop b₁, hgrid,
      hh.eventually_ge_atTop 1, hwin K (by linarith) (by linarith)] with β hβ hβ₁ hg h1 hw D'
    obtain ⟨hj, hgap⟩ := hcyl β hβ₁
    let r := screenBase n L j₀ H β
    have hr : h β = L ^ j₀ * r := by
      change L ^ gridTop n L H β = L ^ j₀ * L ^ (gridTop n L H β - j₀)
      rw [← pow_add, Nat.add_sub_cancel' hj]
    have hrR : (h β : ℝ) = (L : ℝ) ^ j₀ * r := by rw [hr]; push_cast; rfl
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have h1R : (1 : ℝ) ≤ h β := by exact_mod_cast h1
    let b := 2 ^ (e + 1) * r
    have hbR : (b : ℝ) = 2 ^ (e + 1) * r := by push_cast [b]; rfl
    have hlo : K * h β ≤ b := by
      rw [hbR, hrR, ← mul_assoc]; exact mul_le_mul_of_nonneg_right he'.le hr0
    have hhi : (b : ℝ) ≤ 2 * K * h β := by
      rw [hbR, hrR, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right he hr0]
    have hb8 : 8 ≤ b := by
      have : (8 : ℝ) ≤ b := by nlinarith
      exact_mod_cast this
    have hbe : Even b := ⟨2 ^ e * r, by simp only [b]; ring⟩
    refine ⟨b, hb8, hbe, ?_, ?_⟩
    · nlinarith [hg.2]
    rw [ratio_congr CountRealTime.proof hn D' D hβ (hp β hβ) hb8 hbe]
    have hb3 : 3 ≤ b := by omega
    have hrb : 0 < rBeta n β := Real.exp_pos _
    have hA₀ : A₀ ≤ 2 ^ (e + 1) := by
      have : (A₀ : ℝ) ≤ 2 ^ (e + 1) := by nlinarith
      exact_mod_cast this
    have hout := hseed K hK₀ n β (h β) b (by omega) hb8 hbe hlo hhi (D β hβ b hb3)
      (fun i hi => ((hgap (e + 1) b hA₀ rfl hb3 (D β hβ b hb3)).1 i hi).trans
        (Real.exp_le_exp.mpr (by
          rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by linarith) hrb]
          nlinarith [mul_le_mul_of_nonneg_left hg.1 hc.le])))
      (by simpa only [famS D hβ hb3] using hw b hb8 hlo hhi)
    unfold CountFamily.ratio
    rw [famS D hβ hb3, famS D hβ hb3, show 2 * ((b : ℝ) / 2) = b by ring]
    exact hout
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 hev
  exact ⟨2 * K * c₂, max b₀ 1, by positivity, by positivity,
    fun β hβ D' => hb₀ β ((le_max_left _ _).trans hβ) D'⟩

end SigmaModel
