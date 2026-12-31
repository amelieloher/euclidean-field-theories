module

public import SigmaModel.Proofs.Loc.PressureNodes.RunMesh
public import SigmaModel.Proofs.Loc.PressureNodes.NodeEstimate
public import SigmaModel.Statements.Drift.Setup
public import SigmaModel.Proofs.Loc.LogDetCorrection.Assembly
public import SigmaModel.Proofs.Cost.TraceLow.Scales
public import SigmaModel.Proofs.Loc.CylinderPressure.Assembly

/-! LocPressureNodes (L3202–L3211), from the pin, pressure and regular-grid estimates. -/

public section

namespace SigmaModel

open Real LocPressureNodes

private theorem budget_mono {C C' b : ℝ} {e E : ℕ} (hC : 0 ≤ C) (hCC : C ≤ C')
    (hb : 0 < b) (hl : 1 ≤ log b) (he : e ≤ E) :
    C * b⁻¹ * log b ^ e ≤ C' * b⁻¹ * log b ^ E :=
  mul_le_mul (mul_le_mul_of_nonneg_right hCC (by positivity))
    (pow_le_pow_right₀ hl he) (by positivity) (by positivity [hC.trans hCC])

private theorem pin_budget_mono {C C' b T W : ℝ} {e E : ℕ}
    (hC : 0 ≤ C) (hCC : C ≤ C') (hb : 0 < b) (hl : 1 ≤ log b) (he : e ≤ E)
    (hT : 0 ≤ T) (hW : 0 ≤ W) :
    C * T * W * b⁻¹ * log b ^ e ≤ C' * T * W * b⁻¹ * log b ^ E := by
  have h := mul_le_mul_of_nonneg_left (budget_mono hC hCC hb hl he) (mul_nonneg hT hW)
  convert h using 1 <;> ring

theorem LocPressureNodes.proof_of (setup : RegularSetupExists.Stmt)
    (pinLower : LocPinLower.Stmt) (pinUpper : LocPinUpper.Stmt)
    (bulkLower : LocBulkLower.Stmt) (bulkUpper : LocBulkUpper.Stmt) :
    LocPressureNodes.Stmt := by
  intro n hn
  obtain ⟨φ, hφ⟩ := CostTraceLow.exists_bump
  obtain ⟨Ag, F, cg, cs, Cst, L₀, _, _, _, hL₀, hsetup⟩ := setup n hn φ hφ
  let L := 2 ^ L₀
  let _ : NeZero L := ⟨by dsimp [L]; positivity⟩
  have hL : 8 ≤ L := hL₀.trans (Nat.lt_two_pow_self (n := L₀)).le
  obtain ⟨rules, CL, σ, κ, C₀, O, ε, hCL, hregular, P, hP, hs⟩ :=
    hsetup L (Nat.lt_two_pow_self (n := L₀)).le ⟨L₀, rfl⟩
  obtain ⟨D, _, hs⟩ := hs P le_rfl
  obtain ⟨H, M, hH, hM, hrun⟩ := hs D le_rfl
  obtain ⟨_, _, _, base⟩ := hrun H le_rfl H le_rfl
  have hpL := pinLower n L hn (by omega) φ Ag F rules σ CL F.rate CL
    hCL hregular.1 hregular.2.1 hregular.2.2.2.1 hregular.2.2.2.2.1
    hregular.2.2.2.2.2 κ base.base base.form base.root hregular.2.2.1
  have hpU := pinUpper n L hn (by omega) φ Ag F rules σ CL F.rate CL
    hCL hregular.1 hregular.2.1 hregular.2.2.2.1 hregular.2.2.2.2.1
    hregular.2.2.2.2.2 κ base.base base.form base.root hregular.2.2.1
  have hbL := bulkLower n L hn (by omega) φ Ag F rules σ CL F.rate CL
    hCL hregular.1 hregular.2.1 hregular.2.2.2.1 hregular.2.2.2.2.1
    hregular.2.2.2.2.2 κ base.base base.form base.root hregular.2.2.1
  have hbU := bulkUpper n L hn (by omega) φ Ag F rules σ CL F.rate CL
    hCL hregular.1 hregular.2.1 hregular.2.2.2.1 hregular.2.2.2.2.1
    hregular.2.2.2.2.2 κ base.base base.form base.root hregular.2.2.1
  obtain ⟨ePL, hpL⟩ := hpL
  obtain ⟨ePU, hpU⟩ := hpU
  obtain ⟨eBL, hbL⟩ := hbL
  obtain ⟨eBU, hbU⟩ := hbU
  let E := max (max ePL ePU) (max eBL (max eBU 1))
  have hePL : ePL ≤ E := by omega
  have hePU : ePU ≤ E := by omega
  have heBL : eBL ≤ E := by omega
  have heBU : eBU ≤ E := by omega
  have hE : 1 ≤ E := by omega
  refine ⟨E, ?_⟩
  intro r₀ r₁ hr₀ _hr₁
  let K := max 1 (max r₀⁻¹ r₁)
  have hK : 1 ≤ K := le_max_left _ _
  have hKp : 0 < K := by linarith
  have hK₀ : 1 / K ≤ r₀ := by
    rw [one_div]
    have h := inv_anti₀ (inv_pos.mpr hr₀)
      ((le_max_left r₀⁻¹ r₁).trans (le_max_right 1 _))
    simpa [K] using h
  have hK₁ : r₁ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  let rlo := 1 / (4 * K ^ 2)
  let rhi := 4 * K ^ 2
  have hrlo : 0 < rlo := by positivity
  have hrhi : rlo ≤ rhi := by
    dsimp [rlo, rhi]
    apply (div_le_iff₀ (by positivity : 0 < 4 * K ^ 2)).2
    nlinarith [one_le_pow₀ hK (n := 2), one_le_pow₀ hK (n := 4)]
  let bareMax := ⌈32 * K ^ 2⌉₊
  have hbare : 32 * K ^ 2 ≤ (bareMax : ℝ) := Nat.le_ceil _
  obtain ⟨cPL, bPL, hcPL, hbPL, pinL⟩ := hpL P D hP rlo rhi hrlo hrhi bareMax
  obtain ⟨cPU, bPU, hcPU, hbPU, pinU⟩ := hpU P D hP rlo rhi hrlo hrhi bareMax
  obtain ⟨cBL, bBL, hcBL, hbBL, bulkL⟩ := hbL P D hP
  obtain ⟨cBU, bBU, hcBU, hbBU, bulkU⟩ := hbU P D hP
  obtain ⟨CD, hCD, det⟩ := LocLogDet.proof.2 F rlo rhi hrlo hrhi
  let C := cPL + cPU + cBL + cBU
  have hC : 0 < C := by positivity
  let b₀ := max (max bPL bPU) (max bBL bBU)
  have h₁ : bPL ≤ b₀ := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : bPU ≤ b₀ := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : bBL ≤ b₀ := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : bBU ≤ b₀ := (le_max_right _ _).trans (le_max_right _ _)
  let Cnode := 2 * C + |((n : ℝ) - 1) / 2| * CD
  let Cfinal := Cnode * (8 * K ^ 2 * 2 ^ E + 4 * K ^ 2 * (L : ℝ) ^ 2) +
    |((n : ℝ) - 1) / 2| * (2 * (M + n)) + 16 * (L : ℝ) ^ 2
  obtain ⟨B₀, hB₀, hlarge⟩ :=
    eventually_large_scale n L H b₀ (M + n) K CL (by omega) (by positivity)
      hK (by linarith)
  refine ⟨Cfinal, B₀, by dsimp [Cfinal, Cnode]; positivity, hB₀, ?_⟩
  intro β p hp t w _ _ ht hw haspect B hB hBB
  have large := hlarge B hBB
  obtain ⟨b, R, Y, reg⟩ := hrun H le_rfl β (large.h_le.trans (hB.le hn))
  let s : StepScales n := ⟨L, H, P, D, gridTop n L H β⟩
  have hrunest : RunEstimates n L E bareMax s β p b₀ K CL Cnode b := by
    constructor
    intro i hi hbi hl T W _ _ hT hW hlegal hasp hsize hadm
    have hb : 1 ≤ b i := (hbPL.trans_le (h₁.trans hbi)).le
    have hbpos := zero_lt_one.trans_le hb
    have hrange : ∀ k ≤ i, s.InRange k (b k) :=
      fun k hk => (reg.strength k (hk.trans hi)).1
    have hsrange : LocScaleRange n L P D s i (b i) :=
      ⟨rfl, rfl, rfl, hH, hi, hrange i le_rfl⟩
    have hprefix := reg.prefix i hi
    have hav : i = 0 ∨ rules.IsAvailable s β b Y i
        (rectChain (towerSide L T i) (towerSide L W i)) := by
      rcases hadm with hz | hadm
      · exact Or.inl hz
      · exact Or.inr (LocRectanglePrefix.proof rules s φ L T W i CL β b Y
          hregular.2.1 hprefix hi hadm)
    have hpl := pinL s β b Y i T W reg.strength_zero reg.vol_zero hrange hsrange
      (h₁.trans hbi) hT hW hasp hlegal hsize hav
    have hpu := pinU s β b Y i T W reg.strength_zero reg.vol_zero hrange hsrange
      (h₂.trans hbi) hT hW hasp hlegal hsize hav
    have hbl := bulkL s β p b Y i reg.strength_zero reg.vol_zero hp hrange hsrange
      (h₃.trans hbi) (Or.inr hprefix)
    have hbu := bulkU s β p b Y i reg.strength_zero reg.vol_zero hp hrange hsrange
      (h₄.trans hbi) (Or.inr hprefix)
    simp only [LocScalarBound, Bool.false_eq_true, ite_false, ite_true] at hpl hpu hbl hbu
    have hpl' := pin_budget_mono (C' := C) hcPL.le (by dsimp [C]; linarith) hbpos hl hePL
      (Nat.cast_nonneg (α := ℝ) T) (Nat.cast_nonneg (α := ℝ) W)
    have hpu' := pin_budget_mono (C' := C) hcPU.le (by dsimp [C]; linarith) hbpos hl hePU
      (Nat.cast_nonneg (α := ℝ) T) (Nat.cast_nonneg (α := ℝ) W)
    have hbl' := budget_mono (C' := C) hcBL.le (by dsimp [C]; linarith) hbpos hl heBL
    have hbu' := budget_mono (C' := C) hcBU.le (by dsimp [C]; linarith) hbpos hl heBU
    apply node_error_rect (v := (Y i).vol) (κ i) hb hC.le hCD.le
    · exact abs_le.mpr ⟨by linarith only [hpl, hpl'], by linarith only [hpu, hpu']⟩
    · exact abs_le.mpr ⟨by linarith only [hbl, hbl'], by linarith only [hbu, hbu']⟩
    · exact (det (κ i) (reg.form i)).2 T W hT hW hasp
  exact choose_mesh hn (by omega) hE ht hw hH hM.le (by linarith) (by dsimp [Cnode]; positivity)
    hK hbare (aspect_sides (by exact_mod_cast NeZero.pos w) hK hK₀ hK₁ haspect)
    hB large b R reg.strength hrunest

end SigmaModel
