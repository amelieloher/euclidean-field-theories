module

public import SigmaModel.Proofs.Count.TransferCover.RootDifference
public import SigmaModel.Proofs.Count.TransferCover.KineticSum
public import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry
public import SigmaModel.Statements.Count.RuleAssembly

/-! Persistence of the tower hypotheses and common output scales (L7055–L7062). -/

@[expose] public section

namespace SigmaModel.CountTransferCover

def towerConclusion (n : ℕ) (T V : CountTower) (Cl : StepClass)
    (φ : ℝ → ℝ) (L : ℕ) (H : ℝ) : Prop :=
  3 ≤ n ∧ 2 ≤ L ∧ 1 < H ∧ Cl.IsValid ∧
  T.IsRegular .plus φ n L Cl ∧ V.IsRegular .minus φ n L Cl ∧
  ∃ σ a C ρ, 0 < a ∧ 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
    (∀ i, CoefBound (T.formal.poly i) σ C ∧ CoefBound (V.formal.poly i) σ C) ∧
    (∀ i, 0 < i → T.DiffLe V (ordinaryGrid φ L) i a (C * ρ ^ i) ∧
      CoefBound (T.formal.poly i - V.formal.poly i) σ (C * ρ ^ i))

theorem tower_frame : CountContinuityFrame
    (fun {n} {_ _} _ T V Cl φ L H _ _ _ _ _ => towerConclusion n T V Cl φ L H) := by
  intro n hn φ hφ Cl hCl
  refine ⟨2, 1, one_pos, ?_⟩
  intro L hL hL2 he T V hT hV σ a C ρ ha hC hρ hρ' hco hd
  refine ⟨1, le_rfl, fun W hW => ⟨1, le_rfl, fun Kc hKc => ?_⟩⟩
  refine ⟨3, 1001, le_rfl, by norm_num, fun C₀ hC₀ P Dlog hP hDl => ?_⟩
  exact ⟨2, one_lt_two, fun H hH e v h =>
    ⟨hn, hL2, one_lt_two.trans_le hH, hCl, hT, hV, σ, a, C, ρ, ha, hC, hρ, hρ', hco, hd⟩⟩

theorem stepH_gt_one {n L : ℕ} {H : ℝ} (hn : 3 ≤ n) (hL : 2 ≤ L) (hH : 1 < H)
    (k : ℕ) : 1 < stepH n L H k := by
  have hγ : 0 ≤ stiffGamma n L := by
    unfold stiffGamma
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    exact div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hL')) (by positivity)
  unfold stepH
  linarith [mul_nonneg hγ (Nat.cast_nonneg (α := ℝ) k)]

theorem stepM_pos {n L : ℕ} {H : ℝ} (hn : 3 ≤ n) (hL : 2 ≤ L) (hH : 1 < H)
    (k : ℕ) : 1 ≤ stepM n L H k := by
  unfold stepM
  exact Nat.one_le_iff_ne_zero.mpr (by
    intro h
    have hh := Nat.le_ceil (Real.log (stepH n L H k) ^ 2)
    rw [h, Nat.cast_zero] at hh
    have hp := Real.log_pos (stepH_gt_one hn hL hH k)
    nlinarith)

theorem stepDelta_positive {n L : ℕ} {H : ℝ} (hn : 3 ≤ n) (hL : 2 ≤ L) (hH : 1 < H)
    (D : ℝ) (k : ℕ) : 0 < stepDelta n L H D k := by
  have h := stepH_gt_one hn hL hH k
  exact div_pos (Real.rpow_pos_of_pos (Real.log_pos h) _) (pow_pos (by linarith) _)

theorem restoration_poly_eq {n L : ℕ} {φ : ℝ → ℝ} {Cl : StepClass}
    {T : CountTower} {g : CountGridKind} (hT : T.IsRegular g φ n L Cl)
    (s : StepScales n) (i : ℕ) (b W Kc : ℝ)
    (D : BulkPart ℂ n) {e v : Amb n} (h : IsFrame e v) :
    ((T.stepData Cl s i b W Kc).restoration D h).poly = T.formal.poly (i + 1) := by
  rw [FormalTower.poly_succ]
  unfold StepData.restoration StepData.formalOut StepData.formalIn CountTower.stepData
    FormalTower.stepData FormalTower.out FormalTower.input FormalTower.rules StepGeometry.ofRoots
  rw [hT.1]

theorem restoration_root_row {n L : ℕ} {φ : ℝ → ℝ} {Cl : StepClass}
    {T : CountTower} {g : CountGridKind} (hT : T.IsRegular g φ n L Cl)
    (s : StepScales n) (i : ℕ) (b W Kc : ℝ)
    (D : BulkPart ℂ n) {e v : Amb n} (h : IsFrame e v) :
    let R := (T.stepData Cl s i b W Kc).restoration D h
    ∀ e, (Summable fun f => ‖rootRow R e f‖) ∧ (∑' f, ‖rootRow R e f‖) ≤ Cl.B := by
  intro R e
  have hreg := hT.2.2.2.adapted (i + 1)
  have hb := EdgeCoef.distLe_row hreg.valid.c_pos.le hreg.regular.root.bound e
  simpa [rootRow, R, StepData.restoration, CountTower.stepData, FormalTower.stepData,
    FormalTower.rules, StepGeometry.ofRoots, edgeKer, LocSiteSums.toLattice_toPlane] using hb

end SigmaModel.CountTransferCover



