module

public import SigmaModel.Statements.Count.Printed
public import SigmaModel.Proofs.Count.RuleDisk.Proof
import all SigmaModel.Proofs.Count.RuleDisk.Proof
public import SigmaModel.Proofs.Count.RuleRestores.Closed.CountRuleRestores
public import SigmaModel.Proofs.Count.RuleRestores.Closed.CountRuleHolomorphic
public import SigmaModel.Proofs.Count.Contract.AdmittedNorm
public import SigmaModel.Proofs.Count.Contract.Contract

/-! `CountRuleContract.Stmt`, L7030–L7041: Cauchy's formula on the discs of the segment, for lists
bounded in the printed norm. -/

public section

open scoped ENNReal

namespace SigmaModel

namespace CountPrinted

open CountRemainder CountRuleDiskAux

variable {n : ℕ} {G : Type} [AddCommGroup G]

/-- The disc of the segment stays in the class of amplitude 4, from the bounds of amplitude 2 in the
printed norm. -/
private theorem disk_line [Nonempty (Sph n)] {T : Periods G} {s : StepScales n} {i : ℕ}
    {w : ℝ} {a d : CountRemainder n G} (hδ : 0 < s.δ i) (hω : 0 < s.ω i) (hu : 0 < s.u i)
    (ha : a.Admitted T turnCodes s i 7 32 2 w) (hd : d.Admitted T turnCodes s i 7 32 2 w)
    (hfin : (d - a).atLevel T s i 7 32 < ∞) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (z : ℂ)
    (hz : ‖z - (t : ℂ)‖ * ((d - a).atLevel T s i 7 32).toReal ≤ 2) :
    (a.line (d - a) z).Admitted T turnCodes s i 7 32 4 w := by
  let D := ((d - a).atLevel T s i 7 32).toReal
  obtain ⟨hb, hf, hp, hbc, hfc, hpc⟩ := CountRuleDiskAux.norm_components T s i hδ hω (d - a) hfin
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have hsδ : 2 * s.δ i + ‖z - (t : ℂ)‖ * (D * s.δ i) ≤ 4 * s.δ i := by
    nlinarith [mul_le_mul_of_nonneg_right hz hδ.le]
  have hsω : 2 * s.ω i + ‖z - (t : ℂ)‖ * (D * s.ω i) ≤ 4 * s.ω i := by
    nlinarith [mul_le_mul_of_nonneg_right hz hω.le]
  have Hs {J : Type} [AddCommGroup J] {U : Periods J} {F H : TermFamily ℂ n J}
      (hF : F.IsRegular U 7 (s.M i) (s.u i) 32 (2 * s.δ i))
      (hH : H.IsRegular U 7 (s.M i) (s.u i) 32 (2 * s.δ i))
      (hh : smoothNorm U 7 (s.M i) (s.u i) 32 (H - F) ≤ ENNReal.ofReal (D * s.δ i)) :
      (F + z • (H - F)).IsRegular U 7 (s.M i) (s.u i) 32 (4 * s.δ i) :=
    (term_line hF hH hu (mul_nonneg hD hδ.le) hh ht z).mono hsδ
  have Hc {J : Type} [AddCommGroup J] {U : Periods J} {F H : WeightFamily ℂ n J}
      (hF : F.IsRegular U (s.M i) (s.u i) 32 (2 * s.ω i))
      (hH : H.IsRegular U (s.M i) (s.u i) 32 (2 * s.ω i))
      (hh : coverNorm U (s.M i) 32 (H - F) ≤ ENNReal.ofReal (D * s.ω i)) :
      (F + z • (H - F)).IsRegular U (s.M i) (s.u i) 32 (4 * s.ω i) :=
    (cover_line hF hH (mul_nonneg hD hω.le) hh ht z).mono hsω
  obtain ⟨haB, haF, haP, haFC, haPC, haA⟩ := ha
  obtain ⟨hdB, hdF, hdP, hdFC, hdPC, hdA⟩ := hd
  exact ⟨CountRuleDiskAux.bulk_line hu (by decide) haB hdB (Hs haB.smooth hdB.smooth hb)
    (Hc haB.cover hdB.cover hbc), Hs haF hdF hf, Hs haP hdP hp,
    Hc haFC hdFC hfc, Hc haPC hdPC hpc, CountRuleDiskAux.agrees_line haA hdA z⟩

private theorem admitted_mono {G : Type} [AddCommGroup G] {n : ℕ} {T : Periods G} {s : StepScales n}
    {i : ℕ} {w : ℝ} {a : CountRemainder n G} (hδ : 0 < s.δ i) (hω : 0 < s.ω i)
    (h : a.Admitted T turnCodes s i 7 32 2 w) : a.Admitted T turnCodes s i 7 32 (2 + 2) w := by
  obtain ⟨hB, hF, hP, hFC, hPC, hA⟩ := h
  have h1 : 2 * s.δ i ≤ (2 + 2) * s.δ i := by linarith
  have h2 : 2 * s.ω i ≤ (2 + 2) * s.ω i := by linarith
  exact ⟨⟨hB.smooth.mono h1, hB.cover.mono h2, hB.translate, hB.square, hB.affine⟩,
    hF.mono h1, hP.mono h1, hFC.mono h2, hPC.mono h2, hA⟩

private theorem range_frame : CountContinuityFrame fun {n} {_ _} _ _ _ _ _ L H _ _ _ _ _ =>
    3 ≤ n ∧ 2 ≤ L ∧ 1 < H := by
  intro n hn φ _ Cl _
  exact ⟨2, 1, one_pos, fun L _ hL2 _ T V _ _ σ a C ρ _ _ _ _ _ _ => ⟨1, le_rfl, fun W _ =>
    ⟨1, le_rfl, fun K _ => ⟨3, 1001, le_rfl, by norm_num, fun C' _ P D _ _ =>
      ⟨2, by norm_num, fun H hH _ _ _ => ⟨hn, hL2, by linarith⟩⟩⟩⟩⟩⟩

end CountPrinted

open CountPrinted CountRuleDiskAux CountRemainder

theorem CountRuleContract.proof : CountRuleContract.Stmt := by
  apply CountContinuityFrame.map (CountContinuityFrame.and (CountContinuityFrame.and
    (CountContinuityFrame.and CountRuleRestores.proof CountRuleHolomorphic.proof)
    CountRuleDisk.proof) range_frame)
  intro n e v h T V Cl φ L H P D W K C hTs hVs hAll
  obtain ⟨⟨⟨hR, hH⟩, hD⟩, hn, hL, hH1⟩ := hAll
  intro j hj G G' _ _ _ _ U U' w w' hw hl hl' hww hm hm' i hi s b hb Q hQ a d ha hd X
  have hQs : Q.formal.sym = turnCodes := by rcases hQ with rfl | rfl <;> assumption
  let F := fun a => (countRule h G G' X U U' a).remainder
  have hX := hR j hj G G' U U' w w' hw hl hl' hww hm hm' i hi b hb Q hQ
  have hpos := (hD j hj G G' U U' w w' hw hl hl' hww hm hm' i hi).1
  have hi0 := hpos i (by simp)
  have hi1 := hpos (i + 1) (by simp)
  have hu : 0 < s.u i := (CountRuleDiskAux.scales_pos hn hL hH1 (i + j) i).2.2
  have : Nonempty (Sph n) := ⟨tilt h 0⟩
  have hna : a.atLevel U s i 7 32 ≤ 2 := by
    simpa using CountAdmittedNorm.proof U s i 7 7 32 32 2 w turnCodes a hi0.1 hi0.2 le_rfl le_rfl ha
  have hnd : d.atLevel U s i 7 32 ≤ 2 := by
    simpa using CountAdmittedNorm.proof U s i 7 7 32 32 2 w turnCodes d hi0.1 hi0.2 le_rfl le_rfl hd
  have hfin : (a - d).atLevel U s i 7 32 < ⊤ :=
    (CountRemainder.norm_sub_le ha.isSmooth hd.isSmooth).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hna.trans_lt (by norm_num), hnd.trans_lt (by norm_num)⟩)
  have adm {z : CountRemainder n G} (hz : z.Admitted U turnCodes s i 7 32 (2 + 2) w) :=
    hX.1 z (by simpa [X, CountTower.stepData, FormalTower.stepData, hQs] using hz)
  have sm {z : CountRemainder n G} (hz : z.Admitted U turnCodes s i 7 32 (2 + 2) w) :
      (F z).IsSmooth U' 7 (s.u (i + 1)) := (adm hz).2.2.2.2.isSmooth
  refine CountContract.proof U U' s i hpos d a F hfin (sm (admitted_mono hi0.1 hi0.2 hd))
    (sm (admitted_mono hi0.1 hi0.2 ha)) ?_
  intro t ht ρ hρ hprod
  obtain ⟨ρ', hρ', hprod'⟩ := CountRuleDiskAux.radius_margin hρ hprod
  have hline : ∀ z ∈ Metric.ball (t : ℂ) ρ',
      (d.line (a - d) z).Admitted U turnCodes s i 7 32 4 w := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    exact disk_line hi0.1 hi0.2 hu hd ha hfin ht z
      ((mul_le_mul_of_nonneg_right hz.le ENNReal.toReal_nonneg).trans hprod')
  refine ⟨hH j hj G G' U U' w w' hw hl hl' hww hm hm' i hi b hb Q hQ d (a - d) t ρ ρ' hρ hρ' hline,
    fun z hz => ?_⟩
  have hz' : z ∈ Metric.ball (t : ℂ) ρ' :=
    Metric.mem_ball.2 ((Metric.mem_sphere.1 hz).trans_lt hρ')
  have hAz := hline z hz'
  rw [show (4 : ℝ) = 2 + 2 by norm_num] at hAz
  exact CountAdmittedNorm.proof U' s (i + 1) 7 7 64 64 (1 / 2) w' X.sym _ hi1.1 hi1.2 le_rfl le_rfl
    (adm hAz).2.2.2.2

end SigmaModel
