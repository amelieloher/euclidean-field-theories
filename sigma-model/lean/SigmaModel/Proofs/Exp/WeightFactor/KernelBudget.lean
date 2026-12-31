module

public import SigmaModel.Proofs.Exp.WeightFactor.AffineJets
public import SigmaModel.Proofs.Exp.WeightFactor.RegularPrecision
import SigmaModel.Proofs.Exp.MarkedJet.Kernels
import SigmaModel.Proofs.Obs.Energy.PrecisionSupport

/-! # Uniform local entry budgets for the affine jet comparison (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

open ObsEnergy

variable {G : Type} [AddCommGroup G]

private theorem grad_abs (T : Periods G) (e : EdgeOf G) (x : G) :
    |gradKer T.step e x| ≤ 1 := by
  classical
  unfold gradKer
  split_ifs <;> norm_num

private theorem rowKer_abs (T : Periods G) {K : EdgeOf G → EdgeOf G → ℝ}
    {B c₀ : ℝ} (hB : 1 ≤ B) (hc : |√c₀| ≤ 1)
    (hK : ∀ e, Summable (fun f => |K e f|) ∧ (∑' f, |K e f|) ≤ B)
    (i : RowOf G) (x : G) :
    |rowKer T.step c₀ K i x| ≤ B := by
  unfold rowKer
  split
  · rw [abs_mul]
    exact (mul_le_mul hc (grad_abs T i.2 x) (abs_nonneg _) zero_le_one).trans
      (by simpa using hB)
  · let f := fun e => K i.2 e * gradKer T.step e x
    have hb (e : EdgeOf G) : |f e| ≤ |K i.2 e| := by
      rw [show f e = _ from rfl, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (grad_abs T e x)
    have hs := (hK i.2).1.of_nonneg_of_le (fun _ => abs_nonneg _) hb
    change |∑' e, f e| ≤ _
    calc
      _ ≤ ∑' e, |f e| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
          (by simpa only [Real.norm_eq_abs] using hs : Summable fun e => ‖f e‖)
      _ ≤ _ := (hs.tsum_le_tsum hb (hK i.2).1).trans (hK i.2).2

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G' : Type} [AddCommGroup G']

/-- The unweighted row bounds of the folded regular kernels. -/
theorem regular_entry_bounds (X : StepOn 𝕜 n G G')
    {Cl : StepClass} {L k : ℕ} {σ : ℕ → ℕ → ℝ} {U W Kc P H B : ℝ}
    (hCl : Cl.IsValid) (hX : X.toStepData.IsRegular Cl n L σ U W Kc P H k)
    (hc : X.T.IsCoarse X.g X.T') (hB : 1 ≤ B) (hBB : Cl.B ≤ B)
    (hcard : (Fintype.card X.g.block : ℝ) ≤ B) :
    (∀ e f, |X.ker.root e f| ≤ B) ∧
    (∀ e f, |X.ker.root' e f| ≤ B) ∧
    (∀ e f, |X.ker.isoM e f| ≤ B) ∧
    (∀ e f, |X.ker.isoN e f| ≤ B) ∧
    (∀ h x, |X.rowK h x| ≤ B) ∧ |√X.S.c₀| ≤ 1 := by
  obtain ⟨ε,κ,C,hS,hO,_⟩ := hX.kernels
  have hg := hO.grid.lawful
  have hs : 1 ≤ (X.g.side : ℝ) := by exact_mod_cast hg.side_pos
  have hC₀ : X.S.c₀ = Cl.c₀ := congrArg StepGeometry.c₀ hS
  have hC : |√X.S.c₀| ≤ 1 := by
    rw [hC₀, abs_of_nonneg (Real.sqrt_nonneg _)]
    simpa using Real.sqrt_le_sqrt hCl.c₀_lt.le
  obtain ⟨hr,hr'⟩ := MarkedJets.root_budgets X hg hc hCl.c_pos.le hO.bounded hO.step
  obtain ⟨hm,hm'⟩ := MarkedJets.isoM_budgets X hg hc hCl.c_pos.le hO.bounded hO.covariant
    hO.exact hO.step
  have hn := MarkedJets.isoN_budget X hCl.c_pos.le hO.bounded hO.covariant
  have entry {I J : Type} {K : I → J → ℝ} {B₁ B₂ : ℝ}
      (h : KernelLe (fun _ _ => 0) 0 K B₁ B₂) (i : I) (j : J) : |K i j| ≤ B₁ :=
    entry_le_of_row (absolute_row le_rfl (fun _ _ => le_rfl) h i) j
  refine ⟨fun e f => (entry hr e f).trans hBB, fun e f => (entry hr' e f).trans hBB,
    ?_, fun e f => (entry hn e f).trans hBB, ?_, hC⟩
  · intro e f
    cases e with
    | inl e => exact (entry hm e f).trans ((div_le_self hCl.B_pos.le hs).trans hBB)
    | inr e => exact (entry hm' e f).trans hBB
  · intro i x
    cases i with
    | inl i =>
      exact rowKer_abs X.T hB hC (fun e => by
        have h := absolute_row le_rfl (fun _ _ => le_rfl) hr e
        exact ⟨h.1,h.2.trans hBB⟩) i x
    | inr i =>
      have hq : KernelLe (fun _ _ => 0) 0 X.ker.avg B B := by
        have h := avg_bound hO.grid hc (a := 0) (N := B) le_rfl hB hcard
        change KernelLe (fun _ _ => 0) 0 (foldKernel X.T'.lift X.T.proj X.O.avg) B B
        rw [hO.step.2.2.1]
        simpa only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul, mul_one] using h
      simpa only [StepOn.rowK, Sum.elim_inr, abs_neg] using entry hq i x

/-- Regular nearby data furnish all kernel budgets used by the affine comparison. -/
theorem regular_kernelComparison {X Y : StepOn 𝕜 n G G'} (h : Common X Y)
    {Cl : StepClass} {a U W Kc P H t B : ℝ} {σ : ℕ → ℕ → ℝ} {L k : ℕ}
    (hCl : Cl.IsValid) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hNear : X.toStepData.IsNear Y.toStepData a σ t)
    (hX : X.toStepData.IsRegular Cl n L σ U W Kc P H k)
    (hY : Y.toStepData.IsRegular Cl n L σ U W Kc P H k)
    (hc : X.T.IsCoarse X.g X.T') (hc' : Y.T.IsCoarse Y.g Y.T')
    (hB : 1 ≤ B) (hBB : Cl.B ≤ B) (hcard : (Fintype.card X.g.block : ℝ) ≤ B) :
    KernelComparison X Y B (4*t) := by
  have hg : Y.g = X.g := by rw [h.same]
  have hcard' : (Fintype.card Y.g.block : ℝ) ≤ B := by rw [hg]; exact hcard
  obtain ⟨hr,hr',hm,hn,hrow,hs⟩ := regular_entry_bounds X hCl hX hc hB hBB hcard
  obtain ⟨hrY,hrY',hmY,hnY,hrowY,_⟩ :=
    regular_entry_bounds Y hCl hY hc' hB hBB hcard'
  obtain ⟨dr,dr',dm,dn⟩ := folded_entry_bounds h hCl ha hNear hX hY
  have hXr e := (absolute_row le_rfl (fun _ _ => le_rfl)
    (regular_folded_root_bound X hCl hX) e).1
  have hYr e := (absolute_row le_rfl (fun _ _ => le_rfl)
    (regular_folded_root_bound Y hCl hY) e).1
  have hT : Y.T = X.T := by rw [h.same]
  have hT' : Y.T' = X.T' := by rw [h.same]
  have ht' : t ≤ 4*t := by linarith
  refine ⟨fun e f => ⟨hr e f,hrY e f,(dr e f).trans ht'⟩,
    fun e f => ⟨hr' e f,hrY' e f,(dr' e f).trans ht'⟩,
    fun e f => ⟨hm e f,hmY e f,(dm e f).trans ht'⟩,
    fun e f => ⟨hn e f,hnY e f,(dn e f).trans ht'⟩, ?_, hs.trans hB⟩
  intro i x
  refine ⟨hrow i x,hrowY i x,?_⟩
  cases i with
  | inl i =>
    simp only [StepOn.rowK, Sum.elim_inl, ← h.c₀, hT]
    exact rowKer_entry_difference X.T X.ker.root Y.ker.root X.S.c₀ ht hXr hYr dr i x
  | inr i =>
    obtain ⟨_,_,_,_,hOX,_⟩ := hX.kernels
    obtain ⟨_,_,_,_,hOY,_⟩ := hY.kernels
    have havg : X.ker.avg = Y.ker.avg := by
      have hQ : X.O.avg = Y.O.avg := by rw [hOX.step.2.2.1,hOY.step.2.2.1,hg]
      simp only [StepOn.ker, StepData.cutO, StepOps.cut, StepOps.fold, hT, hT', hQ]
    simp only [StepOn.rowK, Sum.elim_inr, havg, sub_self, abs_zero]
    positivity

end SigmaModel.WeightFactor
