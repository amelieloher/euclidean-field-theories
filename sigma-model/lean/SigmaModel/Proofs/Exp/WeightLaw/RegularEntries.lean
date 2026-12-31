module

public import SigmaModel.Proofs.Exp.WeightLaw.FoldedEntries
public import SigmaModel.Proofs.Exp.WeightLaw.RegionalEnergy
public import SigmaModel.Proofs.Obs.TorusStep.Ingredients

/-! # Uniform entry budgets for regular regional steps (L7073–L7092). -/

public section

namespace SigmaModel.WeightLaw

open ObsTorus

/-- All sampling and energy entries are uniformly bounded at a given regular grid. -/
theorem regular_regional_entries (g : StepGrid) (hg : g.IsLawful) (Cl : StepClass)
    (hCl : Cl.IsValid) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {n L k : ℕ} {σ : ℕ → ℕ → ℝ} {U W Kc P H : ℝ}
      {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G']
      (X : StepOn 𝕜 n G G'), X.g = g →
      X.toStepData.IsRegular Cl n L σ U W Kc P H k → RegionalEntries X K := by
  obtain ⟨A,B,hA,hB,havg⟩ := avg_abs_lawful hg
  let K := 1+√Cl.c₀+4*Cl.B+A+max (Cl.B/g.side) Cl.B
  have hM : 0 ≤ max (Cl.B/g.side) Cl.B := hCl.B_pos.le.trans (le_max_right _ _)
  have hK : 1 ≤ K := by dsimp [K]; linarith [Real.sqrt_nonneg Cl.c₀,hCl.B_pos.le]
  have hKB : Cl.B ≤ K := by dsimp [K]; linarith [Real.sqrt_nonneg Cl.c₀,hCl.B_pos.le]
  have hKR : √Cl.c₀ ≤ K := by dsimp [K]; linarith [Real.sqrt_nonneg Cl.c₀,hCl.B_pos.le]
  have hK4 : 4*Cl.B ≤ K := by dsimp [K]; linarith [Real.sqrt_nonneg Cl.c₀]
  have hKA : A ≤ K := by dsimp [K]; linarith [Real.sqrt_nonneg Cl.c₀,hCl.B_pos.le]
  have hKM : max (Cl.B/g.side) Cl.B ≤ K := by
    dsimp [K]; linarith [Real.sqrt_nonneg Cl.c₀,hCl.B_pos.le]
  refine ⟨K,hK,?_⟩
  intro n L k σ U W Kc P H 𝕜 _ G G' _ _ X he hR
  obtain ⟨ε,κ,C,hS,hO,_⟩ := hR.kernels
  have hc : X.S.c₀ = Cl.c₀ := by rw [hS]; rfl
  have hO' : X.O.IsBounded g Cl.c Cl.B := he ▸ hO.bounded
  have h := folded_step_entries X.T X.T' g (cutRange X.M) X.O Cl.c Cl.B hCl.c_pos.le hO'
  have hroot (e f : EdgeOf G) : ‖X.ker.root e f‖ ≤ Cl.B := by
    simpa only [StepOn.ker,StepData.cutO,he] using h.1 e f
  have hroot' (e f : EdgeOf G') : ‖X.ker.root' e f‖ ≤ Cl.B := by
    simpa only [StepOn.ker,StepData.cutO,he] using h.2.1 e f
  have hM' (r : RowOf G ⊕ G') (s : RowOf G') : ‖X.ker.isoM r s‖ ≤ K := by
    simpa only [StepOn.ker,StepData.cutO,he] using (h.2.2 r s).trans hKM
  have hN (r : RowOf G' ⊕ G') (s : RowOf G') : ‖X.ker.isoN r s‖ ≤ K := by
    classical
    let le' : EdgeOf G' → EdgeOf Lattice := fun e => (X.T'.lift e.1,e.2)
    let pe' : EdgeOf Lattice → EdgeOf G' := fun e => (X.T'.proj e.1,e.2)
    have h := folded_cut_entry (Sum.map (Prod.map id le') X.T'.lift) (Prod.map id pe')
      X.O.isoN
      (fun h r => placeDist (Sum.elim (fun h => g.coarsePlace h.2) g.plaquettePlace h)
        (g.coarsePlace r.2) ≤ cutRange X.M) r s _ Cl.c Cl.B Cl.B hCl.c_pos.le
      (fun _ _ => euclNorm_nonneg _) hO'.isoN
    have h' : ‖((X.O.cut g (cutRange X.M)).fold X.T X.T').isoN r s‖ ≤ Cl.B := h
    simpa only [StepOn.ker,StepData.cutO,he] using h'.trans hKB
  have hAvg (y : G') (x : G) : ‖X.ker.avg y x‖ ≤ A := by
    classical
    have heq : X.O.avg = g.avg := hO.step.2.2.1.trans (congrArg StepGrid.avg he)
    have h := folded_cut_entry X.T'.lift X.T.proj g.avg
      (fun _ _ => True) y x (fun _ _ => 0) 0 A B le_rfl (fun _ _ => le_rfl) havg
    simpa [StepOn.ker,StepData.cutO,StepOps.cut,StepOps.fold,heq] using h
  refine ⟨hK,by rw [hc]; exact hKR,fun e f => (hroot e f).trans hKB,
    fun e f => (hroot' e f).trans hKB,hM',hN,?_⟩
  intro r x
  cases r with
  | inl r =>
    exact (rowKer_entry_bound X.T.step X.S.c₀ Cl.B hCl.B_pos.le X.ker.root hroot r x).trans
      (max_le (hc.symm ▸ hKR) hK4)
  | inr y =>
    simpa [StepOn.rowK] using (hAvg y x).trans hKA

end SigmaModel.WeightLaw
