module

public import SigmaModel.Proofs.Obs.TorusStep.Ingredients
public import SigmaModel.Defs.Exp.Step

/-! # MarkedJet: absolute kernel bounds for the local energies (L1566–L1576) -/

public section

namespace SigmaModel.MarkedJets

open ObsTorus ObsTorus.PeriodQuotient

private theorem unweight_dom {I J : Type} {A B d : I → J → ℝ} {a r c : ℝ}
    (ha : 0 ≤ a) (hd : ∀ i j, 0 ≤ d i j) (hB : KernelLe d a B r c)
    (hAB : ∀ i j, ‖A i j‖ ≤ ‖B i j‖) :
    KernelLe (fun _ _ => 0) 0 A r c := by
  have hle (i : I) (j : J) : ‖A i j‖ ≤ Real.exp (a * d i j) * ‖B i j‖ :=
    (hAB i j).trans
      (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg ha (hd i j))))
  simp only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul]
  constructor
  · intro i
    have hs := (hB.1 i).1.of_nonneg_of_le (fun _ => norm_nonneg _) (hle i)
    exact ⟨hs, (hs.tsum_le_tsum (hle i) (hB.1 i).1).trans (hB.1 i).2⟩
  · intro j
    have hs := (hB.2 j).1.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hle i j)
    exact ⟨hs, (hs.tsum_le_tsum (fun i => hle i j) (hB.2 j).1).trans (hB.2 j).2⟩

/-- Folding a pointwise truncation is dominated by folding the absolute kernel. -/
theorem folded_cut_budget {Γ I J I' J' : Type} [AddGroup Γ]
    (P : PeriodQuotient Γ I I') (Q : PeriodQuotient Γ J J')
    {A B d : I → J → ℝ} {a r c : ℝ} (ha : 0 ≤ a) (hd : ∀ i j, 0 ≤ d i j)
    (hB : KernelLe d a B r c) (hi : P.Invariant Q B)
    (hAB : ∀ i j, ‖A i j‖ ≤ ‖B i j‖) :
    KernelLe (fun _ _ => 0) 0 (P.fold Q A) r c := by
  let F := fun i j => ‖B i j‖
  have hF : KernelLe (fun _ _ => 0) 0 F r c :=
    unweight_dom ha hd hB (fun i j => by simp [F])
  have hFi : P.Invariant Q F := fun γ i j => congrArg norm (hi γ i j)
  have hfold := P.fold_bound Q (d' := fun _ _ => 0) le_rfl hFi (fun _ _ => le_rfl) hF
  apply unweight_dom le_rfl (fun _ _ => le_rfl) hfold
  intro i j
  have hrow : Summable (fun y : J => ‖B (P.lift i) y‖) := by
    simpa [F] using (hF.1 (P.lift i)).1
  have hdom : Summable (fun y : J => ‖A (P.lift i) y‖) :=
    hrow.of_nonneg_of_le (fun _ => norm_nonneg _) (hAB _)
  change ‖∑' y : {y : J // Q.proj y = j}, A (P.lift i) y‖ ≤
    ‖∑' y : {y : J // Q.proj y = j}, F (P.lift i) y‖
  rw [Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
  exact (norm_tsum_le_tsum_norm (hdom.subtype _)).trans
    ((hdom.subtype _).tsum_le_tsum (fun y => hAB _ y) (hrow.subtype _))

open scoped Matrix

private theorem root_invariant {Γ H : Type} [AddGroup Γ]
    (P : PeriodQuotient Γ Lattice H) (v : Γ →+ Lattice)
    (h : ∀ γ x, P.shift γ x = v γ + x) (ε : EdgeCoef) :
    P.edges.Invariant P.edges (edgeKer ε) := by
  intro γ e f
  change ε (P.shift γ f.1 - P.shift γ e.1) e.2 f.2 = _
  simp [h, edgeKer]

private theorem root_cut_norm (O : StepOps Lattice Lattice)
    (g : StepGrid) (s : ℝ) (e f : EdgeOf Lattice) :
    ‖(O.cut g s).root e f‖ ≤ ‖O.root e f‖ := by
  simp only [StepOps.cut]
  split_ifs <;> simp

private theorem root'_cut_norm (O : StepOps Lattice Lattice)
    (g : StepGrid) (s : ℝ) (e f : EdgeOf Lattice) :
    ‖(O.cut g s).root' e f‖ ≤ ‖O.root' e f‖ := by
  simp only [StepOps.cut]
  split_ifs <;> simp

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G]
    [AddCommGroup G'] (X : StepOn 𝕜 n G G')

/-- The midpoint truncation and folding preserve the absolute row and column budgets. -/
theorem root_budgets (hg : X.g.IsLawful) (hT : X.T.IsCoarse X.g X.T')
    {c B : ℝ} (hc : 0 ≤ c) (hB : X.O.IsBounded X.g c B)
    {C : Lattice → Lattice → ℝ} {ε ε' : EdgeCoef} (hS : X.O.IsStep X.g C ε ε') :
    KernelLe (fun _ _ => 0) 0 X.ker.root B B ∧
      KernelLe (fun _ _ => 0) 0 X.ker.root' B B := by
  let P := fineSites X.T X.T' hg hT
  let Q := coarseSites X.T'
  let v := (gridMap X.g).comp X.T'.proj.ker.subtype
  have hp : P.edges.Invariant P.edges X.O.root := by
    rw [hS.2.2.2.1]
    exact root_invariant P v (fun _ _ => rfl) ε
  have hq : Q.edges.Invariant Q.edges X.O.root' := by
    rw [hS.2.2.2.2]
    exact root_invariant Q X.T'.proj.ker.subtype (fun _ _ => rfl) ε'
  exact ⟨folded_cut_budget P.edges P.edges hc (fun _ _ => euclNorm_nonneg _) hB.root hp
      (root_cut_norm X.O X.g (cutRange X.M)),
    folded_cut_budget Q.edges Q.edges hc (fun _ _ => euclNorm_nonneg _) hB.root' hq
      (root'_cut_norm X.O X.g (cutRange X.M))⟩

theorem isoM_budgets (hg : X.g.IsLawful) (hT : X.T.IsCoarse X.g X.T')
    {c B c₀ : ℝ} (hc : 0 ≤ c) (hB : X.O.IsBounded X.g c B)
    (hInv : X.O.IsCovariant X.g) (hex : X.O.IsExact unitStep unitStep c₀)
    {C : Lattice → Lattice → ℝ} {ε ε' : EdgeCoef} (hS : X.O.IsStep X.g C ε ε') :
    KernelLe (fun _ _ => 0) 0 (fun ρ r => X.ker.isoM (.inl ρ) r)
      (B / X.g.side) (B * X.g.side) ∧
      KernelLe (fun _ _ => 0) 0 (fun Y r => X.ker.isoM (.inr Y) r) B B := by
  let P := fineSites X.T X.T' hg hT
  let Q := coarseSites X.T'
  have hf : P.rows.Invariant Q.rows (fun ρ r => X.O.isoM (.inl ρ) r) := by
    intro γ ρ r
    rcases ρ with ⟨i, x, j⟩
    change X.O.isoM (Sum.inl (i, (X.g.mat *ᵥ γ.val + x, j)))
      (r.1, (γ.val + r.2.1, r.2.2)) = _
    rw [add_comm (X.g.mat *ᵥ γ.val) x, add_comm γ.val r.2.1]
    exact hInv.isoM_shift γ i x j r
  have hq : Q.edges.Invariant Q.edges X.O.root' := by
    rw [hS.2.2.2.2]
    exact root_invariant Q X.T'.proj.ker.subtype (fun _ _ => rfl) ε'
  have hcoarse : Q.Invariant Q.rows (fun Y r => X.O.isoM (.inr Y) r) := by
    have he : (fun Y r => X.O.isoM (.inr Y) r) = kerT (rowKer unitStep c₀ X.O.root') :=
      funext fun Y => funext fun r => hex.isoM_coarse Y r
    rw [he]
    exact (row_invariant Q hq (grad_invariant Q X.T'.proj.ker.subtype (fun _ _ => rfl))).transpose
  constructor
  · change KernelLe _ 0 (P.rows.fold Q.rows
      (fun ρ r => X.cutO.isoM (.inl ρ) r)) _ _
    refine folded_cut_budget P.rows Q.rows hc
      (fun _ _ => div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) hB.isoM_fine hf ?_
    intro ρ r
    simp only [StepData.cutO, StepOps.cut]
    split_ifs <;> simp
  · change KernelLe _ 0 (Q.fold Q.rows (fun Y r => X.cutO.isoM (.inr Y) r)) _ _
    refine folded_cut_budget Q Q.rows hc (fun _ _ => euclNorm_nonneg _) hB.isoM_coarse hcoarse ?_
    intro Y r
    simp only [StepData.cutO, StepOps.cut]
    split_ifs <;> simp

theorem isoN_budget {c B : ℝ} (hc : 0 ≤ c) (hB : X.O.IsBounded X.g c B)
    (hInv : X.O.IsCovariant X.g) : KernelLe (fun _ _ => 0) 0 X.ker.isoN B B := by
  let Q := coarseSites X.T'
  have hi : (Q.rows.sum Q).Invariant Q.rows X.O.isoN := by
    intro γ z r
    rcases z with h | Y
    · change X.O.isoN (Sum.inl (h.1, (γ.val + h.2.1, h.2.2)))
        (r.1, (γ.val + r.2.1, r.2.2)) = _
      rw [add_comm γ.val h.2.1, add_comm γ.val r.2.1]
      exact hInv.isoN_shift γ h r
    · change X.O.isoN (Sum.inr (γ.val + Y)) (r.1, (γ.val + r.2.1, r.2.2)) = _
      rw [add_comm γ.val Y, add_comm γ.val r.2.1]
      exact hInv.isoN_shift' γ Y r
  change KernelLe _ 0 ((Q.rows.sum Q).fold Q.rows X.cutO.isoN) _ _
  refine folded_cut_budget (Q.rows.sum Q) Q.rows hc (fun _ _ => euclNorm_nonneg _) hB.isoN hi ?_
  intro h r
  simp only [StepData.cutO, StepOps.cut]
  split_ifs <;> simp

end SigmaModel.MarkedJets

