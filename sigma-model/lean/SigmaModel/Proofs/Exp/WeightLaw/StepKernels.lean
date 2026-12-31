module

public import SigmaModel.Proofs.Exp.WeightLaw.KernelDifference
public import SigmaModel.Statements.Exp.WeightContinuity
public import SigmaModel.Statements.Count.Families

/-! # Folded sampling kernels at nearby steps (L7073–L7085). -/

public section

namespace SigmaModel.WeightLaw

private theorem weighted_row_abs {X Y : Type*} {K : X → Y → ℝ} {d : X → Y → ℝ}
    {a r c : ℝ} (ha : 0 ≤ a) (hd : ∀ x y, 0 ≤ d x y)
    (h : KernelLe d a K r c) (x : X) :
    Summable (fun y => ‖K x y‖) ∧ (∑' y, ‖K x y‖) ≤ r := by
  have hr := h.1 x
  have hle (y : Y) : ‖K x y‖ ≤ Real.exp (a * d x y) * ‖K x y‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg ha (hd x y)))
  have hs := hr.1.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  exact ⟨hs, (hs.tsum_le_tsum hle hr.1).trans hr.2⟩

/-- Fold and cut two nearby kernel entries with a common geometric restriction. -/
theorem weighted_fold_cut_difference {X Y X' Y' : Type*}
    (lift : X' → X) (proj : Y → Y') (A B : X → Y → ℝ)
    (P : X → Y → Prop) [∀ i j, Decidable (P i j)] (x : X') (y : Y')
    {d₁ d₂ d₃ : X → Y → ℝ} {a c b₁ b₂ t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h₁ : ∀ i j, 0 ≤ d₁ i j) (h₂ : ∀ i j, 0 ≤ d₂ i j) (h₃ : ∀ i j, 0 ≤ d₃ i j)
    (hA : KernelLe d₁ c A b₁ b₁) (hB : KernelLe d₂ c B b₂ b₂)
    (hAB : KernelLe d₃ a (fun x y => A x y - B x y) t t) :
    ‖foldKernel lift proj (fun i j => if P i j then A i j else 0) x y -
      foldKernel lift proj (fun i j => if P i j then B i j else 0) x y‖ ≤ t := by
  have hA' := (weighted_row_abs hc h₁ hA (lift x)).1
  have hB' := (weighted_row_abs hc h₂ hB (lift x)).1
  have hAB' := (weighted_row_abs ha h₃ hAB (lift x)).2
  have hcut (F : Y → ℝ) (hF : Summable (fun j => ‖F j‖)) :
      Summable (fun j => ‖if P (lift x) j then F j else 0‖) :=
    hF.of_nonneg_of_le (fun _ => norm_nonneg _) fun j => by split <;> simp
  exact fold_difference_le lift proj _ _ x y (hcut _ hA') (hcut _ hB')
    (restricted_difference_le (P (lift x)) _ _ hA' hB' hAB')

/-- Entry differences of the folded, truncated fine roots in nearby data. -/
theorem fine_root_difference {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (T : Periods G) (T' : Periods G') (g : StepGrid) (s : ℝ)
    (O U : StepOps Lattice Lattice) {β β' : EdgeCoef}
    (hO : O.root = edgeKer β) (hU : U.root = edgeKer β')
    {a c B B' t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hA : KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1-f.1)) c O.root B B)
    (hB : KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1-f.1)) c U.root B' B')
    (hAB : β.DistLe β' a t) (e f : EdgeOf G) :
    ‖((O.cut g s).fold T T').root e f - ((U.cut g s).fold T T').root e f‖ ≤ t := by
  classical
  have h := edgeKer_kernelLe hAB
  rw [← hO, ← hU] at h
  exact weighted_fold_cut_difference (fun e => (T.lift e.1, e.2))
    (fun f => (T.proj f.1, f.2)) O.root U.root
    (fun e f => placeDist (edgePlace e) (edgePlace f) ≤ s) e f ha hc
    (fun _ _ => euclNorm_nonneg _) (fun _ _ => euclNorm_nonneg _)
    (fun _ _ => euclNorm_nonneg _) hA hB h

/-- Entry differences of the folded, truncated coarse roots in nearby data. -/
theorem coarse_root_difference {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (T : Periods G) (T' : Periods G') (g : StepGrid) (s : ℝ)
    (O U : StepOps Lattice Lattice) {β β' : EdgeCoef}
    (hO : O.root' = edgeKer β) (hU : U.root' = edgeKer β')
    {a c B B' t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hA : KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1-f.1)) c O.root' B B)
    (hB : KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1-f.1)) c U.root' B' B')
    (hAB : β.DistLe β' a t) (e f : EdgeOf G') :
    ‖((O.cut g s).fold T T').root' e f - ((U.cut g s).fold T T').root' e f‖ ≤ t := by
  classical
  have h := edgeKer_kernelLe hAB
  rw [← hO, ← hU] at h
  exact weighted_fold_cut_difference (fun e => (T'.lift e.1, e.2))
    (fun f => (T'.proj f.1, f.2)) O.root' U.root'
    (fun e f => placeDist (g.coarsePlace e) (g.coarsePlace f) ≤ s) e f ha hc
    (fun _ _ => euclNorm_nonneg _) (fun _ _ => euclNorm_nonneg _)
    (fun _ _ => euclNorm_nonneg _) hA hB h

/-- Entry differences of the truncated fine-to-coarse isometry. -/
theorem isoM_difference {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (T : Periods G) (T' : Periods G') (g : StepGrid) (s : ℝ)
    (O U : StepOps Lattice Lattice) {a c B B' t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hA : O.IsBounded g c B) (hB : U.IsBounded g c B') (hAB : O.DistLe U g a t)
    (ρ : RowOf G ⊕ G') (r : RowOf G') :
    ‖((O.cut g s).fold T T').isoM ρ r - ((U.cut g s).fold T T').isoM ρ r‖ ≤ t := by
  classical
  let le (e : EdgeOf G) : EdgeOf Lattice := (T.lift e.1,e.2)
  let lr (ρ : RowOf G ⊕ G') : RowOf Lattice ⊕ Lattice :=
    Sum.map (Prod.map id le) T'.lift ρ
  let pe (e : EdgeOf Lattice) : EdgeOf G' := (T'.proj e.1,e.2)
  let pr (r : RowOf Lattice) : RowOf G' := Prod.map id pe r
  let P (ρ : RowOf Lattice ⊕ Lattice) (r : RowOf Lattice) : Prop :=
    placeDist (Sum.elim (fun ρ => edgePlace ρ.2) g.blockPlace ρ) (g.coarsePlace r.2) ≤ s
  let A := fun ρ r => if P ρ r then O.isoM ρ r else 0
  let A' := fun ρ r => if P ρ r then U.isoM ρ r else 0
  have hd₁ (ρ : RowOf Lattice) (r : RowOf Lattice) :
      0 ≤ g.centreDist (rowSite ρ) (rowSite r) / g.side :=
    div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  have hd₂ (Y : Lattice) (r : RowOf Lattice) :
      0 ≤ euclNorm (Y - rowSite r) := euclNorm_nonneg _
  have hd₃ (ρ : RowOf Lattice ⊕ Lattice) (r : RowOf Lattice) :
      0 ≤ Sum.elim (fun ρ => g.centreDist (rowSite ρ) (rowSite r))
        (fun Y => euclNorm (Y - rowSite r)) ρ := by
    cases ρ
    · exact Real.sqrt_nonneg _
    · exact euclNorm_nonneg _
  have hsum₁ : Summable (fun q => ‖O.isoM (lr ρ) q‖) := by
    cases ρ with
    | inl i =>
      exact (weighted_row_abs hc hd₁ hA.isoM_fine (Prod.map id le i)).1
    | inr i =>
      exact (weighted_row_abs hc hd₂ hA.isoM_coarse (T'.lift i)).1
  have hsum₂ : Summable (fun q => ‖U.isoM (lr ρ) q‖) := by
    cases ρ with
    | inl i =>
      exact (weighted_row_abs hc hd₁ hB.isoM_fine (Prod.map id le i)).1
    | inr i =>
      exact (weighted_row_abs hc hd₂ hB.isoM_coarse (T'.lift i)).1
  have hsum₃ := (weighted_row_abs ha hd₃ hAB.isoM (lr ρ)).2
  have hcut (F : RowOf Lattice → ℝ) (hF : Summable (fun j => ‖F j‖)) :
      Summable (fun j => ‖if P (lr ρ) j then F j else 0‖) :=
    hF.of_nonneg_of_le (fun _ => norm_nonneg _) fun j => by split <;> simp
  change ‖foldKernel lr pr A ρ r - foldKernel lr pr A' ρ r‖ ≤ t
  exact fold_difference_le lr pr A A' ρ r (hcut _ hsum₁) (hcut _ hsum₂)
    (restricted_difference_le (P (lr ρ)) _ _ hsum₁ hsum₂ hsum₃)

end SigmaModel.WeightLaw

