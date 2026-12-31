module

public import SigmaModel.Statements.Obs.Edges
import SigmaModel.Proofs.Obs.TorusStep.Exact
import SigmaModel.Proofs.Obs.Fold.NormalEquations

/-!
# TorusStep (L782, L946, L1011)

The period group of the coarse lattice acts through the grid matrix on fine indices. The
weighted bounds retain their rates. Changing the reference point from block centre to base
site in the fine part of the isometry costs one side length.
-/

public section

open scoped Matrix

namespace SigmaModel

open ObsTorus ObsFold PeriodQuotient

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

private theorem rooted_invariant {Γ H : Type} [AddGroup Γ]
    (P : PeriodQuotient Γ Lattice H) (s : Γ →+ Lattice)
    (h : ∀ a x, P.shift a x = s a + x) (ε : EdgeCoef) :
    P.edges.Invariant P.edges (edgeKer ε) := by
  intro a e f
  change ε (P.shift a f.1 - P.shift a e.1) e.2 f.2 = _
  simp [h, edgeKer]

private theorem centreDist_nonneg (g : StepGrid) (x Y : Lattice) : 0 ≤ g.centreDist x Y :=
  Real.sqrt_nonneg _

private theorem step_compatibility (T : Periods G) (T' : Periods G') {g : StepGrid}
    (hg : g.IsLawful) (hT : Periods.IsCoarse g T T') {O : StepOps Lattice Lattice}
    {c a B K : ℝ} {C : Lattice → Lattice → ℝ} {ε ε' : EdgeCoef}
    (hc : 0 ≤ c) (ha : 0 ≤ a) (havg : O.avg = g.avg) (hB : O.IsBounded g c B)
    (hInv : O.IsCovariant g) (hS : O.IsStep g C ε ε')
    (hC : KernelLe (fun x y => euclNorm (x - y)) a C K K)
    (hCi : ∀ x y Z, C (x + g.mat *ᵥ Z) (y + g.mat *ᵥ Z) = C x y) :
    StepCompatibility (fineSites T T' hg hT) (coarseSites T') O := by
  let P := fineSites T T' hg hT
  let Q := coarseSites T'
  let s := T'.proj.ker.subtype
  let f := (gridMap g).comp s
  have hf (γ : T'.proj.ker) (x : Lattice) : P.shift γ x = g.mat *ᵥ γ.val + x := rfl
  have hs (γ : T'.proj.ker) (Y : Lattice) : Q.shift γ Y = γ.val + Y := rfl
  have habs {X Y : Type} {A : X → Y → ℝ} {d : X → Y → ℝ} {r b : ℝ}
      (hd : ∀ x y, 0 ≤ d x y) (hb : KernelLe d c A r b) : AbsBound A :=
    AbsBound.of_weighted hc hd hb
  refine
    { cov_abs := hS.1 ▸ AbsBound.of_weighted ha (fun _ _ => euclNorm_nonneg _) hC
      avg_abs := havg ▸ avg_abs_lawful hg
      root_abs := habs (fun _ _ => euclNorm_nonneg _) hB.root
      root'_abs := habs (fun _ _ => euclNorm_nonneg _) hB.root'
      fine_abs := habs (fun _ _ => div_nonneg (centreDist_nonneg _ _ _) (Nat.cast_nonneg _))
        hB.isoM_fine
      coarse_abs := habs (fun _ _ => euclNorm_nonneg _) hB.isoM_coarse
      isoN_abs := habs (fun _ _ => euclNorm_nonneg _) hB.isoN
      grad_inv := grad_invariant P f hf
      grad'_inv := grad_invariant Q s hs
      root_inv := hS.2.2.2.1 ▸ rooted_invariant P f hf ε
      root'_inv := hS.2.2.2.2 ▸ rooted_invariant Q s hs ε'
      cov_inv := ?_
      avg_inv := ?_
      fine_inv := ?_
      isoN_inv := ?_ }
  · intro γ x y
    rw [hS.1, hf, hf, add_comm (g.mat *ᵥ γ.val) x, add_comm (g.mat *ᵥ γ.val) y]
    exact hCi x y γ
  · intro γ Y x
    rw [havg, hs, hf, add_comm γ.val Y, add_comm (g.mat *ᵥ γ.val) x]
    exact avg_translate g γ Y x
  · intro γ ρ r
    rcases ρ with ⟨i, x, j⟩
    change O.isoM (Sum.inl (i, (g.mat *ᵥ γ.val + x, j)))
      (r.1, (γ.val + r.2.1, r.2.2)) = _
    rw [add_comm (g.mat *ᵥ γ.val) x, add_comm γ.val r.2.1]
    exact hInv.isoM_shift γ i x j r
  · intro γ z r
    rcases z with h | Y
    · change O.isoN (Sum.inl (h.1, (γ.val + h.2.1, h.2.2)))
        (r.1, (γ.val + r.2.1, r.2.2)) = _
      rw [add_comm γ.val h.2.1, add_comm γ.val r.2.1]
      exact hInv.isoN_shift γ h r
    · change O.isoN (Sum.inr (γ.val + Y)) (r.1, (γ.val + r.2.1, r.2.2)) = _
      rw [add_comm γ.val Y, add_comm γ.val r.2.1]
      exact hInv.isoN_shift' γ Y r

private theorem bound_add_one {X Y : Type} {d : X → Y → ℝ} {A : X → Y → ℝ}
    {c r b : ℝ} (h : KernelLe d c A r b) :
    KernelLe (fun x y => d x y + 1) c A (Real.exp c * r) (Real.exp c * b) := by
  have he (t : ℝ) : Real.exp (c * (t + 1)) = Real.exp c * Real.exp (c * t) := by
    rw [mul_add, mul_one, Real.exp_add, mul_comm]
  constructor
  · intro x
    simp only [he, mul_assoc]
    exact ⟨(h.1 x).1.mul_left _, by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (h.1 x).2 (Real.exp_pos _).le⟩
  · intro y
    simp only [he, mul_assoc]
    exact ⟨(h.2 y).1.mul_left _, by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (h.2 y).2 (Real.exp_pos _).le⟩

private theorem fine_bound (T : Periods G) (T' : Periods G') {g : StepGrid}
    (hg : g.IsLawful) (hT : Periods.IsCoarse g T T') {O : StepOps Lattice Lattice} {c B : ℝ}
    (hc : 0 ≤ c) (hB : O.IsBounded g c B)
    (hi : (fineSites T T' hg hT).rows.Invariant (coarseSites T').rows
      (fun ρ r => O.isoM (Sum.inl ρ) r)) :
    KernelLe (fun (ρ : RowOf G) (r : RowOf G') =>
        T.dist (rowSite ρ) (T.siteOf g T' (rowSite r) 0) / g.side) c
      (fun ρ r => (O.fold T T').isoM (Sum.inl ρ) r)
      (Real.exp c * (B / g.side)) (Real.exp c * (B * g.side)) := by
  let P := fineSites T T' hg hT
  let Q := coarseSites T'
  let d' (ρ : RowOf G) (r : RowOf G') :=
    T.dist (rowSite ρ) (T.siteOf g T' (rowSite r) 0) / g.side
  let M₁ (ρ : RowOf Lattice) (r : RowOf Lattice) := O.isoM (Sum.inl ρ) r
  change KernelLe d' c (P.rows.fold Q.rows M₁) _ _
  refine P.rows.fold_bound Q.rows (d' := d') hc hi ?_ (bound_add_one hB.isoM_fine)
  intro ρ r
  change T.dist (T.proj (rowSite ρ)) (T.siteOf g T' (T'.proj (rowSite r)) 0) / g.side ≤
    g.centreDist (rowSite ρ) (rowSite r) / g.side + 1
  rw [base_project hT]
  have hs : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  have hd := (dist_sub_le T (rowSite ρ) (g.mat *ᵥ rowSite r)).trans
    (base_displacement hg (rowSite ρ) (rowSite r))
  simpa only [add_div, div_self hs.ne'] using div_le_div_of_nonneg_right hd hs.le

private theorem coarse_bound (T : Periods G) (T' : Periods G') {g : StepGrid}
    (hg : g.IsLawful) (hT : Periods.IsCoarse g T T') {O : StepOps Lattice Lattice} {c B c₀ : ℝ}
    (hc : 0 ≤ c) (hB : O.IsBounded g c B) (hex : O.IsExact unitStep unitStep c₀)
    (hk : StepCompatibility (fineSites T T' hg hT) (coarseSites T') O) :
    KernelLe (fun (Y : G') (r : RowOf G') => T'.dist Y (rowSite r)) c
      (fun Y r => (O.fold T T').isoM (Sum.inr Y) r) B B := by
  let Q := coarseSites T'
  let M₂ (Y : Lattice) (r : RowOf Lattice) := O.isoM (Sum.inr Y) r
  change KernelLe _ c (Q.fold Q.rows M₂) B B
  have hmi : Q.Invariant Q.rows M₂ := by
    have he : M₂ = kerT (rowKer unitStep c₀ O.root') :=
      funext fun Y => funext fun r => hex.isoM_coarse Y r
    rw [he]
    exact (row_invariant Q hk.root'_inv hk.grad'_inv).transpose
  exact Q.fold_bound Q.rows (d' := fun Y r => T'.dist Y (rowSite r)) hc hmi
    (fun Y r => dist_sub_le T' Y (rowSite r)) hB.isoM_coarse

private theorem defect_bound (T : Periods G) (T' : Periods G') {g : StepGrid}
    (hg : g.IsLawful) (hT : Periods.IsCoarse g T T') {O : StepOps Lattice Lattice} {c B : ℝ}
    (hc : 0 ≤ c) (hB : O.IsBounded g c B)
    (hk : StepCompatibility (fineSites T T' hg hT) (coarseSites T') O) :
    KernelLe (fun (h : RowOf G' ⊕ G') (r : RowOf G') =>
      T'.dist (Sum.elim rowSite id h) (rowSite r)) c (O.fold T T').isoN B B := by
  let Q := coarseSites T'
  let d' (h : RowOf G' ⊕ G') (r : RowOf G') := T'.dist (Sum.elim rowSite id h) (rowSite r)
  change KernelLe d' c ((Q.rows.sum Q).fold Q.rows O.isoN) B B
  refine (Q.rows.sum Q).fold_bound Q.rows (d' := d') hc hk.isoN_inv ?_ hB.isoN
  intro h r
  cases h with
  | inl z => exact dist_sub_le T' (rowSite z) (rowSite r)
  | inr Y => exact dist_sub_le T' Y (rowSite r)

private theorem finish_step (T : Periods G) (T' : Periods G') {g : StepGrid}
    (hg : g.IsLawful) (hT : Periods.IsCoarse g T T') (O : StepOps Lattice Lattice)
    {a c c₀ K B : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hex : O.IsExact unitStep unitStep c₀)
    (hB : O.IsBounded g c B) (hC : KernelLe (fun x y => euclNorm (x - y)) a O.cov K K)
    (hk : StepCompatibility (fineSites T T' hg hT) (coarseSites T') O) :
    let U := O.fold T T'
    U.IsExact T.step T'.step c₀ ∧ KernelLe T.dist a U.cov K K ∧
      KernelLe (fun e f : EdgeOf G => T.dist e.1 f.1) c U.root B B ∧
      KernelLe (fun e f : EdgeOf G' => T'.dist e.1 f.1) c U.root' B B ∧
      KernelLe (fun (ρ : RowOf G) (r : RowOf G') =>
          T.dist (rowSite ρ) (T.siteOf g T' (rowSite r) 0) / g.side) c
        (fun ρ r => U.isoM (Sum.inl ρ) r) (Real.exp c * (B / g.side))
          (Real.exp c * (B * g.side)) ∧
      KernelLe (fun (Y : G') (r : RowOf G') => T'.dist Y (rowSite r)) c
        (fun Y r => U.isoM (Sum.inr Y) r) B B ∧
      KernelLe (fun (h : RowOf G' ⊕ G') (r : RowOf G') =>
        T'.dist (Sum.elim rowSite id h) (rowSite r)) c U.isoN B B := by
  let P := fineSites T T' hg hT
  let Q := coarseSites T'
  let U := foldedOps P Q O
  change U.IsExact _ _ _ ∧ _
  refine ⟨exact_fold P Q T T' rfl rfl hex hk,
    P.fold_bound P (d' := T.dist) ha hk.cov_inv (dist_sub_le T) hC,
    P.edges.fold_bound P.edges (d' := fun e f => T.dist e.1 f.1) hc hk.root_inv
      (fun e f => dist_sub_le T e.1 f.1) hB.root,
    Q.edges.fold_bound Q.edges (d' := fun e f => T'.dist e.1 f.1) hc hk.root'_inv
      (fun e f => dist_sub_le T' e.1 f.1) hB.root',
    fine_bound T T' hg hT hc hB hk.fine_inv,
    coarse_bound T T' hg hT hc hB hex hk, defect_bound T T' hg hT hc hB hk⟩

theorem TorusStep.proof : TorusStep.Stmt := by
  intro O g c₀ c B a K G G' _ _ T T' hc ha hg havg hex hB hi hS hT
  obtain ⟨C, ε, ε', hs, hC, hCi⟩ := hS
  exact finish_step T T' hg hT O ha.le hc.le hex hB (hs.1 ▸ hC)
    (step_compatibility T T' hg hT hc.le ha.le havg hB hi hs hC hCi)

end SigmaModel
