module

public import SigmaModel.Proofs.Exp.FarResidual.Tails
import SigmaModel.Proofs.Exp.FarResidual.TailGeometry
import SigmaModel.Proofs.Obs.TorusStep.Distance

/-!
# Exponential row errors caused by truncation (FarResidual, L1378–L1389)
-/

public section

namespace SigmaModel.FarResidual

/-- Absolute row summability and its uniform budget. -/
@[expose] def RowBudget {I J : Type} (F : I → J → ℝ) (B : ℝ) : Prop :=
  ∀ i, Summable (fun j => |F i j|) ∧ (∑' j, |F i j|) ≤ B

/-- Both actual kernels and their truncation errors have summable rows. -/
structure CutBudget {I J : Type} (F K : I → J → ℝ) (B E : ℝ) : Prop where
  full : RowBudget F B
  cut : RowBudget K B
  error : RowBudget (fun i j => F i j - K i j) E

theorem CutBudget.weaken {I J : Type} {F K : I → J → ℝ} {B B' ε : ℝ}
    (h : CutBudget F K B ε) (hle : B ≤ B') : CutBudget F K B' ε :=
  ⟨fun i => ⟨(h.full i).1, (h.full i).2.trans hle⟩,
    fun i => ⟨(h.cut i).1, (h.cut i).2.trans hle⟩, h.error⟩

private theorem cutBudget_fold {I J I' J' : Type} (l : I' → I) (p : J → J')
    (F d cut : I → J → ℝ) {a B R s : ℝ} (ha : 0 ≤ a)
    (hd : ∀ i j, 0 ≤ d i j)
    (hF : ∀ i, Summable (fun j => Real.exp (a * d i j) * |F i j|) ∧
      (∑' j, Real.exp (a * d i j) * |F i j|) ≤ B)
    (hcut : ∀ i j, s < cut i j → R < d i j) :
    CutBudget (foldKernel l p F)
      (foldKernel l p (fun i j => if cut i j ≤ s then F i j else 0))
      B (Real.exp (-a * R) * B) := by
  classical
  have h (i : I) : Summable (fun j => |F i j|) ∧ (∑' j, |F i j|) ≤ B := by
    have he (j : J) : |F i j| ≤ Real.exp (a * d i j) * |F i j| :=
      le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (mul_nonneg ha (hd i j)))
    have hs := (hF i).1.of_nonneg_of_le (fun _ => abs_nonneg _) he
    exact ⟨hs, (hs.tsum_le_tsum he (hF i).1).trans (hF i).2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact ⟨(fold_row_bound p (h (l i)).1).1,
      (fold_row_bound p (h (l i)).1).2.trans (h (l i)).2⟩
  · intro i
    let f := fun j => if cut (l i) j ≤ s then F (l i) j else 0
    have he (j : J) : |f j| ≤ |F (l i) j| := by dsimp [f]; split_ifs <;> simp
    have hf := (h (l i)).1.of_nonneg_of_le (fun _ => abs_nonneg _) he
    exact ⟨(fold_row_bound p hf).1,
      (fold_row_bound p hf).2.trans ((hf.tsum_le_tsum he (h (l i)).1).trans (h (l i)).2)⟩
  · intro i
    exact folded_cut_error p ha (d (l i)) (cut (l i)) (F (l i)) (hd (l i))
      (hF (l i)).1 (hF (l i)).2 (hcut (l i))

open scoped Matrix

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

theorem step_cut_budgets {O : StepOps Lattice Lattice} {g : StepGrid}
    (T : Periods G) (T' : Periods G') {c B s : ℝ}
    (hg : g.IsLawful) (hc : 0 < c) (hB : 0 ≤ B) (hs : 0 ≤ s) (hO : O.IsBounded g c B) :
    let full := O.fold T T'
    let cut := (O.cut g s).fold T T'
    let ε := Real.exp (-c * (s / g.side - 2)) * B
    CutBudget full.root cut.root B ε ∧
      CutBudget full.root' cut.root' B ε ∧ CutBudget full.isoM cut.isoM B ε := by
  classical
  have hside : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  have hpos : (0 : ℝ) < g.side := by linarith
  have hratio : s / g.side ≤ s := div_le_self hs hside
  let l (e : EdgeOf G) := (T.lift e.1, e.2)
  let p (e : EdgeOf Lattice) := (T.proj e.1, e.2)
  let l' (e : EdgeOf G') := (T'.lift e.1,e.2)
  let p' (e : EdgeOf Lattice) := (T'.proj e.1,e.2)
  refine ⟨?_, ?_, ?_⟩
  · apply cutBudget_fold l p O.root
      (fun e f => euclNorm (e.1 - f.1)) (fun e f => placeDist (edgePlace e) (edgePlace f))
      hc.le (fun _ _ => ObsTorus.euclNorm_nonneg _)
    · simpa only [Real.norm_eq_abs] using hO.root.1
    · intro i j hj
      linarith [root_distance i j]
  · apply cutBudget_fold l' p' O.root'
      (fun e f => euclNorm (e.1 - f.1))
      (fun e f => placeDist (g.coarsePlace e) (g.coarsePlace f))
      hc.le (fun _ _ => ObsTorus.euclNorm_nonneg _)
    · simpa only [Real.norm_eq_abs] using hO.root'.1
    · intro i j hj
      have hh : s / (g.side : ℝ) < euclNorm (i.1 - j.1) + 1 :=
        (div_lt_iff₀ hpos).mpr (by
          rw [mul_comm]
          exact hj.trans_le (coarse_root_distance hg i j))
      linarith
  · let lift : RowOf G ⊕ G' → RowOf Lattice ⊕ Lattice := Sum.map (Prod.map id l) T'.lift
    let proj : RowOf Lattice → RowOf G' := Prod.map id p'
    let d (h : RowOf Lattice ⊕ Lattice) (r : RowOf Lattice) :=
      Sum.elim (fun h => g.centreDist h.2.1 r.2.1 / g.side)
        (fun Y => euclNorm (Y - r.2.1)) h
    let cut (h : RowOf Lattice ⊕ Lattice) (r : RowOf Lattice) :=
      placeDist (Sum.elim (fun h => edgePlace h.2) g.blockPlace h) (g.coarsePlace r.2)
    change CutBudget (foldKernel lift proj O.isoM)
      (foldKernel lift proj (fun i j => if cut i j ≤ s then O.isoM i j else 0)) _ _
    apply cutBudget_fold lift proj O.isoM d cut hc.le
    · intro i j
      cases i <;> simp [d, StepGrid.centreDist, ObsTorus.euclNorm_nonneg, div_nonneg]
    · intro i
      cases i with
      | inl r =>
        have h := hO.isoM_fine.1 r
        simp only [Real.norm_eq_abs] at h
        exact ⟨h.1, h.2.trans (div_le_self hB hside)⟩
      | inr Y => simpa only [Real.norm_eq_abs, d, Sum.elim_inr, rowSite] using hO.isoM_coarse.1 Y
    · intro i j hj
      cases i with
      | inl r =>
        change s < placeDist (edgePlace r.2) (g.coarsePlace j.2) at hj
        have h := hj.trans_le (fine_M_distance hg r.2 j.2)
        change s / (g.side : ℝ) - 2 < g.centreDist r.2.1 j.2.1 / g.side
        have hh : s / (g.side : ℝ) <
            g.centreDist r.2.1 j.2.1 / g.side + ((g.side : ℝ) + 1) / 2 / g.side := by
          rw [← add_div]
          exact div_lt_div_of_pos_right h hpos
        have hsmall : ((g.side : ℝ) + 1) / 2 / g.side ≤ 1 := by
          rw [div_le_iff₀ hpos]
          linarith
        linarith
      | inr Y =>
        change s < placeDist (g.blockPlace Y) (g.coarsePlace j.2) at hj
        have h : s / (g.side : ℝ) < euclNorm (Y - j.2.1) + 1 / 2 :=
          (div_lt_iff₀ hpos).mpr (by
            rw [mul_comm]
            exact hj.trans_le (coarse_M_distance hg Y j.2))
        change s / (g.side : ℝ) - 2 < euclNorm (Y - j.2.1)
        linarith

end SigmaModel.FarResidual
