module

public import SigmaModel.Proofs.Exp.FarPrediction.RowBudgets
public import SigmaModel.Proofs.Exp.FarPrediction.CutGeometry
import SigmaModel.Proofs.Obs.TorusStep.Distance

/-! The three truncated operators in the linear comparison of `FarPrediction` (L1378–L1393). -/

public section

namespace SigmaModel.FarPrediction

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (T : Periods G) (T' : Periods G') (g : StepGrid) (O : StepOps Lattice Lattice)

structure StepRowBudgets (B : ℝ) (A : StepOps G G') : Prop where
  root : RowBudget A.root B
  root' : RowBudget A.root' B
  isoM : RowBudget A.isoM B

structure StepRowErrors (B : ℝ) (A D : StepOps G G') : Prop where
  root : RowBudget (fun x y => A.root x y - D.root x y) B
  root' : RowBudget (fun x y => A.root' x y - D.root' x y) B
  isoM : RowBudget (fun x y => A.isoM x y - D.isoM x y) B

private theorem root_tail {c B s : ℝ} (hg : g.IsLawful) (hc : 0 < c) (hs : 0 ≤ s)
    (hb : O.IsBounded g c B) :
    let A := O.fold T T'
    let D := (O.cut g s).fold T T'
    RowBudget A.root B ∧ RowBudget D.root B ∧
      RowBudget (fun x y => A.root x y - D.root x y)
        (B * Real.exp (-c * (s / g.side - 1))) := by
  classical
  have hside : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  have htail (e f : EdgeOf Lattice) (h : ¬ placeDist (edgePlace e) (edgePlace f) ≤ s) :
      s / g.side - 1 ≤ euclNorm (e.1 - f.1) := by
    have hd := root_place_bound e f
    have hle := div_le_self hs hside
    linarith
  have h := cut_rowBudget (fun e : EdgeOf G => (T.lift e.1, e.2))
    (fun e : EdgeOf Lattice => (T.proj e.1,e.2)) (A := O.root)
    (s := s / g.side - 1) hc
    (d := fun e f => euclNorm (e.1 - f.1)) (fun _ _ => ObsTorus.euclNorm_nonneg _)
    (by simpa only [Real.norm_eq_abs] using hb.root.1)
    (fun e f => placeDist (edgePlace e) (edgePlace f) ≤ s) htail
  exact h

private theorem coarse_root_tail {c B s : ℝ} (hg : g.IsLawful) (hc : 0 < c)
    (hb : O.IsBounded g c B) :
    let A := O.fold T T'
    let D := (O.cut g s).fold T T'
    RowBudget A.root' B ∧ RowBudget D.root' B ∧
      RowBudget (fun x y => A.root' x y - D.root' x y)
        (B * Real.exp (-c * (s / g.side - 1))) := by
  classical
  have hside : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  have htail (e f : EdgeOf Lattice) (h : ¬ placeDist (g.coarsePlace e) (g.coarsePlace f) ≤ s) :
      s / g.side - 1 ≤ euclNorm (e.1 - f.1) := by
    have hd := coarse_root_place_bound hg e f
    have hle : s / g.side ≤ euclNorm (e.1 - f.1) + 1 := by
      apply (div_le_iff₀ hside).mpr
      linarith
    linarith
  have h := cut_rowBudget (fun e : EdgeOf G' => (T'.lift e.1, e.2))
    (fun e : EdgeOf Lattice => (T'.proj e.1,e.2)) (A := O.root')
    (s := s / g.side - 1) hc
    (d := fun e f => euclNorm (e.1 - f.1)) (fun _ _ => ObsTorus.euclNorm_nonneg _)
    (by simpa only [Real.norm_eq_abs] using hb.root'.1)
    (fun e f => placeDist (g.coarsePlace e) (g.coarsePlace f) ≤ s) htail
  exact h

private theorem fine_M_tail {c B s : ℝ} (hg : g.IsLawful) (hc : 0 < c) (hB : 0 ≤ B)
    (hb : O.IsBounded g c B) :
    let A := O.fold T T'
    let D := (O.cut g s).fold T T'
    RowBudget (fun x y => A.isoM (Sum.inl x) y) B ∧
      RowBudget (fun x y => D.isoM (Sum.inl x) y) B ∧
      RowBudget (fun x y => A.isoM (Sum.inl x) y - D.isoM (Sum.inl x) y)
        (B * Real.exp (-c * (s / g.side - 1))) := by
  classical
  have hside : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  have hside₁ : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  let t (x y : RowOf Lattice) := g.centreDist (rowSite x) (rowSite y) / g.side
  let M (x y : RowOf Lattice) := O.isoM (Sum.inl x) y
  have hrow (x : RowOf Lattice) : Summable (fun y => Real.exp (c * t x y) * |M x y|) ∧
      (∑' y, Real.exp (c * t x y) * |M x y|) ≤ B := by
    have h := hb.isoM_fine.1 x
    simp only [Real.norm_eq_abs] at h
    exact ⟨h.1, h.2.trans (div_le_self hB hside₁)⟩
  have htail (e f : RowOf Lattice) (h : ¬ placeDist (edgePlace e.2) (g.coarsePlace f.2) ≤ s) :
      s / g.side - 1 ≤ t e f := by
    have h' := isoM_fine_place_bound hg e.2 f.2
    have hle : s / g.side ≤ g.centreDist (rowSite e) (rowSite f) / g.side + 1 := by
      rw [← div_self hside.ne', ← add_div]
      apply div_le_div_of_nonneg_right _ hside.le
      unfold rowSite
      linarith
    dsimp [t]
    linarith
  have h := cut_rowBudget (fun r : RowOf G => (r.1,T.lift r.2.1,r.2.2))
    (fun r : RowOf Lattice => (r.1,T'.proj r.2.1,r.2.2)) (A := M)
    (d := t) (s := s / g.side - 1) hc
    (fun _ _ => div_nonneg (Real.sqrt_nonneg _) hside.le) hrow
    (fun e f => placeDist (edgePlace e.2) (g.coarsePlace f.2) ≤ s) htail
  exact h

private theorem coarse_M_tail {c B s : ℝ} (hg : g.IsLawful) (hc : 0 < c)
    (hb : O.IsBounded g c B) :
    let A := O.fold T T'
    let D := (O.cut g s).fold T T'
    RowBudget (fun x y => A.isoM (Sum.inr x) y) B ∧
      RowBudget (fun x y => D.isoM (Sum.inr x) y) B ∧
      RowBudget (fun x y => A.isoM (Sum.inr x) y - D.isoM (Sum.inr x) y)
        (B * Real.exp (-c * (s / g.side - 1))) := by
  classical
  have hside : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  have htail (Y : Lattice) (f : RowOf Lattice)
      (h : ¬ placeDist (g.blockPlace Y) (g.coarsePlace f.2) ≤ s) :
      s / g.side - 1 ≤ euclNorm (Y - rowSite f) := by
    have h' := isoM_coarse_place_bound hg Y f.2
    have hle : s / g.side ≤ euclNorm (Y - rowSite f) + 1 := by
      apply (div_le_iff₀ hside).mpr
      unfold rowSite
      linarith
    linarith
  have h := cut_rowBudget T'.lift (fun r : RowOf Lattice => (r.1,T'.proj r.2.1,r.2.2))
    (A := fun Y r => O.isoM (Sum.inr Y) r) (s := s / g.side - 1) hc
    (d := fun Y r => euclNorm (Y - rowSite r)) (fun _ _ => ObsTorus.euclNorm_nonneg _)
    (by simpa only [Real.norm_eq_abs] using hb.isoM_coarse.1)
    (fun Y f => placeDist (g.blockPlace Y) (g.coarsePlace f.2) ≤ s) htail
  exact h

theorem step_cut_budgets {c B s : ℝ} (hg : g.IsLawful) (hc : 0 < c) (hB : 0 ≤ B)
    (hs : 0 ≤ s) (hb : O.IsBounded g c B) :
    StepRowBudgets B (O.fold T T') ∧ StepRowBudgets B ((O.cut g s).fold T T') ∧
      StepRowErrors (B * Real.exp (-c * (s / g.side - 1)))
        (O.fold T T') ((O.cut g s).fold T T') := by
  obtain ⟨h₁, h₂, h₃⟩ := root_tail T T' g O hg hc hs hb
  obtain ⟨h₁', h₂', h₃'⟩ := coarse_root_tail T T' g O hg hc hb
  obtain ⟨hM₁, hM₂, hM₃⟩ := fine_M_tail T T' g O hg hc hB hb
  obtain ⟨hN₁, hN₂, hN₃⟩ := coarse_M_tail T T' g O hg hc hb
  refine ⟨⟨h₁,h₁',?_⟩, ⟨h₂,h₂',?_⟩, ⟨h₃,h₃',?_⟩⟩
  · intro x
    cases x with
    | inl x => exact hM₁ x
    | inr x => exact hN₁ x
  · intro x
    cases x with
    | inl x => exact hM₂ x
    | inr x => exact hN₂ x
  · intro x
    cases x with
    | inl x => exact hM₃ x
    | inr x => exact hN₃ x

end SigmaModel.FarPrediction
