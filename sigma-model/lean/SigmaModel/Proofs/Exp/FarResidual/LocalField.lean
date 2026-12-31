module

public import SigmaModel.Proofs.Exp.FarResidual.LinearAffine
public import SigmaModel.Proofs.Exp.FarResidual.LocalChords
import SigmaModel.Proofs.Exp.CentreMean.Geometry
import SigmaModel.Proofs.Exp.CentreMean.Jets

/-!
# Finite field of relative spins for FarResidual (L1386–L1395)

Only spins read by the local stencil are needed. Subtract the reference spin on that
finite set and put zero elsewhere before evaluating the linear predictor.
-/

public section

namespace SigmaModel.FarResidual

open ExpCentreMean

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G')

open Classical in
/-- Output blocks containing every spin read by the far row and its covariance windows. -/
@[expose] noncomputable def readSet (o : G') : Finset G' :=
  (wide X.g X.T' X.M 1 {o}).filter fun Y =>
    X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (X.g.blockPlace (X.T'.lift Y)) ≤
      (X.M : ℝ) / 6

open Classical in
@[expose] noncomputable def relativeField (o : G') (V : Config G' n) (Y : G') : Amb n :=
  if Y ∈ readSet X o then (V Y : Amb n) - V o else 0

theorem mem_readSet (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') {o Y : G'}
    (h : X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (X.g.blockPlace (X.T'.lift Y)) ≤
      (X.M : ℝ) / 6) : Y ∈ readSet X o := by
  classical
  exact Finset.mem_filter.mpr
    ⟨mem_wide hg hc (h.trans (by linarith [Nat.cast_nonneg (α := ℝ) X.M])), h⟩

theorem parent_mem_readSet (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {o : G'} {x : G} (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M)
    (h : X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (X.T.sitePlace x) ≤ (X.M : ℝ) / 8) :
    X.T.blockOf X.g X.T' x ∈ readSet X o := by
  apply mem_readSet X hg hc
  exact (place_triangle X.T _ (X.T.sitePlace x) _).trans
    (by linarith [site_parent_place hg hc x, Nat.cast_nonneg (α := ℝ) X.g.side])

theorem fine_parents_read (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {o : G'} {e : EdgeOf G} (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M)
    (h : X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (X.T.bondPlace e) ≤
      (X.M : ℝ) / 10 + cutRange X.M) :
    X.T.blockOf X.g X.T' e.1 ∈ readSet X o ∧
      X.T.blockOf X.g X.T' (X.T.tip e) ∈ readSet X o := by
  have hb := bond_base_le X.T e
  have ht := bond_tip_le X.T e
  have hcut := cutRange_le X
  have hs : (0 : ℝ) ≤ X.g.side := Nat.cast_nonneg _
  exact ⟨parent_mem_readSet X hg hc hM
    ((place_triangle X.T _ (X.T.bondPlace e) _).trans (by linarith)),
    parent_mem_readSet X hg hc hM
      ((place_triangle X.T _ (X.T.bondPlace e) _).trans (by linarith))⟩

theorem coarse_ends_read (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {o : G'} {e : EdgeOf G'} (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M)
    (h : X.T.placeDist (X.g.blockPlace (X.T'.lift o))
      (X.g.coarsePlace (X.T'.lift e.1,e.2)) ≤ (X.M : ℝ) / 10 + 2 * cutRange X.M) :
    e.1 ∈ readSet X o ∧ X.T'.tip e ∈ readSet X o := by
  have hb := coarse_base_le hg X.T X.T' e
  have ht := coarse_tip_le hg hc e
  have hcut := cutRange_le X
  have hs : (0 : ℝ) ≤ X.g.side := Nat.cast_nonneg _
  exact ⟨mem_readSet X hg hc ((place_triangle X.T _ (X.g.coarsePlace (X.T'.lift e.1,e.2)) _).trans
    (by linarith)),
    mem_readSet X hg hc ((place_triangle X.T _ (X.g.coarsePlace (X.T'.lift e.1,e.2)) _).trans
      (by linarith))⟩

theorem relativeField_diff {o : G'} {V : Config G' n} {Y Z : G'}
    (hY : Y ∈ readSet X o) (hZ : Z ∈ readSet X o) :
    relativeField X o V Y - relativeField X o V Z = (V Y : Amb n) - V Z := by
  classical
  simp only [relativeField, hY, hZ, ite_true]
  abel

private theorem fine_local_eq (s : StepState n G G') (hg : X.g.IsLawful)
    (hc : X.T.IsCoarse X.g X.T') (o : G') (V : Config G' n)
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M) {h : RowOf G ⊕ G'}
    (hh : X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (row_location X h) ≤ X.M / 10) :
    fineLinear X s (relativeField X o V) h = fineLinear X s (fun Y => (V Y : Amb n)) h := by
  classical
  cases h with
  | inr Y => rfl
  | inl r =>
    rcases r with ⟨i,e⟩
    change X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (X.T.bondPlace e) ≤ _ at hh
    have hd (f : EdgeOf G) (hf : X.T.placeDist (X.g.blockPlace (X.T'.lift o))
        (X.T.bondPlace f) ≤ (X.M : ℝ) / 10 + cutRange X.M) :
        vectorDiff X.T (parentField X (relativeField X o V)) f =
          vectorDiff X.T (parentField X (fun Y => (V Y : Amb n))) f := by
      obtain ⟨hbase, htip⟩ := fine_parents_read X hg hc hM hf
      simpa only [vectorDiff, parentField] using relativeField_diff X (V := V) htip hbase
    simp only [fineLinear]
    split_ifs
    · rw [hd e (hh.trans (by linarith [Nat.cast_nonneg (α := ℝ) (cutRange X.M)]))]
    · apply Finset.sum_congr rfl
      intro f _
      by_cases hf : X.ker.root e f = 0
      · simp [hf]
      · rw [hd f ((place_triangle X.T _ (X.T.bondPlace e) _).trans
          (add_le_add hh (root_place_bound X hf)))]

private theorem coarse_local_eq (s : StepState n G G') (hg : X.g.IsLawful)
    (hc : X.T.IsCoarse X.g X.T') (o : G') (V : Config G' n)
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M) (r : RowOf G')
    (hr : X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (coarse_location X r.2) ≤
      (X.M : ℝ) / 10 + cutRange X.M) :
    coarseLinear X s (relativeField X o V) r = coarseLinear X s (fun Y => (V Y : Amb n)) r := by
  classical
  have hd (f : EdgeOf G') (hf : X.T.placeDist (X.g.blockPlace (X.T'.lift o))
      (coarse_location X f) ≤ (X.M : ℝ) / 10 + 2 * cutRange X.M) :
      vectorDiff X.T' (relativeField X o V) f =
        vectorDiff X.T' (fun Y => (V Y : Amb n)) f := by
    have hf' : X.T.placeDist (X.g.blockPlace (X.T'.lift o))
        (X.g.coarsePlace (X.T'.lift f.1,f.2)) ≤ (X.M : ℝ) / 10 + 2 * cutRange X.M := by
      simpa only [coarse_location] using hf
    obtain ⟨hbase, htip⟩ := coarse_ends_read X hg hc hM hf'
    simpa only [vectorDiff] using relativeField_diff X (V := V) htip hbase
  simp only [coarseLinear]
  split_ifs
  · rw [hd r.2 (hr.trans (by linarith [Nat.cast_nonneg (α := ℝ) (cutRange X.M)]))]
  · apply Finset.sum_congr rfl
    intro f _
    by_cases hf : X.ker.root' r.2 f = 0
    · simp [hf]
    · rw [hd f ((place_triangle X.T _ (coarse_location X r.2) _).trans
        (by linarith [coarseRoot_place_bound X hc hf]))]

private theorem fixed_row_zero (s : StepState n G G') (hg : X.g.IsLawful)
    (hc : X.T.IsCoarse X.g X.T') (havg : X.O.avg = X.g.avg) (o : G')
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M)
    (hfar : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o))) {h : RowOf G ⊕ G'}
    (hh : X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (row_location X h) ≤ X.M / 10)
    (x : G) (hx : x ∈ X.fixed s.B s.m) : X.rowK h x = 0 := by
  by_contra hne
  have hd := (place_triangle X.T _ (row_location X h) (X.T.sitePlace x)).trans
    (add_le_add hh (rowK_place_bound X hg hc havg hne))
  exact fixed_not_local X s o hfar (hd.trans
    (by linarith [cutRange_le X, Nat.cast_nonneg (α := ℝ) X.g.side])) hx

private theorem coarse_sum_local_eq (s : StepState n G G') (hg : X.g.IsLawful)
    (hc : X.T.IsCoarse X.g X.T') (o : G') (V : Config G' n)
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M) {h : RowOf G ⊕ G'}
    (hh : X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (row_location X h) ≤ X.M / 10) :
    (∑ r : Fin 2 × X.T'.bondsIn s.B, X.ker.isoM h (r.1,r.2) •
      coarseLinear X s (relativeField X o V) (r.1,r.2)) =
    ∑ r : Fin 2 × X.T'.bondsIn s.B, X.ker.isoM h (r.1,r.2) •
      coarseLinear X s (fun Y => (V Y : Amb n)) (r.1,r.2) := by
  classical
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : X.ker.isoM h (r.1,r.2) = 0
  · simp [hr]
  · rw [coarse_local_eq X s hg hc o V hM (r.1,r.2)
      ((place_triangle X.T _ (row_location X h) _).trans
        (add_le_add hh (isoM_place_bound X hc hr)))]

theorem affine_local_eq (s : StepState n G G') {Ag : ℕ → ℝ} (hg : X.g.IsRegular Ag)
    (hc : X.T.IsCoarse X.g X.T') (havg : X.O.avg = X.g.avg) (o : G')
    (V : Config G' n) (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M)
    (hfar : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o))) {h : RowOf G ⊕ G'}
    (hh : X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (row_location X h) ≤ X.M / 10)
    (hrow : h ∈ X.rows s.B s.m) :
    X.affine {s with V := V} h = affineLinear X s (relativeField X o V) h := by
  rw [affineLinear_eq X s hg hc hrow (fixed_row_zero X s hg.lawful hc havg o hM hfar hh) V]
  simp only [affineLinear, fine_local_eq X s hg.lawful hc o V hM hh,
    coarse_sum_local_eq X s hg.lawful hc o V hM hh]

end SigmaModel.FarResidual
