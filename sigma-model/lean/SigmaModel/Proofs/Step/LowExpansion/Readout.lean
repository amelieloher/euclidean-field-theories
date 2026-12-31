module

public import SigmaModel.Proofs.Step.LowExpansion.RegionalRow
public import SigmaModel.Proofs.Exp.FarPrediction.LocalAffine

/-! Geometry of the regional affine readout inside a retained block window (L2040–L2048). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical FarPrediction ExpCentreMean ObsFold

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn ℝ n G G') (s : StepState n G G') (o : G') (U : Config G' n)

/-- The explicit coarse place form of Exp/CentreMean/Geometry.lean's
coarseRoot_within, used across module boundaries. -/
theorem coarseRoot_within_explicit (hc : X.T.IsCoarse X.g X.T') {e f : EdgeOf G'}
    (h : X.ker.root' e f ≠ 0) :
    PlaceWithin X.T (cutRange X.M) (X.g.coarsePlace (X.T'.lift e.1,e.2))
      (X.g.coarsePlace (X.T'.lift f.1,f.2)) := by
  classical
  obtain ⟨⟨z,i⟩,hz,hk⟩ := fold_nonzero h
  change (X.T'.proj z,i) = f at hz
  have hs : placeDist (X.g.coarsePlace (X.T'.lift e.1,e.2))
      (X.g.coarsePlace (z,i)) ≤ cutRange X.M := by
    by_contra hn
    exact hk (ite_eq_right hn)
  rw [← hz]
  exact coarse_lift_within hc (PlaceWithin.of_plane hs)

/-- The explicit coarse place form of Exp/CentreMean/Geometry.lean's isoM_within. -/
theorem isoM_within_explicit (hc : X.T.IsCoarse X.g X.T')
    {h : RowOf G ⊕ G'} {r : RowOf G'} (hM : X.ker.isoM h r ≠ 0) :
    PlaceWithin X.T (cutRange X.M) (affinePlace X h)
      (X.g.coarsePlace (X.T'.lift r.2.1,r.2.2)) := by
  classical
  obtain ⟨⟨j,z,i⟩,hz,hk⟩ := fold_nonzero hM
  change (j,X.T'.proj z,i) = r at hz
  have hs : placeDist (affinePlace X h) (X.g.coarsePlace (z,i)) ≤ cutRange X.M := by
    cases h <;> by_contra hn <;> exact hk (ite_eq_right hn)
  rw [← hz]
  exact coarse_lift_within hc (PlaceWithin.of_plane hs)

/-- Data for a readout well inside an unmarked window: the external configuration agrees on
the widened set, and all rows use the same cut kernels. -/
structure ReadoutContext : Prop where
  lawful : X.g.IsLawful
  coarse : X.T.IsCoarse X.g X.T'
  avg : X.O.avg = X.g.avg
  scale : 1000 * ((X.g.side : ℝ)+2) ≤ X.M
  far : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o))
  region : wide X.g X.T' X.M 1 {o} ⊆ s.B
  agree : ∀ Y ∈ wide X.g X.T' X.M 1 {o}, U Y = s.V Y
  root : AbsBound X.ker.root
  root' : AbsBound X.ker.root'

namespace ReadoutContext

variable {X s o U} (D : ReadoutContext X s o U)

local notation "centre" => X.g.blockPlace (X.T'.lift o)

include D in
theorem block_agree {Y : G'}
    (h : PlaceWithin X.T (X.M / 2 : ℝ) centre (X.g.blockPlace (X.T'.lift Y))) :
    U Y = s.V Y := by
  apply D.agree
  exact mem_wide_of_centres D.lawful D.coarse (h.mono
    (by linarith [Nat.cast_nonneg (α := ℝ) X.M]))

include D in
theorem parent_agree {y : G}
    (h : PlaceWithin X.T (X.M / 4 : ℝ) centre (X.T.sitePlace y)) :
    X.parent U y = X.parent s.V y := by
  apply D.block_agree
  exact (h.trans (site_parent_within D.lawful D.coarse y)).mono (by linarith [D.scale])

include D in
theorem fine_diff_agree {e : EdgeOf G}
    (h : PlaceWithin X.T (X.M / 8 : ℝ) centre (X.T.bondPlace e)) :
    (X.parent U (X.T.tip e) : Amb n) - X.parent U e.1 =
      X.T.diff (X.parent s.V) e := by
  have hb := (h.trans (fine_base_within (T := X.T) e).symm).mono
    (show (X.M : ℝ) / 8 + 1 ≤ X.M / 4 by linarith [D.scale,Nat.cast_nonneg (α := ℝ) X.g.side])
  have ht := (h.trans (fine_tip_within (T := X.T) e).symm).mono
    (show (X.M : ℝ) / 8 + 1 ≤ X.M / 4 by linarith [D.scale,Nat.cast_nonneg (α := ℝ) X.g.side])
  simp [Periods.diff, D.parent_agree hb, D.parent_agree ht]

include D in
theorem coarse_diff_agree {e : EdgeOf G'}
    (h : PlaceWithin X.T (X.M / 8 : ℝ) centre (X.g.coarsePlace (X.T'.lift e.1,e.2))) :
    (U (X.T'.tip e) : Amb n) - U e.1 = X.T'.diff s.V e := by
  have hb := (h.trans (coarse_base_within (T := X.T) (T' := X.T') (g := X.g) D.lawful e).symm).mono
    (show (X.M : ℝ) / 8 + X.g.side ≤ X.M / 2 by linarith [D.scale])
  have ht := (h.trans (coarse_tip_within (T := X.T) (T' := X.T')
      (g := X.g) D.lawful D.coarse e).symm).mono
    (show (X.M : ℝ) / 8 + X.g.side ≤ X.M / 2 by linarith [D.scale])
  simp [Periods.diff, D.block_agree hb, D.block_agree ht]

include D in
theorem fine_selected {e : EdgeOf G}
    (h : PlaceWithin X.T (X.M / 8 : ℝ) centre (X.T.bondPlace e)) : e ∈ X.edges s.B := by
  have h' : PlaceWithin X.T (X.M / 4 : ℝ) centre (affinePlace X (.inl (0,e))) :=
    h.mono (by linarith [Nat.cast_nonneg (α := ℝ) X.M])
  have hr := row_of_close X s o D.lawful D.coarse D.region D.far
    (by linarith [D.scale]) (by linarith [D.scale,Nat.cast_nonneg (α := ℝ) X.g.side]) h'
  simpa using (Finset.mem_filter.mp hr).1

include D in
theorem regional_fine (r : RowOf G)
    (hr : PlaceWithin X.T (X.M / 20 : ℝ) centre (X.T.bondPlace r.2)) :
    act (rowKer X.T.step X.S.c₀ X.ker.root) (fun y => (X.parent U y : Amb n)) r =
      regionalFine X s (.inl r) := by
  change _ = if r.1 = 0 then √X.S.c₀ • X.T.diff (X.parent s.V) r.2 else
    ∑ f ∈ X.edges s.B, X.ker.root r.2 f • X.T.diff (X.parent s.V) f
  apply regional_row_at _ _ _ D.root _ _ _ _ (fun _ => by simp)
    (D.fine_diff_agree (hr.mono (by linarith [Nat.cast_nonneg (α := ℝ) X.M])))
  intro f hf
  have hnear := (hr.trans (fineRoot_within X hf)).mono
    (show (X.M : ℝ)/20 + cutRange X.M ≤ X.M/8 by linarith [cutRange_le X])
  exact ⟨D.fine_selected hnear, D.fine_diff_agree hnear⟩

include D in
theorem regional_coarse (r : RowOf G')
    (hr : PlaceWithin X.T (X.M / 16 : ℝ) centre
      (X.g.coarsePlace (X.T'.lift r.2.1,r.2.2))) :
    act (rowKer X.T'.step X.S.c₀ X.ker.root') (fun y => (U y : Amb n)) r =
      regionalCoarse X s r := by
  unfold regionalCoarse
  apply regional_row_at _ _ _ D.root' _ _ _ _ (fun _ => by simp)
    (D.coarse_diff_agree (hr.mono (by linarith [Nat.cast_nonneg (α := ℝ) X.M])))
  intro f hf
  have hf' := coarseRoot_within_explicit X D.coarse hf
  have hnear := (hr.trans hf').mono
    (show (X.M : ℝ)/16 + cutRange X.M ≤ X.M/8 by linarith [cutRange_le X])
  exact ⟨coarse_edge_of_close X s o D.lawful D.coarse D.region
    (by linarith [D.scale]) (hnear.mono (show (X.M : ℝ)/8 ≤ 3*X.M/4 by
      linarith [Nat.cast_nonneg (α := ℝ) X.M])),
    D.coarse_diff_agree hnear⟩

include D in
theorem regional_affine {A : ℕ → ℝ} (hg : X.g.IsRegular A) {h : RowOf G ⊕ G'}
    (hh : PlaceWithin X.T (X.M/20 : ℝ) centre (affinePlace X h)) :
    X.affine s h = h.elim
      (act (rowKer X.T.step X.S.c₀ X.ker.root) (fun y => (X.parent U y : Amb n)))
      (fun _ => 0) -
      act X.ker.isoM (act (rowKer X.T'.step X.S.c₀ X.ker.root') (fun Y => (U Y : Amb n))) h := by
  classical
  have hrow := row_of_close X s o D.lawful D.coarse D.region D.far
    (by linarith [D.scale]) (by linarith [D.scale,Nat.cast_nonneg (α := ℝ) X.g.side])
    (hh.mono (by linarith [Nat.cast_nonneg (α := ℝ) X.M]))
  rw [affine_linear X s hg D.coarse hrow
    (fixed_row_zero X s o D.lawful D.coarse D.avg D.far D.scale
      (hh.mono (by linarith [Nat.cast_nonneg (α := ℝ) X.M])))]
  congr 1
  · cases h with
    | inl r => exact (D.regional_fine r hh).symm
    | inr Y => rfl
  · let S := (Finset.univ : Finset (Fin 2)) ×ˢ X.T'.bondsIn s.B
    have he := regional_kernel_at X.ker.isoM h S
      (act (rowKer X.T'.step X.S.c₀ X.ker.root') (fun Y => (U Y : Amb n)))
      (regionalCoarse X s) (fun (r : RowOf G') hr => by
        have hx := isoM_within_explicit X D.coarse (h := h) (r := r) hr
        have ht := (hh.trans hx).mono
          (show (X.M:ℝ)/20 + cutRange X.M ≤ X.M/16 by linarith [cutRange_le X])
        have hm := coarse_edge_of_close X s o D.lawful D.coarse D.region
          (by linarith [D.scale]) (ht.mono (show (X.M : ℝ)/16 ≤ 3*X.M/4 by
            linarith [Nat.cast_nonneg (α := ℝ) X.M]))
        exact ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,hm⟩,D.regional_coarse r ht⟩)
    rw [he]
    rw [show S = Finset.univ ×ˢ X.T'.bondsIn s.B from rfl, Finset.sum_product,
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_attach (X.T'.bondsIn s.B)
      (fun f => X.ker.isoM h (i,f) • regionalCoarse X s (i,f))

end ReadoutContext

end SigmaModel.LowExpansionAux
