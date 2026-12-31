module

public import SigmaModel.Proofs.Exp.FarPrediction.LocalSpins
public import SigmaModel.Proofs.Exp.FarPrediction.AffineLinear
public import SigmaModel.Proofs.Exp.FarPrediction.AffinePath

/-! The local affine formula reads only the retained extension (L1378–L1389). -/

public section

namespace SigmaModel.FarPrediction

open ExpCentreMean
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G') (s : StepState n G G')
    (o : G')

theorem fine_parent_agree (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M)
    {x : G} (hx : PlaceWithin X.T (X.M / 8 : ℝ)
      (X.g.blockPlace (X.T'.lift o)) (X.T.sitePlace x)) :
    X.parent (localField X o s.V) x = X.parent s.V x := by
  classical
  have hkeep : keepBlock X o (X.T.blockOf X.g X.T' x) :=
    (hx.trans (site_parent_within hg hc x)).mono (by linarith)
  simp only [StepOn.parent, localField, ite_eq_left hkeep]

private theorem fine_diff_agree (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M) {e : EdgeOf G}
    (he : PlaceWithin X.T (X.M / 10 : ℝ) (X.g.blockPlace (X.T'.lift o))
      (X.T.bondPlace e)) :
    X.T.diff (X.parent (localField X o s.V)) e = X.T.diff (X.parent s.V) e := by
  have hbase := (he.trans (fine_base_within (T := X.T) e).symm).mono
    (show (X.M : ℝ) / 10 + 1 ≤ (X.M : ℝ) / 8 by linarith [Nat.cast_nonneg (α := ℝ) X.g.side])
  have htip := (he.trans (fine_tip_within (T := X.T) e).symm).mono
    (show (X.M : ℝ) / 10 + 1 ≤ (X.M : ℝ) / 8 by linarith [Nat.cast_nonneg (α := ℝ) X.g.side])
  simp only [Periods.diff, fine_parent_agree X s o hg hc hM hbase,
    fine_parent_agree X s o hg hc hM htip]

private theorem coarse_diff_agree (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M) {e : EdgeOf G'}
    (he : PlaceWithin X.T (X.M / 10 : ℝ) (X.g.blockPlace (X.T'.lift o))
      (X.g.coarsePlace (X.T'.lift e.1, e.2))) :
    X.T'.diff (localField X o s.V) e = X.T'.diff s.V e := by
  classical
  have hb : keepBlock X o e.1 :=
    (he.trans (coarse_base_within (T := X.T) (T' := X.T') hg e).symm).mono (by linarith)
  have ht : keepBlock X o (X.T'.tip e) :=
    (he.trans (coarse_tip_within hg hc e).symm).mono (by linarith)
  simp only [Periods.diff, localField, ite_eq_left hb, ite_eq_left ht]

private theorem coarse_root_close (hc : X.T.IsCoarse X.g X.T') {e f : EdgeOf G'}
    (h : X.ker.root' e f ≠ 0) :
    PlaceWithin X.T (cutRange X.M) (X.g.coarsePlace (X.T'.lift e.1, e.2))
      (X.g.coarsePlace (X.T'.lift f.1, f.2)) := by
  classical
  obtain ⟨⟨z, i⟩, hz, hk⟩ := fold_nonzero h
  change (X.T'.proj z, i) = f at hz
  have hs : placeDist (X.g.coarsePlace (X.T'.lift e.1, e.2))
      (X.g.coarsePlace (z, i)) ≤ cutRange X.M := by
    by_contra hn
    exact hk (ite_eq_right hn)
  rw [← hz]
  exact coarse_lift_within hc (PlaceWithin.of_plane hs)

private theorem isoM_close (hc : X.T.IsCoarse X.g X.T') {h : RowOf G ⊕ G'} {r : RowOf G'}
    (hM : X.ker.isoM h r ≠ 0) :
    PlaceWithin X.T (cutRange X.M) (affinePlace X h)
      (X.g.coarsePlace (X.T'.lift r.2.1, r.2.2)) := by
  classical
  obtain ⟨⟨j, z, i⟩, hz, hk⟩ := fold_nonzero hM
  change (j, X.T'.proj z, i) = r at hz
  have hs : placeDist (affinePlace X h) (X.g.coarsePlace (z, i)) ≤ cutRange X.M := by
    cases h <;> by_contra hn <;> exact hk (ite_eq_right hn)
  rw [← hz]
  exact coarse_lift_within hc (PlaceWithin.of_plane hs)

private theorem regional_fine_all (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (hf : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)))
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M)
    (h : RowOf G ⊕ G') (hh : PlaceWithin X.T (X.M / 20 : ℝ)
      (X.g.blockPlace (X.T'.lift o)) (affinePlace X h)) :
    regionalFine X s h = finePath (G' := G') (E := ℝ) X.T X.S.c₀ X.ker.root
      (fun x _ => (X.parent (localField X o s.V) x : Amb n)) h 0 := by
  classical
  have hside : (0 : ℝ) ≤ X.g.side := Nat.cast_nonneg _
  cases h with
  | inr Y => simp [regionalFine, finePath]
  | inl r =>
    rcases r with ⟨i, e⟩
    have he : PlaceWithin X.T (X.M / 20 : ℝ) (X.g.blockPlace (X.T'.lift o)) (X.T.bondPlace e) := hh
    by_cases hi : i = 0
    · simp only [regionalFine, hi, ite_true, finePath, Sum.elim_inl, rowPath, diffPath]
      have hd := fine_diff_agree X s o hg hc hM (he.mono (by linarith))
      simp only [Periods.diff] at hd ⊢
      rw [hd]
    · simp only [regionalFine, hi, ite_false, finePath, Sum.elim_inl, rowPath, act, diffPath]
      have hnear (f : EdgeOf G) (hn : X.ker.root e f ≠ 0) :
          PlaceWithin X.T (X.M / 10 : ℝ) (X.g.blockPlace (X.T'.lift o)) (X.T.bondPlace f) :=
        (he.trans (fineRoot_within X hn)).mono (by linarith [cutRange_le X])
      have hmem (f : EdgeOf G) (hn : X.ker.root e f ≠ 0) : f ∈ X.edges s.B := by
        have hrow : PlaceWithin X.T (X.M / 4 : ℝ)
            (X.g.blockPlace (X.T'.lift o)) (affinePlace X (Sum.inl (i,f))) :=
          (hnear f hn).mono (by linarith)
        have hh' := row_of_close X s o hg hc hB hf (by linarith) (by linarith) hrow
        simpa using (Finset.mem_filter.mp hh').1
      rw [tsum_eq_sum (s := X.edges s.B)]
      · apply Finset.sum_congr rfl
        intro f hf'
        by_cases hn : X.ker.root e f = 0
        · simp [hn]
        · have hd := fine_diff_agree X s o hg hc hM (hnear f hn)
          simp only [Periods.diff] at hd ⊢
          rw [hd]
      · intro f hfn
        have hn : X.ker.root e f = 0 := by by_contra hh'; exact hfn (hmem f hh')
        simp [hn]

private theorem regional_coarse_all (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M)
    (r : RowOf G') (hr : PlaceWithin X.T (X.M / 16 : ℝ)
      (X.g.blockPlace (X.T'.lift o)) (X.g.coarsePlace (X.T'.lift r.2.1,r.2.2))) :
    regionalCoarse X s r = rowPath (E := ℝ) X.T' X.S.c₀ X.ker.root'
      (fun Y _ => (localField X o (F := Sph n) s.V Y : Amb n)) r 0 := by
  classical
  by_cases hi : r.1 = 0
  · simp only [regionalCoarse, hi, ite_true, rowPath, diffPath]
    have hd := coarse_diff_agree X s o hg hc hM (hr.mono (by linarith))
    simp only [Periods.diff] at hd ⊢
    rw [hd]
  · simp only [regionalCoarse, hi, ite_false, rowPath, act, diffPath]
    have hnear (f : EdgeOf G') (hn : X.ker.root' r.2 f ≠ 0) :
        PlaceWithin X.T (X.M / 10 : ℝ) (X.g.blockPlace (X.T'.lift o))
          (X.g.coarsePlace (X.T'.lift f.1,f.2)) :=
      (hr.trans (coarse_root_close X hc hn)).mono (by linarith [cutRange_le X])
    rw [tsum_eq_sum (s := X.T'.bondsIn s.B)]
    · apply Finset.sum_congr rfl
      intro f hf'
      by_cases hn : X.ker.root' r.2 f = 0
      · simp [hn]
      · have hd := coarse_diff_agree X s o hg hc hM (hnear f hn)
        simp only [Periods.diff] at hd ⊢
        rw [hd]
    · intro f hfn
      have hn : X.ker.root' r.2 f = 0 := by
        by_contra hh'
        exact hfn (coarse_edge_of_close X s o hg hc hB (by linarith)
          ((hnear f hh').mono (by linarith)))
      simp [hn]

theorem local_affine {Ag : ℕ → ℝ} (hg : X.g.IsRegular Ag) (hc : X.T.IsCoarse X.g X.T')
    (ha : X.O.avg = X.g.avg) (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (hf : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)))
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M)
    {h : RowOf G ⊕ G'} (hh : h ∈ X.rows s.B s.m)
    (hnear : PlaceWithin X.T (X.M / 20 : ℝ) (X.g.blockPlace (X.T'.lift o))
      (affinePlace X h)) :
    X.affine s h = affinePath (E := ℝ) X.T X.T' X.S.c₀ X.ker
      (fun x _ => (X.parent (localField X o s.V) x : Amb n))
      (fun Y _ => (localField X o (F := Sph n) s.V Y : Amb n)) h 0 := by
  classical
  rw [affine_linear X s hg hc hh
    (fixed_row_zero X s o hg.lawful hc ha hf hM (hnear.mono (by linarith))),
    regional_fine_all X s o hg.lawful hc hB hf hM h hnear, affinePath]
  congr 1
  let R : Finset (RowOf G') := Finset.univ ×ˢ X.T'.bondsIn s.B
  have hclose (r : RowOf G') (hr : X.ker.isoM h r ≠ 0) :
      PlaceWithin X.T (X.M / 16 : ℝ) (X.g.blockPlace (X.T'.lift o))
        (X.g.coarsePlace (X.T'.lift r.2.1,r.2.2)) :=
    (hnear.trans (isoM_close X hc hr)).mono (by linarith [cutRange_le X])
  rw [act, tsum_eq_sum (s := R)]
  · rw [Finset.sum_product, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_attach (X.T'.bondsIn s.B)
      (fun y => X.ker.isoM h (i,y) • rowPath (E := ℝ) X.T' X.S.c₀ X.ker.root'
        (fun Y _ => (localField X o (F := Sph n) s.V Y : Amb n)) (i,y) 0)]
    apply Finset.sum_congr rfl
    intro f _
    by_cases hn : X.ker.isoM h (i,f) = 0
    · simp [hn]
    · rw [regional_coarse_all X s o hg.lawful hc hB hM _ (hclose _ hn)]
  · intro r hr
    have hn : X.ker.isoM h r = 0 := by
      by_contra hn
      apply hr
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, coarse_edge_of_close X s o hg.lawful hc hB
        (by linarith) ((hclose r hn).mono (by linarith))⟩
    simp [hn]

theorem local_signed_row (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (ha : X.O.avg = X.g.avg) (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (hf : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)))
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M)
    (hroot : ObsFold.AbsBound X.ker.root)
    {E : Type*} (w : G → E → Amb n) (z : E) {B : ℝ}
    (hw : ∀ y, ‖w y z‖ ≤ B) {h : RowOf G ⊕ G'}
    (hn : PlaceWithin X.T (X.M / 20 : ℝ) (X.g.blockPlace (X.T'.lift o))
      (affinePlace X h)) :
    signedPath X.T X.S.c₀ X.ker w h z =
      ∑ y ∈ X.free s.B s.m, X.rowK h y • w y z := by
  classical
  have he : signedPath X.T X.S.c₀ X.ker w h z = act X.rowK (fun y => w y z) h := by
    cases h with
    | inl r =>
      simp only [signedPath, Sum.elim_inl]
      have hrow := act_row X.T X.S.c₀ hroot (fun y => w y z) hw r
      change rowPath X.T X.S.c₀ X.ker.root w r z =
        act (rowKer X.T.step X.S.c₀ X.ker.root) (fun y => w y z) r
      rw [hrow]
      rfl
    | inr Y =>
      simp only [signedPath, Sum.elim_inr, act, StepOn.rowK, neg_smul, tsum_neg]
  rw [he, act, tsum_eq_sum (s := X.free s.B s.m)]
  intro y hy
  have hz : X.rowK h y = 0 := by
    by_contra hne
    have hnear := hn.trans (rowK_within X hg hc ha hne)
    have hnear' : PlaceWithin X.T (X.M / 2 : ℝ)
        (X.g.blockPlace (X.T'.lift o)) (X.T.sitePlace y) :=
      hnear.mono (by linarith [range_le X, cutRange_le X])
    exact hy (free_of_close X s o hg hc hB hf (by linarith) hnear')
  simp [hz]

theorem mu_local_formula (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M) {x : G}
    (hx : x ∈ X.free s.B s.m) (ho : X.T.blockOf X.g X.T' x = o) :
    let p := X.parent (localField X o s.V)
    X.mu s x = -tang (p x : Amb n) (∑ y ∈ X.free s.B s.m, X.covK s.B s.m x y •
      tang (p y : Amb n) (∑ h ∈ X.rows s.B s.m, X.rowK h y • X.affine s h)) := by
  classical
  let p := X.parent (localField X o s.V)
  change X.mu s x = -tang (p x : Amb n) (∑ y ∈ X.free s.B s.m, X.covK s.B s.m x y •
      tang (p y : Amb n) (∑ h ∈ X.rows s.B s.m, X.rowK h y • X.affine s h))
  have hclose := site_parent_within hg hc x
  rw [ho] at hclose
  have hpx : p x = X.parent s.V x := fine_parent_agree X s o hg hc hM
    (hclose.symm.mono (by linarith))
  simp only [StepOn.mu, hx, dite_true, tangentMean, StepOn.matD, StepOn.matC, hpx]
  congr 2
  rw [← Finset.sum_attach (X.free s.B s.m) (fun y => X.covK s.B s.m x y •
    tang (p y : Amb n) (∑ h ∈ X.rows s.B s.m, X.rowK h y • X.affine s h))]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hC : X.covK s.B s.m x y = 0
  · simp [hC]
  · have hy := hclose.symm.trans (cov_within X s hC)
    have hpy : p y = X.parent s.V y := fine_parent_agree X s o hg hc hM
      (hy.mono (by linarith [range_le X]))
    rw [hpy]
    congr 2
    exact Finset.sum_attach (X.rows s.B s.m) (fun h => X.rowK h y • X.affine s h)

end SigmaModel.FarPrediction

