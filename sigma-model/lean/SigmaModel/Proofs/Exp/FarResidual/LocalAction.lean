module

public import SigmaModel.Proofs.Exp.FarResidual.CutActions
public import SigmaModel.Proofs.Exp.FarResidual.LocalField
import SigmaModel.Proofs.Exp.CentreMean.Geometry

/-!
# Localized cut actions (FarResidual, L1378–L1389)

All cut stencils near the specified row are retained in the region and on the free set.
-/

public section

namespace SigmaModel.FarResidual

open ExpCentreMean

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (s : StepState n G G')
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem fine_retained (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (o : G')
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M)
    (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (hfar : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o))) {f : EdgeOf G}
    (hf : X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (X.T.bondPlace f) ≤
      X.M / 10 + cutRange X.M) :
    f ∈ X.edges s.B ∧ f.1 ∈ X.free s.B s.m ∧ X.T.tip f ∈ X.free s.B s.m := by
  classical
  have hcut := cutRange_le X
  have hside : (0 : ℝ) ≤ X.g.side := Nat.cast_nonneg _
  have hx : f.1 ∈ X.free s.B s.m := free_of_local X hg hc s o hB hfar
    ((place_triangle X.T _ (X.T.bondPlace f) _).trans
      (by linarith [bond_base_le X.T f])) (by linarith)
  have hy : X.T.tip f ∈ X.free s.B s.m := free_of_local X hg hc s o hB hfar
    ((place_triangle X.T _ (X.T.bondPlace f) _).trans
      (by linarith [bond_tip_le X.T f])) (by linarith)
  exact ⟨by simp [StepOn.edges, Periods.bondsIn, (Finset.mem_filter.mp hx).1,
    (Finset.mem_filter.mp hy).1], hx, hy⟩

private theorem coarse_retained (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (o : G')
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M)
    (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B) {e : EdgeOf G'}
    (he : X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (coarse_location X e) ≤
      X.M / 10 + 2 * cutRange X.M) : e ∈ X.T'.bondsIn s.B := by
  classical
  obtain ⟨h₁,h₂⟩ := coarse_ends_read X hg hc hM he
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨hB (Finset.mem_filter.mp h₁).1, Finset.mem_univ _⟩, hB (Finset.mem_filter.mp h₂).1⟩

omit [CompleteSpace E] in
private theorem local_fine_eq (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (o : G')
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M)
    (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (hfar : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o))) (v : G' → E)
    (r : RowOf G)
    (hr : X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (X.T.bondPlace r.2) ≤ X.M / 10) :
    fineLinear X s v (Sum.inl r) = rowValue X.T X.S.c₀ X.ker.root (parentField X v) r := by
  classical
  rcases r with ⟨i,e⟩
  simp only [fineLinear, rowValue]
  split_ifs
  · rfl
  · unfold rowAction
    symm
    apply tsum_eq_sum
    intro f hf
    have hz : X.ker.root e f = 0 := by
      by_contra hne
      apply hf
      exact (fine_retained X s hg hc o hM hB hfar
        ((place_triangle X.T _ (X.T.bondPlace e) _).trans
          (add_le_add hr (root_place_bound X hne)))).1
    simp [hz]

omit [CompleteSpace E] in
private theorem local_coarse_eq (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (o : G')
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M)
    (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B) (v : G' → E) (r : RowOf G')
    (hr : X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (coarse_location X r.2) ≤
      X.M / 10 + cutRange X.M) :
    coarseLinear X s v r = rowValue X.T' X.S.c₀ X.ker.root' v r := by
  classical
  unfold coarseLinear rowValue
  split_ifs
  · rfl
  · unfold rowAction
    symm
    apply tsum_eq_sum
    intro f hf
    have hz : X.ker.root' r.2 f = 0 := by
      by_contra hne
      apply hf
      exact coarse_retained X s hg hc o hM hB
        ((place_triangle X.T _ (coarse_location X r.2) _).trans
          (by linarith [coarseRoot_place_bound X hc hne]))
    simp [hz]

omit [CompleteSpace E] in
theorem local_affine_action (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (o : G')
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M)
    (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (hfar : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o))) (v : G' → E)
    (h : RowOf G ⊕ G')
    (hh : X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (row_location X h) ≤ X.M / 10) :
    affineLinear X s v h = affineAction X.T X.T' X.S.c₀ X.ker (parentField X v) v h := by
  classical
  unfold affineLinear affineAction
  congr 1
  · cases h with
    | inl r => exact local_fine_eq X s hg hc o hM hB hfar v r hh
    | inr Y => rfl
  · have hr (r : RowOf G') (hne : X.ker.isoM h r ≠ 0) :
        X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (coarse_location X r.2) ≤
          X.M / 10 + cutRange X.M :=
      (place_triangle X.T _ (row_location X h) _).trans
        (add_le_add hh (isoM_place_bound X hc hne))
    have he (r : RowOf G') : X.ker.isoM h r • coarseLinear X s v r =
        X.ker.isoM h r • rowValue X.T' X.S.c₀ X.ker.root' v r := by
      by_cases hne : X.ker.isoM h r = 0
      · simp [hne]
      · rw [local_coarse_eq X s hg hc o hM hB v r (hr r hne)]
    simp only [he]
    unfold rowAction
    have hs : ∀ r ∉ (Finset.univ : Finset (Fin 2)) ×ˢ X.T'.bondsIn s.B,
        X.ker.isoM h r • rowValue X.T' X.S.c₀ X.ker.root' v r = 0 := by
      intro r hn
      have hz : X.ker.isoM h r = 0 := by
        by_contra hne
        exact hn (Finset.mem_product.mpr ⟨Finset.mem_univ _,
          coarse_retained X s hg hc o hM hB ((hr r hne).trans
            (by linarith [Nat.cast_nonneg (α := ℝ) (cutRange X.M)]))⟩)
      simp [hz]
    rw [tsum_eq_sum hs, Finset.sum_product, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_attach _ (fun r => X.ker.isoM h (i,r) •
      rowValue X.T' X.S.c₀ X.ker.root' v (i,r))

theorem local_row_action_error (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (havg : X.O.avg = X.g.avg) (o : G')
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M)
    (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (hfar : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)))
    {C ε B : ℝ} (hε : 0 ≤ ε) (hB' : 0 ≤ B)
    (hroot : CutBudget (X.O.fold X.T X.T').root X.ker.root C ε)
    (hrootAbs : ObsFold.AbsBound (X.O.fold X.T X.T').root)
    (v : G → E) (hv : ∀ x, ‖v x‖ ≤ B) (h : RowOf G ⊕ G')
    (hh : X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (row_location X h) ≤ X.M / 10) :
    ‖rowAction (Sum.elim (rowKer X.T.step X.S.c₀ (X.O.fold X.T X.T').root)
        (fun Y x => -(X.O.fold X.T X.T').avg Y x)) v h -
      ∑ x ∈ X.free s.B s.m, X.rowK h x • v x‖ ≤ ε * (2 * B) := by
  classical
  let U := X.O.fold X.T X.T'
  cases h with
  | inl r =>
    change ‖rowAction (rowKer X.T.step X.S.c₀ U.root) v r -
      ∑ x ∈ X.free s.B s.m, rowKer X.T.step X.S.c₀ X.ker.root r x • v x‖ ≤ _
    have hh' : X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (X.T.bondPlace r.2) ≤
        X.M / 10 + cutRange X.M :=
      hh.trans (by linarith [Nat.cast_nonneg (α := ℝ) (cutRange X.M)])
    have hf (f : EdgeOf G) (hne : X.ker.root r.2 f ≠ 0) :
        f ∈ X.edges s.B ∧ f.1 ∈ X.free s.B s.m ∧ X.T.tip f ∈ X.free s.B s.m :=
      fine_retained X s hg hc o hM hB hfar
        ((place_triangle X.T _ (X.T.bondPlace r.2) _).trans
          (add_le_add hh (root_place_bound X hne)))
    have hret := fine_retained X s hg hc o hM hB hfar hh'
    rw [rowValue_eq X.T X.S.c₀ hrootAbs hv,
      regional_rowValue X.T X.S.c₀ X.ker.root (X.free s.B s.m) (X.edges s.B) v r
        (fun _ => hret.2) hf]
    have he : (if r.1 = 0 then √X.S.c₀ • vectorDiff X.T v r.2
        else ∑ f ∈ X.edges s.B, X.ker.root r.2 f • vectorDiff X.T v f) =
        rowValue X.T X.S.c₀ X.ker.root v r := by
      unfold rowValue
      split_ifs
      · rfl
      · unfold rowAction
        symm
        apply tsum_eq_sum
        intro f hn
        have hz : X.ker.root r.2 f = 0 := by
          by_contra hne
          exact hn (hf f hne).1
        simp [hz]
    rw [he]
    exact rowValue_cut_error X.T X.S.c₀ hroot hε hB' hv r
  | inr Y =>
    have he : rowAction (fun Y x => -U.avg Y x) v Y =
        ∑ x ∈ X.free s.B s.m, X.rowK (Sum.inr Y) x • v x := by
      unfold rowAction
      change ∑' x, X.rowK (Sum.inr Y) x • v x = _
      apply tsum_eq_sum
      intro x hx
      have hz : X.rowK (Sum.inr Y) x = 0 := by
        by_contra hne
        apply hx
        apply free_of_local X hg hc s o hB hfar _ (by linarith [Nat.cast_nonneg (α := ℝ) X.g.side])
        exact (place_triangle X.T _ (row_location X (Sum.inr Y)) _).trans
          (by linarith [rowK_place_bound X hg hc havg hne, cutRange_le X,
            Nat.cast_nonneg (α := ℝ) X.g.side])
      simp [hz]
    change ‖rowAction (fun Y x => -U.avg Y x) v Y -
      ∑ x ∈ X.free s.B s.m, X.rowK (Sum.inr Y) x • v x‖ ≤ _
    rw [he, sub_self, norm_zero]
    positivity

theorem affine_source_value_error {Ag : ℕ → ℝ} (hg : X.g.IsRegular Ag)
    (hc : X.T.IsCoarse X.g X.T') (havg : X.O.avg = X.g.avg) (o : G')
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M)
    (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (hfar : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)))
    (hc₀ : 0 ≤ X.S.c₀) (hc₀' : X.S.c₀ ≤ 1)
    {C ε B P : ℝ} (hC : 1 ≤ C) (hε : 0 ≤ ε) (hB' : 0 ≤ B) (hP : 0 ≤ P)
    (hfull : FullKernelFacts X.T X.T' (X.O.fold X.T X.T') X.S.c₀)
    (hr : CutBudget (X.O.fold X.T X.T').root X.ker.root C ε)
    (hr' : CutBudget (X.O.fold X.T X.T').root' X.ker.root' C ε)
    (hM' : CutBudget (X.O.fold X.T X.T').isoM X.ker.isoM C ε)
    (hpred : RowBudget X.ker.pred P) (v : G' → E)
    (hv : ∀ Y, ‖v Y‖ ≤ B) (hv' : ∀ Y ∉ readSet X o, v Y = 0)
    (h : RowOf G ⊕ G')
    (hh : X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (row_location X h) ≤ X.M / 10) :
    ‖affineLinear X s v h - ∑ x ∈ X.free s.B s.m, X.rowK h x •
      (parentField X v x - ∑ Y ∈ readSet X o, X.ker.pred x Y • v Y)‖ ≤
      ε * (2 * (2 + 2 * C + P)) * B := by
  classical
  let U := X.O.fold X.T X.T'
  let t := parentField X v
  let w := fun x => t x - rowAction U.pred v x
  let D := Sum.elim (rowKer X.T.step X.S.c₀ U.root) (fun Y x => -U.avg Y x)
  have hp (x : G) : rowAction U.pred v x = ∑ Y ∈ readSet X o, X.ker.pred x Y • v Y := by
    change ∑' Y, X.ker.pred x Y • v Y = _
    exact tsum_eq_sum fun Y hY => by simp [hv' Y hY]
  have hw (x : G) : ‖w x‖ ≤ (1 + P) * B := by
    exact (norm_sub_le _ _).trans
      ((add_le_add (hv (X.T.blockOf X.g X.T' x)) (rowBudget_action hpred hB' hv x)).trans_eq
        (by ring))
  have h₁ := affineAction_error X.T X.T' X.S.c₀ hc₀ hc₀' hC hε hB'
    hr hr' hM' t v (fun x => hv (X.T.blockOf X.g X.T' x)) hv h
  have he := full_affine_cancel hg hc X.S.c₀ U hfull (by
    change foldKernel X.T'.lift X.T.proj X.O.avg = _
    rw [havg]) v hB' hv hpred h
  change affineAction X.T X.T' X.S.c₀ U t v h = rowAction D w h at he
  rw [← local_affine_action X s hg.lawful hc o hM hB hfar v h hh, he] at h₁
  have h₂ := local_row_action_error X s hg.lawful hc havg o hM hB hfar hε
    (by positivity : 0 ≤ (1 + P) * B) hr hfull.root w hw h hh
  have h₃ := (norm_sub_le_norm_sub_add_norm_sub (affineLinear X s v h)
    (rowAction D w h) (∑ x ∈ X.free s.B s.m, X.rowK h x • w x)).trans
      (add_le_add (by simpa only [norm_sub_rev] using h₁) h₂)
  simpa only [w, hp, t, show ε * (2 * B) * (1 + 2 * C) +
    ε * (2 * ((1 + P) * B)) = ε * (2 * (2 + 2 * C + P)) * B by ring] using h₃

end SigmaModel.FarResidual

