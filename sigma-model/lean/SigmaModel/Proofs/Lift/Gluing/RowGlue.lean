module

public import SigmaModel.Proofs.Lift.Gluing.ReceiverLocal
public import SigmaModel.Proofs.Lift.Gluing.Translation
public import SigmaModel.Proofs.Lift.Gluing.CutoffDerivative

/-! Columnwise gluing of the cut lift to the common uncut lift (L4018–L4020, L4058). -/

public section

open scoped Matrix

namespace SigmaModel.LiftGluingProof

open LiftGluingTools Classical

variable {n L : ℕ} [NeZero L]
variable {D : LiftStepData n L} {X : TorusChain} {i : ℕ}
variable (H : PatchContext D X i) (Y : X.Grp (i + 1)) (v : Lattice)





/-- The two conclusions of the supplied uncut range estimate on these fixed data. -/
abbrev UncutRangeAtStep :=
  ∀ (α : LiftLabel ((liftAux L D.strength).Grp 1) n)
    (x : LiftLabel ((liftAux L D.strength).Grp 0) n),
    (H.s ^ 11 < (liftAux L D.strength).liftParentDist D.grid 0 x.1 α.1 →
      ∀ q V, D.uncutCorrection q V x α = 0) ∧
    ∀ (e : Sph n) (q q' : Config ((liftAux L D.strength).Grp 0) n)
      (V V' : Config ((liftAux L D.strength).Grp 1) n),
      D.chart.IsCoherent e V → D.chart.IsCoherent e V' →
      Set.EqOn q q' {y | (liftAux L D.strength).liftParentDist D.grid 0 y α.1 ≤ H.s ^ 11} →
      Set.EqOn V V' {Z | (L : ℝ) * H.B.dist Z α.1 ≤ H.s ^ 11} →
      D.uncutCorrection q V x α = D.uncutCorrection q' V' x α

private theorem correction_sum_eq {A : ℕ → ℝ} {F : FormClass}
    (hg : D.grid.IsRegular A) (hf : IsForm F D.form)
    (hcov : D.grid.IsCovariance D.form D.covariance)
    (hRange : UncutRangeAtStep H)
    (hv : D.grid.centreDist v 0 ≤ H.s ^ 18)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hcoh : D.chart.IsCoherent (V Y)
      (liftCompleteOutput D X i Y (liftGluingBlocks D X i Y) V)) (τ η : Bg.RotPlane n) :
    (∑ j, if H.receiverPull Y v j = Y then
        D.uncutCorrection (H.receiverInput Y v q V) (H.receiverOutput Y v V)
          (H.receiverSite Y v, τ) (j, η) else 0) =
      D.uncutCorrection (liftCompleteInput D X i Y (liftGluingBlocks D X i Y) q V)
        (liftCompleteOutput D X i Y (liftGluingBlocks D X i Y) V)
        (H.A.proj v, τ) (0, η) := by
  classical
  have hv' : euclNorm v ≤ H.s ^ 19 := H.norm_to_small
    ((H.near_norm (by decide) hv).trans (by
      nlinarith [pow_nonneg (by linarith [H.log] : 0 ≤ H.s) 18]))
  rw [Finset.sum_eq_single (H.sourceLabel v)]
  · rw [ite_eq_left (H.receiver_sourceLabel Y v hv')]
    by_cases ha : (liftAux L D.strength).liftParentDist D.grid 0
        (H.receiverSite Y v) (H.sourceLabel v) ≤ H.s ^ 11
    · have hn := H.active_near Y v hv ha
      let q₀ := H.receiverInput Y v q V
      let V₀ := H.receiverOutput Y v V
      let q₁ := liftCompleteInput D X i Y (liftGluingBlocks D X i Y) q V
      let V₁ := liftCompleteOutput D X i Y (liftGluingBlocks D X i Y) V
      let e := Equiv.addRight (H.A.proj (D.grid.mat *ᵥ D.grid.index v))
      let p := Equiv.addRight (H.B.proj (D.grid.index v))
      have hcoh' : D.chart.IsCoherent (V Y) (V₁ ∘ p) := fun j => hcoh (p j)
      have he := (hRange (H.sourceLabel v, η) (H.receiverSite Y v, τ)).2
        (V Y) q₀ (q₁ ∘ e) V₀ (V₁ ∘ p)
        (H.receiver_coherent Y v V hv hcoh) hcoh'
        (H.receiver_input_local Y v hn q V) (H.receiver_output_local Y v hn V)
      change D.uncutCorrection q₀ V₀ _ _ = _
      rw [he]
      have ht := uncut_translate D hg hf hcov (by linarith [H.log]) H.auxCoarse
        (D.grid.index v) q₁ V₁ (H.receiverSite Y v, τ) (H.sourceLabel v, η)
      change D.uncutCorrection (q₁ ∘ e) (V₁ ∘ p) _ _ =
        D.uncutCorrection q₁ V₁ (H.receiverSite Y v +
          H.A.proj (D.grid.mat *ᵥ D.grid.index v), τ)
          (H.sourceLabel v + H.B.proj (D.grid.index v), η) at ht
      rw [ht, H.receiver_translate_site, H.receiver_translate_label]
    · have ha' := lt_of_not_ge ha
      rw [(hRange (H.sourceLabel v, η) (H.receiverSite Y v, τ)).1 ha']
      rw [H.receiver_active_dist] at ha'
      rw [(hRange (0, η) (H.A.proj v, τ)).1 ha']
  · intro j _ hj
    split_ifs with hp
    · by_contra! hn
      have hnear : (liftAux L D.strength).liftParentDist D.grid 0
          (H.receiverSite Y v) j ≤ H.s ^ 11 := by
        by_contra! hfar
        exact hn ((hRange (j, η) (H.receiverSite Y v, τ)).1 hfar _ _)
      exact hj (H.unique_active_label Y v hv j hp hnear)
    · rfl
  · simp

/-- On the fixed output completion, the actual column equals the common uncut column with its
correction multiplied by the common row cutoff. This holds for arbitrary input spins. -/
theorem row_glue {A : ℕ → ℝ} {F : FormClass}
    (hg : D.grid.IsRegular A) (hf : IsForm F D.form)
    (hcov : D.grid.IsCovariance D.form D.covariance)
    (hRange : UncutRangeAtStep H)
    (hv : D.grid.centreDist v 0 ≤ H.s ^ 18)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hcoh : D.chart.IsCoherent (V Y)
      (liftCompleteOutput D X i Y (liftGluingBlocks D X i Y) V)) (τ η : Bg.RotPlane n) :
    D.kernel X i q V (H.sourceSite Y v, τ) (Y, η) =
      D.chartPrediction (liftCompleteInput D X i Y (liftGluingBlocks D X i Y) q V)
        (liftCompleteOutput D X i Y (liftGluingBlocks D X i Y) V)
        (H.A.proj v, τ) (0, η) +
      X.liftCutoff D.grid D.strength D.nextStrength i (H.sourceSite Y v) q V *
      D.uncutCorrection (liftCompleteInput D X i Y (liftGluingBlocks D X i Y) q V)
        (liftCompleteOutput D X i Y (liftGluingBlocks D X i Y) V)
        (H.A.proj v, τ) (0, η) := by
  classical
  have hside : (D.grid.side : ℝ) ≤ H.s ^ 6 := by
    rw [H.side]
    exact H.side_le_log.trans (by simpa using H.pow_mono 1 6 (by decide))
  have hr : D.grid.centreDist v 0 + H.s ^ 6 < H.s ^ 30 := by
    have hs := H.pow_mono 6 18 (by decide)
    have hp : 0 < H.s ^ 18 := pow_pos (by linarith [H.log]) _
    calc
      _ ≤ 2 * H.s ^ 18 := by linarith
      _ < H.s * H.s ^ 18 := mul_lt_mul_of_pos_right (by linarith [H.log]) hp
      _ = H.s ^ 19 := by ring
      _ ≤ _ := H.pow_mono 19 30 (by decide)
  have hreal := fold_source H.lawful H.T H.U H.coarse D.covariance H.s (H.s ^ 30)
    H.long hside v (H.U.lift Y) hr (truncated_translate D hg hf hcov)
  have haux := fold_source H.lawful H.A H.B H.auxCoarse D.covariance H.s (H.s ^ 30)
    (aux_long D (by linarith [H.log])) hside v 0 hr (truncated_translate D hg hf hcov)
  rw [H.U.proj_lift] at hreal
  rw [Matrix.mulVec_zero, zero_add, map_zero] at haux
  have hpred : liftPlaneKernel (foldKernel H.T.lift H.U.proj
      (liftTruncatedPred D.grid D.covariance H.s)) (H.sourceSite Y v, τ) (Y, η) =
      D.chartPrediction (liftCompleteInput D X i Y (liftGluingBlocks D X i Y) q V)
        (liftCompleteOutput D X i Y (liftGluingBlocks D X i Y) V)
        (H.A.proj v, τ) (0, η) := by
    simp only [liftPlaneKernel, LiftStepData.chartPrediction, Matrix.of_apply,
      PatchContext.sourceSite]
    rw [hreal, haux]
  let χ := X.liftCutoff D.grid D.strength D.nextStrength i (H.sourceSite Y v) q V
  by_cases hχ : χ = 0
  · unfold LiftStepData.kernel
    simp only [Matrix.add_apply, Matrix.of_apply]
    have hχ' : X.liftCutoff D.grid D.strength D.nextStrength i (H.sourceSite Y v) q V = 0 := hχ
    simp only [hχ', ite_true, zero_mul, add_zero]
    exact hpred
  · rw [H.receiver_kernel Y v q V τ η hχ, hpred, correction_sum_eq H Y v hg hf hcov hRange hv
      q V hcoh τ η]

private theorem good_mono (X : TorusChain) (g : StepGrid) (b b' : ℝ) (i : ℕ)
    (S S' : Finset (X.Grp (i + 1))) (hSS : S' ⊆ S) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) (hs : 0 ≤ Real.log b)
    (hgood : X.LiftGood g b b' i S q V) : X.LiftGood g b b' i S' q V := by
  classical
  have hsites : X.liftBlockSites g i S' ⊆ X.liftBlockSites g i S := by
    intro x hx
    simp only [TorusChain.liftBlockSites, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hSS hx
  intro e
  have h := hgood e
  rcases e with e | e | x <;> simp only [TorusChain.liftPatchChords] at h ⊢
  · split_ifs with he
    · simpa only [he, hsites he.1, hsites he.2, and_self, ite_true] using h
    · exact hs
  · split_ifs with he
    · simpa only [he, hSS he.1, hSS he.2, and_self, ite_true] using h
    · exact hs
  · split_ifs with he
    · simpa only [he, hsites he, ite_true] using h
    · exact hs

private theorem cutoff_one (hv : D.grid.centreDist v 0 ≤ H.s ^ 18)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hb : Real.exp 1 ≤ D.strength) (hb' : 0 ≤ D.nextStrength)
    (hgood : X.LiftGood D.grid D.strength D.nextStrength i
      (liftGluingBlocks D X i Y) q V) :
    X.liftCutoff D.grid D.strength D.nextStrength i (H.sourceSite Y v) q V = 1 := by
  have hh := good_mono X D.grid D.strength D.nextStrength i _ _
    (H.receiver_subset Y v hv) q V (by linarith [H.log]) hgood
  exact ((LiftChords.proof X D.grid D.strength D.nextStrength 1 i
    (H.sourceSite Y v) hb hb').2.2 q V).2.2.2.1 hh

/-- A rotation of the actual receiving spin agrees with rotation of its common representative
on the entire uncut read set. -/
private theorem completion_rotation (hv : D.grid.centreDist v 0 ≤ H.s ^ 18)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) (τ : Bg.RotPlane n) (t : ℝ) :
    let S := liftGluingBlocks D X i Y
    let q₁ := liftCompleteInput D X i Y S q V
    let qrot := LocScore.siteCurve (H.sourceSite Y v) (Bg.planeGenerator τ) q t
    Set.EqOn (liftCompleteInput D X i Y S qrot V)
      (LocScore.siteCurve (H.A.proj v) (Bg.planeGenerator τ) q₁ t)
      {y | (liftAux L D.strength).liftParentDist D.grid 0 y 0 ≤ H.s ^ 11} := by
  classical
  intro S q₁ qrot y hy
  obtain ⟨w, hw, hd⟩ := parentDist_witness (liftAux L D.strength) D.grid 0
    H.auxCoarse y 0 0 (map_zero _)
  rw [Matrix.mulVec_zero, zero_add] at hw
  have hw' := H.norm_to_small ((H.near_norm (by decide : 1 ≤ 11) (hd.trans_le hy)).trans
    (by nlinarith [H.pow_mono 11 18 (by decide), pow_nonneg (by linarith [H.log] : 0 ≤ H.s) 18]))
  have hv' := H.norm_to_small ((H.near_norm (by decide : 1 ≤ 18) hv).trans
    (by nlinarith [pow_nonneg (by linarith [H.log] : 0 ≤ H.s) 18]))
  rw [← hw]
  rw [H.readInput Y qrot V w hw']
  apply Subtype.ext
  change (LocScore.siteCurve (H.sourceSite Y v) (Bg.planeGenerator τ) q t
    (H.sourceSite Y w) : Amb n) = _
  rw [LocScore.siteCurve_apply _ (Bg.Harmonics.plane_skew τ),
    LocScore.siteCurve_apply _ (Bg.Harmonics.plane_skew τ)]
  have he : H.sourceSite Y w = H.sourceSite Y v ↔ H.A.proj w = H.A.proj v := by
    constructor
    · intro h
      have h' : H.T.proj w = H.T.proj v := by
        apply add_left_cancel (a := H.T.proj (D.grid.mat *ᵥ H.U.lift Y))
        simpa only [PatchContext.sourceSite, map_add] using h
      rw [H.short_injective hw' hv' h']
    · intro h
      rw [H.short_injective_aux hw' hv' h]
  have hreadw : q₁ (H.A.proj w) = q (H.sourceSite Y w) := H.readInput Y q V w hw'
  have hreadv : q₁ (H.A.proj v) = q (H.sourceSite Y v) := H.readInput Y q V v hv'
  by_cases hsame : H.sourceSite Y w = H.sourceSite Y v
  · have haux := he.mp hsame
    simp only [hsame, haux, ite_true, hreadv]
  · have haux : ((liftAux L D.strength).per 0).proj w ≠ H.A.proj v :=
      fun h => hsame (he.mpr h)
    simp only [hsame, ite_false, hreadw]
    rw [ite_eq_right haux]

/-- Column values at the good configuration coincide on the corresponding representatives. -/
theorem row_value_eq {A : ℕ → ℝ} {F : FormClass}
    (hg : D.grid.IsRegular A) (hf : IsForm F D.form)
    (hcov : D.grid.IsCovariance D.form D.covariance) (hRange : UncutRangeAtStep H)
    (hv : D.grid.centreDist v 0 ≤ H.s ^ 18)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hb : Real.exp 1 ≤ D.strength) (hb' : 0 ≤ D.nextStrength)
    (hgood : X.LiftGood D.grid D.strength D.nextStrength i
      (liftGluingBlocks D X i Y) q V)
    (hcoh : D.chart.IsCoherent (V Y)
      (liftCompleteOutput D X i Y (liftGluingBlocks D X i Y) V)) (τ η : Bg.RotPlane n) :
    D.kernel X i q V (H.sourceSite Y v, τ) (Y, η) =
      D.uncut (liftCompleteInput D X i Y (liftGluingBlocks D X i Y) q V)
        (liftCompleteOutput D X i Y (liftGluingBlocks D X i Y) V)
        (H.A.proj v, τ) (0, η) := by
  rw [row_glue H Y v hg hf hcov hRange hv q V hcoh τ η,
    cutoff_one H Y v hv q V hb hb' hgood, one_mul]
  rfl

/-- The derivative of a column coefficient at its receiving site agrees on the two periods.
The finite cutoff has zero derivative at the good configuration. -/
theorem row_deriv_eq {A : ℕ → ℝ} {F : FormClass}
    (hg : D.grid.IsRegular A) (hf : IsForm F D.form)
    (hcov : D.grid.IsCovariance D.form D.covariance) (hRange : UncutRangeAtStep H)
    (hv : D.grid.centreDist v 0 ≤ H.s ^ 18)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hb : Real.exp 1 ≤ D.strength) (hb' : 0 ≤ D.nextStrength)
    (hgood : X.LiftGood D.grid D.strength D.nextStrength i
      (liftGluingBlocks D X i Y) q V)
    (hcoh : D.chart.IsCoherent (V Y)
      (liftCompleteOutput D X i Y (liftGluingBlocks D X i Y) V)) (τ η : Bg.RotPlane n) :
    let q₁ := liftCompleteInput D X i Y (liftGluingBlocks D X i Y) q V
    let V₁ := liftCompleteOutput D X i Y (liftGluingBlocks D X i Y) V
    let x := (H.sourceSite Y v, τ)
    let x₁ := (H.A.proj v, τ)
    liftBasisDeriv x (fun q' => D.kernel X i q' V x (Y, η)) q =
      liftBasisDeriv x₁ (fun q' => D.uncut q' V₁ x₁ (0, η)) q₁ := by
  classical
  intro q₁ V₁ x x₁
  let C := fun q' => D.uncutCorrection q' V₁ x₁ (0, η)
  let C₀ := fun q' => C (liftCompleteInput D X i Y (liftGluingBlocks D X i Y) q' V)
  let χ := fun q' => X.liftCutoff D.grid D.strength D.nextStrength i x.1 q' V
  let P := D.chartPrediction q₁ V₁ x₁ (0, η)
  calc
    _ = liftBasisDeriv x (fun q' => χ q' * C₀ q') q := by
      apply basisDeriv_congr (c := P)
      filter_upwards [] with t
      rw [row_glue H Y v hg hf hcov hRange hv _ V hcoh τ η]
      change P + _ = _ + P
      rw [add_comm]
    _ = liftBasisDeriv x C₀ q := by
      apply basisDeriv_mul_cutoff
      · exact cutoff_curve_differentiable X D.grid D.strength D.nextStrength i x.1 x q V
          (by linarith [H.log])
      · exact cutoff_one H Y v hv q V hb hb' hgood
      · intro q'
        exact ((LiftChords.proof X D.grid D.strength D.nextStrength 1 i x.1 hb hb').2.2
          q' V).2.2.1
    _ = liftBasisDeriv x₁ C q₁ := by
      apply basisDeriv_congr (c := 0)
      filter_upwards [] with t
      rw [add_zero]
      exact (hRange (0, η) x₁).2 (V Y) _ _ V₁ V₁ hcoh hcoh
        (completion_rotation H Y v hv q V τ t) (fun _ _ => rfl)
    _ = _ := by
      symm
      apply basisDeriv_congr (c := P)
      filter_upwards [] with t
      change P + _ = _ + P
      rw [add_comm]

end SigmaModel.LiftGluingProof


