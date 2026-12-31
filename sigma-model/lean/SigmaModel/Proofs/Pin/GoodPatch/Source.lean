module

public import SigmaModel.Proofs.Pin.GoodPatch.Labels
public import SigmaModel.Proofs.Pin.GoodPatch.TensorJets

/-! Gluing the single and paired physical sources of PinGoodPatchResidual, L4551–L4557. -/

public section

open Filter
open scoped Matrix Topology
namespace SigmaModel.PinGoodPatch

open LiftGluingProof LiftGluingTools Tools ObsTorus LocScore

/-- A function constant along a rotation germ has zero rotation derivative. -/
theorem deriv_zero_of_const {G : Type} {n : ℕ} (a : LiftLabel G n) (q : Config G n)
    (F : Config G n → ℝ) (c : ℝ)
    (h : ∀ᶠ t : ℝ in 𝓝 0, F (siteCurve a.1 (Bg.planeGenerator a.2) q t) = c) :
    liftBasisDeriv a F q = 0 := by
  have he := basisDeriv_congr a a q q F (fun _ => 0) c (by simpa using h)
  rw [he]
  unfold liftBasisDeriv locWordDeriv
  simp

namespace GoodPatch

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}
variable (P : GoodPatch D X i)

abbrev OneRangeAtStep (D : LiftStepData n L) (X : TorusChain) (i : ℕ) :=
  ∀ x a,
    (Real.log D.strength ^ 18 < X.liftParentDist D.grid i x.1 a.1 →
      ∀ q V, D.kernel X i q V x a = 0) ∧
    ∀ q q' V V',
      Set.EqOn q q' {y | (X.per i).dist x.1 y ≤ Real.log D.strength ^ 18} →
      Set.EqOn V V' {Z | X.liftParentDist D.grid i x.1 Z ≤ Real.log D.strength ^ 18} →
      D.kernel X i q V x a = D.kernel X i q' V' x a

theorem real_input_far (hOne : OneRangeAtStep D X i)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (a : LiftLabel (X.Grp (i + 1)) n) (x : LiftLabel (X.Grp i) n) (τ : Bg.RotPlane n)
    (hx : P.H.s ^ 18 < P.H.T.dist P.x x.1) :
    liftBasisDeriv x (fun u => D.kernel X i u V (P.x, τ) a) q = 0 := by
  apply deriv_zero_of_const x q _ (D.kernel X i q V (P.x, τ) a)
  filter_upwards [] with t
  apply (hOne (P.x, τ) a).2 _ _ _ _
  · intro y hy
    change P.H.T.dist P.x y ≤ P.H.s ^ 18 at hy
    have hne : y ≠ x.1 := by rintro rfl; exact (not_le.mpr hx) hy
    apply Subtype.ext
    rw [siteCurve_apply _ (Bg.Harmonics.plane_skew x.2), ite_eq_right hne]
  · intro _ _
    rfl

theorem real_output_far (hOne : OneRangeAtStep D X i)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (a b : LiftLabel (X.Grp (i + 1)) n) (τ : Bg.RotPlane n)
    (ha : P.H.s ^ 18 < X.liftParentDist D.grid i P.x a.1) :
    liftBasisDeriv a (fun U => D.kernel X i q U (P.x, τ) b) V = 0 := by
  apply deriv_zero_of_const a V _ (D.kernel X i q V (P.x, τ) b)
  filter_upwards [] with t
  apply (hOne (P.x, τ) b).2 _ _ _ _
  · intro _ _
    rfl
  · intro y hy
    change X.liftParentDist D.grid i P.x y ≤ P.H.s ^ 18 at hy
    have hne : y ≠ a.1 := by rintro rfl; exact (not_le.mpr ha) hy
    apply Subtype.ext
    rw [siteCurve_apply _ (Bg.Harmonics.plane_skew a.2), ite_eq_right hne]

/-- The uncut column derivative vanishes outside the common fine read ball. -/
theorem aux_input_far (hRange : UncutRangeAtStep P.H)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hg : X.LiftGood D.grid D.strength D.nextStrength i (goodBlocks P.H P.x) q V)
    (a : LiftLabel (AuxCoarse D) n) (x : LiftLabel (AuxFine D) n) (τ : Bg.RotPlane n)
    (hx : P.H.s ^ 18 < P.H.A.dist (P.H.A.proj P.v₀) x.1) :
    liftBasisDeriv x (fun u => D.uncut u (P.W V) (P.H.A.proj P.v₀, τ) a) (P.Q q V) =
      0 := by
  let b := (P.H.A.proj P.v₀, τ)
  apply deriv_zero_of_const x (P.Q q V) _ (D.uncut (P.Q q V) (P.W V) b a)
  filter_upwards [] with t
  unfold LiftStepData.uncut
  simp only [Matrix.add_apply]
  congr 1
  by_cases h : (liftAux L D.strength).liftParentDist D.grid 0 b.1 a.1 ≤ P.H.s ^ 11
  · have hc := (P.common_coherent q V (P.weak_good q V hg)).1
    apply (hRange a b).2 (V P.Y) _ _ _ _ hc hc
    · intro y hy
      change (liftAux L D.strength).liftParentDist D.grid 0 y a.1 ≤ P.H.s ^ 11 at hy
      have hh := placeDist_triangle P.H.A (P.H.A.sitePlace b.1)
        (D.grid.blockPlace (P.H.B.lift a.1)) (P.H.A.sitePlace y)
      rw [site_place_dist, ← LiftChordProof.parentDist_eq_place (liftAux L D.strength)
        D.grid 0 P.H.auxCoarse, placeDist_symm P.H.A (D.grid.blockPlace (P.H.B.lift a.1)),
        ← LiftChordProof.parentDist_eq_place (liftAux L D.strength) D.grid 0 P.H.auxCoarse] at hh
      have hd : P.H.A.dist b.1 y ≤ P.H.s ^ 18 := hh.trans
        ((show _ ≤ 2 * P.H.s ^ 11 by linarith).trans
          ((P.H.pow_mul_le 2 (by linarith [P.H.log]) 11).trans (P.H.pow_mono 12 18 (by decide))))
      have hne : y ≠ x.1 := by rintro rfl; exact (not_le.mpr hx) hd
      apply Subtype.ext
      rw [siteCurve_apply _ (Bg.Harmonics.plane_skew x.2), ite_eq_right hne]
    · intro _ _
      rfl
  · rw [(hRange a b).1 (lt_of_not_ge h), (hRange a b).1 (lt_of_not_ge h)]

theorem along_glue {A : ℕ → ℝ} {F : FormClass}
    (hreg : D.grid.IsRegular A) (hform : IsForm F D.form)
    (hcov : D.grid.IsCovariance D.form D.covariance)
    (hRange : UncutRangeAtStep P.H) (hOne : OneRangeAtStep D X i)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hg : X.LiftGood D.grid D.strength D.nextStrength i (goodBlocks P.H P.x) q V)
    (a b : LiftLabel Lattice n)
    (ha : (L : ℝ) * euclNorm a.1 ≤ 32 * P.H.s ^ 18)
    (hb : (L : ℝ) * euclNorm b.1 ≤ 32 * P.H.s ^ 18) (τ : Bg.RotPlane n) :
    liftAlong (D.kernel X i) (pinBasis (P.realOut a)) (fun r W =>
      (D.kernel X i r W *ᵥ pinBasis (P.realOut b)) (P.x, τ)) q V =
    liftAlong D.uncut (pinBasis (P.auxOut a)) (fun r W =>
      (D.uncut r W *ᵥ pinBasis (P.auxOut b)) (P.H.A.proj P.v₀, τ)) (P.Q q V) (P.W V) := by
  classical
  rw [along_basis, along_basis]
  have hs : P.realSite P.v₀ = P.x := root_site P.H P.x
  have hsum := P.sum_real (fun x => D.kernel X i q V x (P.realOut a) *
    liftBasisDeriv x (fun u => D.kernel X i u V (P.x, τ) (P.realOut b)) q)
    (fun x hx => by rw [P.real_input_far hOne q V (P.realOut b) x τ hx, mul_zero])
  have hsum' := P.sum_aux (fun x => D.uncut (P.Q q V) (P.W V) x (P.auxOut a) *
    liftBasisDeriv x (fun u => D.uncut u (P.W V) (P.H.A.proj P.v₀, τ) (P.auxOut b))
      (P.Q q V)) (fun x hx => by rw [P.aux_input_far hRange q V hg (P.auxOut b) x τ hx,
        mul_zero])
  rw [hsum, hsum']
  congr 1
  · apply Finset.sum_congr rfl
    intro c hc
    have h := (P.mem_fineLabels c).1 hc
    change D.kernel X i q V (P.realSite c.1, c.2) (P.realOut a) *
      liftBasisDeriv (P.realSite c.1, c.2)
        (fun u => D.kernel X i u V (P.x, τ) (P.realOut b)) q =
      D.uncut (P.Q q V) (P.W V) (P.H.A.proj c.1, c.2) (P.auxOut a) *
      liftBasisDeriv (P.H.A.proj c.1, c.2)
        (fun u => D.uncut u (P.W V) (P.H.A.proj P.v₀, τ) (P.auxOut b)) (P.Q q V)
    have hval := P.kernel_value hreg hform hcov hRange h ha q V hg c.2 a.2
    have hder := P.kernel_input_deriv hreg hform hcov hRange P.offset_small hb h
      q V hg τ b.2 c.2
    rw [hs] at hder
    rw [hval, hder]
  · have h := P.kernel_output_deriv hreg hform hcov hRange P.offset_small hb ha
      q V hg τ b.2 a.2
    rw [hs] at h
    exact h

private theorem vertical_match {G H G' H' : Type} [Fintype H] [Fintype H']
    (U : Matrix (LiftLabel G n) (LiftLabel H n) ℝ)
    (U' : Matrix (LiftLabel G' n) (LiftLabel H' n) ℝ)
    (V : Config H n) (V' : Config H' n) (a : LiftLabel H n) (a' : LiftLabel H' n)
    (x : LiftLabel G n) (x' : LiftLabel G' n) (ha : a.2 = a'.2)
    (hV : V a.1 = V' a'.1) (hU : ∀ η, U x (a.1, η) = U' x' (a'.1, η)) :
    (U *ᵥ pinVertical V (pinBasis a)) x = (U' *ᵥ pinVertical V' (pinBasis a')) x' := by
  rw [vertical_source, vertical_source]
  apply Finset.sum_congr rfl
  intro η _
  rw [hU η, hV, ha]

theorem source_single_glue {A : ℕ → ℝ} {F : FormClass}
    (hreg : D.grid.IsRegular A) (hform : IsForm F D.form)
    (hcov : D.grid.IsCovariance D.form D.covariance) (hRange : UncutRangeAtStep P.H)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hg : X.LiftGood D.grid D.strength D.nextStrength i (goodBlocks P.H P.x) q V)
    (a : LiftLabel Lattice n) (ha : (L : ℝ) * euclNorm a.1 ≤ 32 * P.H.s ^ 18)
    (τ : Bg.RotPlane n) :
    pinSource (D.kernel X i) q V (.inl (P.realOut a)) (P.x, τ) =
      pinSource D.uncut (P.Q q V) (P.W V) (.inl (P.auxOut a)) (P.H.A.proj P.v₀, τ) := by
  classical
  have hx : P.realSite P.v₀ = P.x := root_site P.H P.x
  change (D.kernel X i q V *ᵥ pinVertical V (pinBasis (P.realOut a))) (P.x, τ) =
    (D.uncut (P.Q q V) (P.W V) *ᵥ pinVertical (P.W V) (pinBasis (P.auxOut a)))
      (P.H.A.proj P.v₀, τ)
  have hw : (L : ℝ) * euclNorm a.1 ≤ 64 * P.H.s ^ 18 := ha.trans (by gcongr; norm_num)
  have hV : P.W V (P.H.B.proj a.1) = V (P.realCoarse a.1) :=
    P.H.readOutput P.Y V a.1 (P.coarse_small_row hw)
  apply vertical_match (D.kernel X i q V) (D.uncut (P.Q q V) (P.W V))
    V (P.W V) (P.realOut a) (P.auxOut a) (P.x, τ) (P.H.A.proj P.v₀, τ) rfl hV.symm
  intro η
  have he := P.kernel_value hreg hform hcov hRange P.offset_small ha q V hg τ η
  rw [hx] at he
  exact he

theorem comm_out_glue {A : ℕ → ℝ} {F : FormClass}
    (hreg : D.grid.IsRegular A) (hform : IsForm F D.form)
    (hcov : D.grid.IsCovariance D.form D.covariance) (hRange : UncutRangeAtStep P.H)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hg : X.LiftGood D.grid D.strength D.nextStrength i (goodBlocks P.H P.x) q V)
    (a b : LiftLabel Lattice n)
    (ha : (L : ℝ) * euclNorm a.1 ≤ 32 * P.H.s ^ 18)
    (hb : (L : ℝ) * euclNorm b.1 ≤ 32 * P.H.s ^ 18) (τ : Bg.RotPlane n) :
    (D.kernel X i q V *ᵥ pinComm (pinBasis (P.realOut a)) (pinBasis (P.realOut b))) (P.x, τ) =
      (D.uncut (P.Q q V) (P.W V) *ᵥ pinComm (pinBasis (P.auxOut a))
        (pinBasis (P.auxOut b))) (P.H.A.proj P.v₀, τ) := by
  classical
  have hx : P.realSite P.v₀ = P.x := root_site P.H P.x
  rw [comm_source, comm_source]
  have ha' : (L : ℝ) * euclNorm a.1 ≤ 64 * P.H.s ^ 18 := ha.trans (by gcongr; norm_num)
  have hb' : (L : ℝ) * euclNorm b.1 ≤ 64 * P.H.s ^ 18 := hb.trans (by gcongr; norm_num)
  have he : P.realCoarse a.1 = P.realCoarse b.1 ↔ P.H.B.proj a.1 = P.H.B.proj b.1 := by
    constructor
    · intro he
      rw [P.coarse_rep_inj ha' hb' he]
    · intro he
      have h₁ : P.H.B.lift (P.H.B.proj a.1) = a.1 := by
        apply square_lift_proj
        simpa [PatchContext.B, towerSide] using P.H.coarse_rep_small (P.coarse_small_row ha')
      have h₂ : P.H.B.lift (P.H.B.proj b.1) = b.1 := by
        apply square_lift_proj
        simpa [PatchContext.B, towerSide] using P.H.coarse_rep_small (P.coarse_small_row hb')
      rw [← h₁, he, h₂]
  by_cases h : P.realCoarse a.1 = P.realCoarse b.1
  · rw [ite_eq_left h, ite_eq_left (he.mp h)]
    apply Finset.sum_congr rfl
    intro η _
    have hh := P.kernel_value hreg hform hcov hRange P.offset_small ha q V hg τ η
    rw [hx] at hh
    exact congrArg (fun x : ℝ => x * liftPlaneCoord η
      (Bg.planeGenerator a.2 * Bg.planeGenerator b.2 - Bg.planeGenerator b.2 *
        Bg.planeGenerator a.2)) hh
  · rw [ite_eq_right h, ite_eq_right (mt he.mpr h)]

theorem comm_in_glue {A : ℕ → ℝ} {F : FormClass}
    (hreg : D.grid.IsRegular A) (hform : IsForm F D.form)
    (hcov : D.grid.IsCovariance D.form D.covariance) (hRange : UncutRangeAtStep P.H)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hg : X.LiftGood D.grid D.strength D.nextStrength i (goodBlocks P.H P.x) q V)
    (a b : LiftLabel Lattice n)
    (ha : (L : ℝ) * euclNorm a.1 ≤ 32 * P.H.s ^ 18)
    (hb : (L : ℝ) * euclNorm b.1 ≤ 32 * P.H.s ^ 18) (τ : Bg.RotPlane n) :
    pinComm (D.kernel X i q V *ᵥ pinBasis (P.realOut a))
      (D.kernel X i q V *ᵥ pinBasis (P.realOut b)) (P.x, τ) =
      pinComm (D.uncut (P.Q q V) (P.W V) *ᵥ pinBasis (P.auxOut a))
        (D.uncut (P.Q q V) (P.W V) *ᵥ pinBasis (P.auxOut b)) (P.H.A.proj P.v₀, τ) := by
  have hx : P.realSite P.v₀ = P.x := root_site P.H P.x
  have h (c : LiftLabel Lattice n) (hc : (L : ℝ) * euclNorm c.1 ≤ 32 * P.H.s ^ 18) :
      liftGenerator (D.kernel X i q V *ᵥ pinBasis (P.realOut c)) P.x =
      liftGenerator (D.uncut (P.Q q V) (P.W V) *ᵥ pinBasis (P.auxOut c))
        (P.H.A.proj P.v₀) := by
    unfold liftGenerator
    simp_rw [mul_basis]
    apply Finset.sum_congr rfl
    intro η _
    have hh := P.kernel_value hreg hform hcov hRange P.offset_small hc q V hg η c.2
    rw [hx] at hh
    exact congrArg (fun z : ℝ => z • Bg.planeGenerator η) hh
  unfold pinComm
  rw [h a ha, h b hb]

/-- Matching source labels give the same physical coefficient in every input plane. -/
theorem source_glue {A : ℕ → ℝ} {F : FormClass}
    (hreg : D.grid.IsRegular A) (hform : IsForm F D.form)
    (hcov : D.grid.IsCovariance D.form D.covariance)
    (hRange : UncutRangeAtStep P.H) (hOne : OneRangeAtStep D X i)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hg : X.LiftGood D.grid D.strength D.nextStrength i (goodBlocks P.H P.x) q V)
    (S : PinSource Lattice n) (hS : P.SourceSmall S) (τ : Bg.RotPlane n) :
    pinSource (D.kernel X i) q V (P.realSource S) (P.x, τ) =
      pinSource D.uncut (P.Q q V) (P.W V) (P.auxSource S) (P.H.A.proj P.v₀, τ) := by
  rcases S with a | ⟨a,b⟩
  · exact P.source_single_glue hreg hform hcov hRange q V hg a hS τ
  · obtain ⟨ha,hb⟩ := hS
    change pinBracket (D.kernel X i) (pinBasis (P.realOut a)) (pinBasis (P.realOut b))
      q V (P.x, τ) = pinBracket D.uncut (pinBasis (P.auxOut a)) (pinBasis (P.auxOut b))
      (P.Q q V) (P.W V) (P.H.A.proj P.v₀, τ)
    unfold pinBracket
    rw [P.along_glue hreg hform hcov hRange hOne q V hg a b ha hb,
      P.along_glue hreg hform hcov hRange hOne q V hg b a hb ha,
      P.comm_out_glue hreg hform hcov hRange q V hg a b ha hb,
      P.comm_in_glue hreg hform hcov hRange q V hg a b ha hb]

/-- A source absent from the short outgoing labels is beyond the lift range of every
receiving row in the common ball. -/
theorem uncovered_far (a : LiftLabel (X.Grp (i + 1)) n)
    (ha : ¬ ∃ b : LiftLabel Lattice n, (L : ℝ) * euclNorm b.1 ≤ 32 * P.H.s ^ 18 ∧
      P.realOut b = a) {v : Lattice} (hv : euclNorm v ≤ 4 * P.H.s ^ 18) :
    P.H.s ^ 18 < X.liftParentDist D.grid i (P.realSite v) a.1 := by
  by_contra! h
  have hproj : P.H.T.proj (v - P.v₀) = P.realSite v - P.x := by
    rw [← root_site P.H P.x]
    simp only [realSite, PatchContext.sourceSite, map_add, map_sub]
    abel
  have hn := euclNorm_add_le v (-P.v₀)
  rw [← sub_eq_add_neg, euclNorm_neg] at hn
  have hL := P.H.side_le_log.trans (by simpa using P.H.pow_mono 1 18 (by decide))
  have hdist : P.H.T.dist P.x (P.realSite v) ≤ 6 * P.H.s ^ 18 :=
    (ObsTorus.dist_le P.H.T hproj).trans (by linarith [offset_norm P.H P.x])
  have hp := parentDist_triangle X D.grid i P.H.coarse P.x (P.realSite v) a.1
  have hh := rootDist_le P.H P.x a.1
  obtain ⟨w, hw, he⟩ := ObsTorus.exists_shortest P.H.U P.Y a.1
  apply ha
  refine ⟨(w, a.2), ?_, Prod.ext ?_ rfl⟩
  · rw [he]
    linarith [pow_nonneg (by linarith [P.H.log] : 0 ≤ P.H.s) 18]
  · change P.H.U.proj (P.H.U.lift P.Y + w) = a.1
    rw [map_add, P.H.U.proj_lift, hw]
    abel

theorem uncovered_column (hOne : OneRangeAtStep D X i)
    (a : LiftLabel (X.Grp (i + 1)) n)
    (ha : ¬ ∃ b : LiftLabel Lattice n, (L : ℝ) * euclNorm b.1 ≤ 32 * P.H.s ^ 18 ∧
      P.realOut b = a) {v : Lattice} (hv : euclNorm v ≤ 4 * P.H.s ^ 18)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) (τ : Bg.RotPlane n) :
    D.kernel X i q V (P.realSite v, τ) a = 0 :=
  (hOne (P.realSite v, τ) a).1 (P.uncovered_far a ha hv) q V

theorem uncovered_site (a b : LiftLabel (X.Grp (i + 1)) n) (he : a.1 = b.1)
    (ha : ¬ ∃ c : LiftLabel Lattice n, (L : ℝ) * euclNorm c.1 ≤ 32 * P.H.s ^ 18 ∧
      P.realOut c = a) :
    ¬ ∃ c : LiftLabel Lattice n, (L : ℝ) * euclNorm c.1 ≤ 32 * P.H.s ^ 18 ∧
      P.realOut c = b := by
  rintro ⟨c, hc, h⟩
  exact ha ⟨(c.1,a.2), hc, Prod.ext ((congrArg Prod.fst h).trans he.symm) rfl⟩

/-- The bracket directional derivative vanishes when its driving or differentiated
label is outside the common outgoing read set. -/
theorem along_far (hOne : OneRangeAtStep D X i)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (a b : LiftLabel (X.Grp (i + 1)) n) (τ : Bg.RotPlane n)
    (h : (¬ ∃ c : LiftLabel Lattice n, (L : ℝ) * euclNorm c.1 ≤ 32 * P.H.s ^ 18 ∧
      P.realOut c = a) ∨ (¬ ∃ c : LiftLabel Lattice n, (L : ℝ) * euclNorm c.1 ≤
        32 * P.H.s ^ 18 ∧ P.realOut c = b)) :
    liftAlong (D.kernel X i) (pinBasis a) (fun r W =>
      (D.kernel X i r W *ᵥ pinBasis b) (P.x, τ)) q V = 0 := by
  rw [along_basis]
  have hx : P.realSite P.v₀ = P.x := root_site P.H P.x
  rcases h with ha | hb
  · have hf := P.uncovered_far a ha P.offset_small
    rw [hx] at hf
    rw [P.real_output_far hOne q V a b τ hf, add_zero]
    rw [P.sum_real _ (fun x hx => by rw [P.real_input_far hOne q V b x τ hx, mul_zero])]
    apply Finset.sum_eq_zero
    intro c hc
    rw [show D.kernel X i q V (P.realIn c) a = 0 from
      P.uncovered_column hOne a ha ((P.mem_fineLabels c).1 hc) q V c.2, zero_mul]
  · have hzero (q' : Config (X.Grp i) n) (V' : Config (X.Grp (i + 1)) n) :
        D.kernel X i q' V' (P.x, τ) b = 0 := by
      have hc := P.uncovered_column hOne b hb P.offset_small q' V' τ
      rwa [hx] at hc
    have hd (x : LiftLabel (X.Grp i) n) :
        liftBasisDeriv x (fun r => D.kernel X i r V (P.x, τ) b) q = 0 :=
      deriv_zero_of_const x q _ 0 (Filter.Eventually.of_forall fun _ => hzero _ _)
    have hd' : liftBasisDeriv a (fun W => D.kernel X i q W (P.x, τ) b) V = 0 :=
      deriv_zero_of_const a V _ 0 (Filter.Eventually.of_forall fun _ => hzero _ _)
    simp only [hd, hd', mul_zero, Finset.sum_const_zero, add_zero]

/-- A physical source outside the common outgoing read set gives zero at the root. -/
theorem source_far (hOne : OneRangeAtStep D X i)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (S : PinSource (X.Grp (i + 1)) n)
    (hS : ¬ ∃ S' : PinSource Lattice n, P.SourceSmall S' ∧ P.realSource S' = S)
    (τ : Bg.RotPlane n) :
    pinSource (D.kernel X i) q V S (P.x, τ) = 0 := by
  classical
  have hx : P.realSite P.v₀ = P.x := root_site P.H P.x
  rcases S with a | ⟨a,b⟩
  · have ha : ¬ ∃ c : LiftLabel Lattice n, (L : ℝ) * euclNorm c.1 ≤ 32 * P.H.s ^ 18 ∧
        P.realOut c = a := by
      rintro ⟨c, hc, he⟩
      exact hS ⟨.inl c, hc, congrArg Sum.inl he⟩
    change (D.kernel X i q V *ᵥ pinVertical V (pinBasis a)) (P.x, τ) = 0
    rw [vertical_source]
    apply Finset.sum_eq_zero
    intro η _
    have hz := P.uncovered_column hOne (a.1, η) (P.uncovered_site a _ rfl ha)
      P.offset_small q V τ
    rw [hx] at hz
    rw [hz, zero_mul]
  · have h : (¬ ∃ c : LiftLabel Lattice n, (L : ℝ) * euclNorm c.1 ≤ 32 * P.H.s ^ 18 ∧
        P.realOut c = a) ∨ (¬ ∃ c : LiftLabel Lattice n,
          (L : ℝ) * euclNorm c.1 ≤ 32 * P.H.s ^ 18 ∧ P.realOut c = b) := by
      by_contra! hn
      obtain ⟨⟨a', ha', hea⟩, ⟨b', hb', heb⟩⟩ := hn
      exact hS ⟨.inr (a',b'), ⟨ha',hb'⟩, congrArg Sum.inr (Prod.ext hea heb)⟩
    change pinBracket (D.kernel X i) (pinBasis a) (pinBasis b) q V (P.x, τ) = 0
    unfold pinBracket
    rw [P.along_far hOne q V a b τ h, P.along_far hOne q V b a τ h.symm,
      add_zero, sub_zero, comm_source]
    have hz (c : LiftLabel (X.Grp (i + 1)) n)
        (hc : ¬ ∃ d : LiftLabel Lattice n, (L : ℝ) * euclNorm d.1 ≤ 32 * P.H.s ^ 18 ∧
          P.realOut d = c) (η : Bg.RotPlane n) :
        D.kernel X i q V (P.x, η) c = 0 := by
      have hh := P.uncovered_column hOne c hc P.offset_small q V η
      rwa [hx] at hh
    have hc : (if a.1 = b.1 then ∑ η : Bg.RotPlane n, D.kernel X i q V (P.x, τ) (a.1, η) *
        liftPlaneCoord η (Bg.planeGenerator a.2 * Bg.planeGenerator b.2 -
          Bg.planeGenerator b.2 * Bg.planeGenerator a.2) else 0) = 0 := by
      split_ifs with he
      · apply Finset.sum_eq_zero
        intro η _
        have hh := h.elim (fun ha => P.uncovered_site a (a.1, η) rfl ha)
          (fun hb => P.uncovered_site b (a.1, η) he.symm hb)
        rw [hz _ hh τ, zero_mul]
      · rfl
    rw [hc, zero_sub, neg_eq_zero]
    have hgen (c : LiftLabel (X.Grp (i + 1)) n)
        (hc : ¬ ∃ d : LiftLabel Lattice n, (L : ℝ) * euclNorm d.1 ≤ 32 * P.H.s ^ 18 ∧
          P.realOut d = c) : liftGenerator (D.kernel X i q V *ᵥ pinBasis c) P.x = 0 := by
      unfold liftGenerator
      rw [mul_basis]
      apply Finset.sum_eq_zero
      intro η _
      change D.kernel X i q V (P.x, η) c • Bg.planeGenerator η = 0
      rw [hz c hc η]
      exact zero_smul ℝ (Bg.planeGenerator η)
    rcases h with ha | hb
    · simp [pinComm, hgen a ha, liftPlaneCoord, Bg.spinMatrix]
    · simp [pinComm, hgen b hb, liftPlaneCoord, Bg.spinMatrix]
