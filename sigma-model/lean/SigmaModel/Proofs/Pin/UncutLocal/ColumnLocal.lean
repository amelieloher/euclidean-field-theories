module

public import SigmaModel.Proofs.Pin.UncutLocal.Source
public import SigmaModel.Proofs.Lift.Range.Proof

/-! Column support and agreement in the raw parent coordinates, L4517–L4522.
The radius is measured between parent centres. -/

public section

open scoped Matrix
namespace SigmaModel.PinUncutLocal

open LiftRange LiftUncut Bg

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L}

structure LocalData (D : LiftStepData n L) : Prop where
  geom : AuxGeometry D
  stencil : ∀ Y : Coarse D, ChartLocal D.chart (blockRadius D Y) (baseRadius D)
  pos : ∀ V, (cov D V).PosDef
  Wjets : ∀ V, HasPolynomialJets (D.chart.perturbation V)
  fjets : ∀ V (a : LiftLabel (Coarse D) n), HasPolynomialJets (source D V (Pi.single a 1))

theorem localData (h : AuxGeometry D) {F : FormClass} {A : ℕ → ℝ}
    {σpoly : ℕ → ℕ → ℝ} {Bpoly : ℝ}
    (hn : 3 ≤ n) (hg : D.grid.IsRegular A) (hf : IsForm F D.form)
    (hcoef : CoefBound (D.rules.poly D.level) σpoly Bpoly)
    (hrem : ContDiff ℝ (⊤ : ENat) D.remainder)
    (hb : 1 ≤ D.strength)
    (hsmall : 2 * spinNoise D.strength * Real.log D.strength ^ 60 < 1 / 2)
    (hpos : ∀ V, (cov D V).PosDef) : LocalData D := by
  classical
  obtain ⟨f, hf', htrace⟩ := joint_extension D hn hg hf hcoef hrem (by linarith [h.log]) hb
  have hg₀ : 0 ≤ spinNoise D.strength := by unfold spinNoise; positivity
  have hs₀ : 1 ≤ Real.log D.strength := by linarith [h.log]
  have hsmall' : spinNoise D.strength * (2 * (Real.log D.strength ^ 3) ^ 20) < 1 := by
    rw [← pow_mul, show 3 * 20 = (60 : ℕ) by decide]
    linarith
  exact ⟨h, fun Y => ⟨⟨AuxGeometry.radius_nonneg, h.kinetic_zero Y, h.avg_zero⟩,
    joint_local h Y (by omega) hg hf⟩, hpos,
    fun V => perturbation_jets D.chart V hg₀ hs₀ hsmall' f hf' htrace,
    fun V a => source_jets D V (Pi.single a 1) hg₀ hs₀ hsmall' f hf' htrace⟩

@[expose] noncomputable def fineBall (D : LiftStepData n L) (Y : Coarse D) (r : ℝ) : Set (Fine D) :=
  {x | blockRadius D Y (D.chart.parent x) ≤ r}

@[expose] noncomputable def parentBall (D : LiftStepData n L) (Y : Coarse D)
    (r : ℝ) : Set (Coarse D) :=
  {Z | blockRadius D Y Z ≤ r}

theorem radius_symm (D : LiftStepData n L) (Y Z : Coarse D) :
    blockRadius D Y Z = blockRadius D Z Y := by
  unfold blockRadius
  rw [Tools.dist_symm]

theorem radius_triangle (D : LiftStepData n L) (Y Z W : Coarse D) :
    blockRadius D Y W ≤ blockRadius D Y Z + blockRadius D Z W := by
  unfold blockRadius
  rw [← mul_add, add_comm]
  exact mul_le_mul_of_nonneg_left (Tools.dist_triangle _ _ _ _) (by positivity)

theorem radius_self (D : LiftStepData n L) (Y : Coarse D) : blockRadius D Y Y = 0 := by
  have he : (auxCoarsePeriod D).dist Y Y = 0 := by
    apply le_antisymm _ (Tools.dist_nonneg _ _ _)
    simpa [euclNorm] using ObsTorus.dist_le (auxCoarsePeriod D) (z := 0)
      (x := Y) (y := Y) (by simp)
  simp [blockRadius, he]

theorem radius_nonneg (D : LiftStepData n L) (Y Z : Coarse D) :
    0 ≤ blockRadius D Y Z := mul_nonneg (by positivity) (Tools.dist_nonneg _ _ _)

theorem column_patch (h : LocalData D) (r : ℝ)
    (hr : correctionRadius D + inverseRadius D ≤ r) (a : LiftLabel (Coarse D) n) :
    ColumnPatch D.uncut a (fineBall D a.1 r) (parentBall D a.1 r) := by
  classical
  let H : UncutData D a := ⟨h.geom, h.stencil a.1, h.pos, h.Wjets, fun V => h.fjets V a⟩
  have hr₀ := inverseRadius_nonneg D
  have hbase := base_le_inverseRadius D
  have hb₀ : 0 ≤ baseRadius D := AuxGeometry.radius_nonneg
  have hcor := source_le_correctionRadius D
  constructor
  · intro q V x hx
    have hx' : r < blockRadius D a.1 (D.chart.parent x.1) := lt_of_not_ge hx
    have hp : pred D x.1 a.1 = 0 := h.geom.pred_zero a.1 x.1 (by linarith)
    have hcorr := H.correction_zero q V x (by linarith)
    simp [LiftStepData.uncut, LiftStepData.chartPrediction, Matrix.add_apply,
      liftPlaneKernel, show foldKernel (auxFinePeriod D).lift (auxCoarsePeriod D).proj
        (liftTruncatedPred D.grid D.covariance (Real.log D.strength)) x.1 a.1 = 0 from hp, hcorr]
  · intro q q' V V' hq hV x
    have hcorr := H.correction_agree q q' V V' x
      (fun y hy => hq (show blockRadius D a.1 (D.chart.parent y) ≤ r by linarith))
      (fun Y hY => hV (show blockRadius D a.1 Y ≤ r by linarith))
    simp only [LiftStepData.uncut, Matrix.add_apply, hcorr]
    rfl

@[expose] def sourceAnchor {G : Type} (S : PinSource G n) : G :=
  match S with
  | .inl a => a.1
  | .inr (a, _) => a.1

@[expose] noncomputable def sourceSpan (D : LiftStepData n L) (S : PinSource (Coarse D) n) : ℝ :=
  match S with
  | .inl _ => 0
  | .inr (a,b) => blockRadius D a.1 b.1

structure SourcePatch (D : LiftStepData n L) (S : PinSource (Coarse D) n) (r : ℝ) : Prop where
  support : ∀ q V x, x.1 ∉ fineBall D (sourceAnchor S) r → pinSource D.uncut q V S x = 0
  agree : ∀ q q' V V', Set.EqOn q q' (fineBall D (sourceAnchor S) r) →
    Set.EqOn V V' (parentBall D (sourceAnchor S) r) →
    pinSource D.uncut q V S = pinSource D.uncut q' V' S

theorem source_patch (h : LocalData D) (r : ℝ)
    (hr : correctionRadius D + inverseRadius D ≤ r) (hr₀ : 0 ≤ r)
    (S : PinSource (Coarse D) n) (hs : sourceSpan D S ≤ 2 * r) :
    SourcePatch D S (3 * r) := by
  rcases S with a | ⟨a,b⟩
  · have hp (τ : RotPlane n) :
        ColumnPatch D.uncut (a.1,τ) (fineBall D a.1 (3*r)) (parentBall D a.1 (3*r)) :=
      column_patch h (3*r) (by linarith) _
    have he : a.1 ∈ parentBall D a.1 (3*r) := by
      change blockRadius D a.1 a.1 ≤ 3*r
      rw [radius_self]
      linarith
    exact ⟨(vertical_source_patch a he hp).1, (vertical_source_patch a he hp).2⟩
  · have ha (τ : RotPlane n) :
        ColumnPatch D.uncut (a.1,τ) (fineBall D a.1 (3*r)) (parentBall D a.1 (3*r)) :=
      column_patch h (3*r) (by linarith) _
    have hb (τ : RotPlane n) :
        ColumnPatch D.uncut (b.1,τ) (fineBall D a.1 (3*r)) (parentBall D a.1 (3*r)) := by
      apply (column_patch h r hr (b.1,τ)).mono
      · intro x hx
        change blockRadius D b.1 (D.chart.parent x) ≤ r at hx
        change blockRadius D a.1 (D.chart.parent x) ≤ 3*r
        have ht := radius_triangle D a.1 b.1 (D.chart.parent x)
        change blockRadius D a.1 b.1 ≤ 2*r at hs
        linarith
      · intro Y hY
        change blockRadius D b.1 Y ≤ r at hY
        change blockRadius D a.1 Y ≤ 3*r
        have ht := radius_triangle D a.1 b.1 Y
        change blockRadius D a.1 b.1 ≤ 2*r at hs
        linarith
    exact ⟨(bracket_source_patch a b ha hb).1, (bracket_source_patch a b ha hb).2⟩

theorem distant_source_zero (h : LocalData D) (r : ℝ)
    (hr : correctionRadius D + inverseRadius D ≤ r) (hr₀ : 0 ≤ r)
    (S : PinSource (Coarse D) n) (hs : 2 * r < sourceSpan D S) :
    ∀ q V, pinSource D.uncut q V S = 0 := by
  rcases S with a | ⟨a,b⟩
  · change 2*r < 0 at hs
    linarith
  · change 2*r < blockRadius D a.1 b.1 at hs
    apply bracket_disjoint a b (column_patch h r hr a) (column_patch h r hr b)
    · apply Set.disjoint_left.mpr
      intro x hx hx'
      change blockRadius D a.1 (D.chart.parent x) ≤ r at hx
      change blockRadius D b.1 (D.chart.parent x) ≤ r at hx'
      have ht := radius_triangle D a.1 (D.chart.parent x) b.1
      rw [radius_symm D (D.chart.parent x) b.1] at ht
      linarith
    · intro ha
      change blockRadius D b.1 a.1 ≤ r at ha
      rw [radius_symm] at ha
      linarith
    · intro hb
      change blockRadius D a.1 b.1 ≤ r at hb
      linarith
    · intro he
      rw [he, radius_self] at hs
      linarith

theorem chartSource_support {S : PinSource (Coarse D) n} {r : ℝ}
    (h : SourcePatch D S r) (V : Config (Coarse D) n) (z : Coord D → ℝ) (i : Coord D)
    (hi : r < blockRadius D (sourceAnchor S) (D.chart.parent i.1)) :
    D.pinChartSource V S z i = 0 := by
  unfold LiftStepData.pinChartSource
  have hz : liftGenerator (pinSource D.uncut (D.chart.read V z) V S) i.1 = 0 := by
    unfold liftGenerator
    apply Finset.sum_eq_zero
    intro τ _
    rw [h.support _ _ (i.1,τ) (not_le.mpr hi)]
    exact zero_smul ℝ (Bg.planeGenerator τ)
  rw [hz]
  simp [Bg.spinProj]

theorem chartSource_agree {S : PinSource (Coarse D) n} {r : ℝ}
    (h : SourcePatch D S r) (V V' : Config (Coarse D) n) (z z' : Coord D → ℝ)
    (hV : Set.EqOn V V' (parentBall D (sourceAnchor S) r))
    (hz : Set.EqOn z z' {i | coordRadius D.chart (blockRadius D (sourceAnchor S)) i ≤ r}) :
    D.pinChartSource V S z = D.pinChartSource V' S z' := by
  have hq : Set.EqOn (D.chart.read V z) (D.chart.read V' z')
      (fineBall D (sourceAnchor S) r) := by
    intro x hx
    exact read_eq D.chart x (hV hx) (fun j => hz (show
      coordRadius D.chart (blockRadius D (sourceAnchor S)) (x,j) ≤ r from hx))
  funext i
  by_cases hi : blockRadius D (sourceAnchor S) (D.chart.parent i.1) ≤ r
  · unfold LiftStepData.pinChartSource
    rw [h.agree _ _ _ _ hq hV, hq (show i.1 ∈ fineBall D (sourceAnchor S) r from hi),
      hV (show D.chart.parent i.1 ∈ parentBall D (sourceAnchor S) r from hi)]
  · rw [chartSource_support h V z i (lt_of_not_ge hi),
      chartSource_support h V' z' i (lt_of_not_ge hi)]

end SigmaModel.PinUncutLocal

