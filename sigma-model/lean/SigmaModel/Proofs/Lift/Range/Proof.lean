module

public import SigmaModel.Statements.Lift.One
public import SigmaModel.Proofs.Lift.Range.ChartSource
public import SigmaModel.Proofs.Lift.Range.CovarianceLocal
public import SigmaModel.Proofs.Lift.Range.InverseLocal
public import SigmaModel.Proofs.Lift.Range.AuxAction
public import SigmaModel.Proofs.Lift.Range.Scales
public import SigmaModel.Proofs.Lift.Equivariance.Completion

/-! LiftUncutRange, exact range and agreement of the uncut correction
(p.lift.one/construct, L4016–L4019, using the polynomial range argument L3950). -/

public section

open Filter
namespace SigmaModel.LiftRange

open Bg LiftUncut

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L}
variable {a : LiftLabel (Coarse D) n}

local notation "s" => Real.log D.strength
local notation "R" => baseRadius D
local notation "K" => inverseRadius D
local notation "cap" => correctionRadius D
local notation "ν" => blockRadius D (Prod.fst a)
local notation "ρ" => coordRadius (LiftStepData.chart D) (blockRadius D (Prod.fst a))

structure UncutData (D : LiftStepData n L) (a : LiftLabel (Coarse D) n) : Prop where
  geom : AuxGeometry D
  localData : ChartLocal D.chart (blockRadius D a.1) (baseRadius D)
  pos : ∀ V, (cov D V).PosDef
  Wjets : ∀ V, HasPolynomialJets (D.chart.perturbation V)
  fjets : ∀ V, HasPolynomialJets (source D V (Pi.single a 1))

namespace UncutData

variable (h : UncutData D a)

private theorem source_radius_zero : ν a.1 = 0 := by
  have hd : (auxCoarsePeriod D).dist a.1 a.1 = 0 := by
    apply le_antisymm _ (Tools.dist_nonneg _ _ _)
    simpa [euclNorm] using ObsTorus.dist_le (auxCoarsePeriod D) (z := 0)
      (x := a.1) (y := a.1) (by simp)
  simp [blockRadius, hd]

include h in
private theorem source_agree {V V' : Config (Coarse D) n}
    (hV : ∀ Y, ν Y ≤ cap + K → V Y = V' Y)
    (z z' : Coord D → ℝ) (hz : Set.EqOn z z' {j | ρ j ≤ 2 * R}) :
    source D V (Pi.single a 1) z = source D V' (Pi.single a 1) z' := by
  have hV' (Y : Coarse D) (hY : ν Y ≤ 2 * R) : V Y = V' Y :=
    hV Y (hY.trans (by linarith [source_le_correctionRadius D, inverseRadius_nonneg D]))
  have hh (z z' : Coord D → ℝ) (hz : Set.EqOn z z' {j | ρ j ≤ 2 * R}) :=
    joint_source_eq h.localData.action (pred D) a source_radius_zero
      (h.geom.pred_zero a.1) hV' hz
  unfold source
  exact congrArg₂ (· - ·) (hh z z' hz) (hh 0 0 (Set.eqOn_refl _ _))

include h in
private noncomputable def comparison (V V' : Config (Coarse D) n)
    (hV : ∀ Y, ν Y ≤ cap + K → V Y = V' Y) :
    InversePatch ρ K cap where
  P := cov D V
  Q := cov D V'
  m := mean D V
  m' := mean D V'
  W := D.chart.perturbation V
  W' := D.chart.perturbation V'
  pos := h.pos V
  pos' := h.pos V'
  jets := h.Wjets V
  jets' := h.Wjets V'
  nonneg := inverseRadius_nonneg D
  range := by
    intro i j hij
    have hh : 2 * (⌈s ^ 2⌉₊ : ℝ) * R < |ρ i - ρ j| := by
      unfold inverseRadius at hij
      linarith [le_abs_self (ρ i - ρ j), AuxGeometry.radius_nonneg (D := D)]
    exact ⟨h.localData.matrix.covariance_range s D.upper V i j hh,
      h.localData.matrix.covariance_range s D.upper V' i j hh⟩
  cov_eq := by
    intro i j hi _
    exact h.localData.matrix.covariance_row_eq s D.upper i j
      (fun Y hY => hV Y (by unfold inverseRadius; linarith))
  mean_eq := by
    intro i hi
    exact h.localData.matrix.mean_eq s D.upper i
      (fun Y hY => hV Y (by unfold inverseRadius; linarith))
  score_eq := by
    intro i hi z z' hz
    let H : ScoreContext D.chart ν R i V V' z z' :=
      ⟨h.localData, fun Y hY => hV Y (by
        linarith [base_le_inverseRadius D, inverseRadius_nonneg D]),
        fun j hj => hz (by
          change ρ j ≤ ρ i + R at hj
          change ρ j ≤ ρ i + K
          linarith [base_le_inverseRadius D])⟩
    exact H.score_eq ((h.Wjets V).1.differentiable (by simp))
      ((h.Wjets V').1.differentiable (by simp))

include h in
private theorem velocity_agree {q q' : Config (Fine D) n} {V V' : Config (Coarse D) n}
    (hq : ∀ x, ν (D.chart.parent x) ≤ cap → q x = q' x)
    (hV : ∀ Y, ν Y ≤ cap + K → V Y = V' Y) (i : Coord D) :
    velocity D V (Pi.single a 1) (D.chart.coordinates q V) i =
      velocity D V' (Pi.single a 1) (D.chart.coordinates q' V') i ∧
    (cap < ρ i → velocity D V (Pi.single a 1) (D.chart.coordinates q V) i = 0) := by
  let H := h.comparison V V' hV
  have hz : Set.EqOn (D.chart.coordinates q V) (D.chart.coordinates q' V')
      {j | ρ j ≤ cap} := by
    intro j hj
    exact coordinates_eq D.chart j (hq j.1 hj)
      (hV _ (by change ρ j ≤ cap at hj; linarith [inverseRadius_nonneg D]))
  exact H.inverse_agree (h.fjets V) (h.fjets V') (h.source_agree hV) D.order
    (r := 2 * R) (by rfl) _ _ hz i

include h in
theorem correction_zero (q : Config (Fine D) n) (V : Config (Coarse D) n)
    (x : LiftLabel (Fine D) n) (hx : cap < ν (D.chart.parent x.1)) :
    D.uncutCorrection q V x a = 0 := by
  let w := velocity D V (Pi.single a 1) (D.chart.coordinates q V)
  have hw (j : Fin n) : w (x.1, j) = 0 :=
    (h.velocity_agree (q := q) (q' := q) (V := V) (V' := V)
      (fun _ _ => rfl) (fun _ _ => rfl) (x.1, j)).2 hx
  change chartPush D.chart q V w x = 0
  calc
    _ = chartPush D.chart q V 0 x := by
      unfold chartPush horizontalCoords chartVelocity
      rw [openRead_fderiv_eq D.chart x.1 (V := V) (V' := V)
        (z := D.chart.coordinates q V) (z' := D.chart.coordinates q V)
        (w := w) (w' := 0) rfl (fun _ => rfl) hw]
    _ = 0 := congrFun (chartPush_zero D.chart q V) x

include h in
theorem correction_agree (q q' : Config (Fine D) n) (V V' : Config (Coarse D) n)
    (x : LiftLabel (Fine D) n)
    (hq : ∀ x, ν (D.chart.parent x) ≤ cap → q x = q' x)
    (hV : ∀ Y, ν Y ≤ cap + K → V Y = V' Y) :
    D.uncutCorrection q V x a = D.uncutCorrection q' V' x a := by
  by_cases hx : ν (D.chart.parent x.1) ≤ cap
  · let w := velocity D V (Pi.single a 1) (D.chart.coordinates q V)
    let w' := velocity D V' (Pi.single a 1) (D.chart.coordinates q' V')
    have hw (j : Fin n) : w (x.1, j) = w' (x.1, j) :=
      (h.velocity_agree hq hV (x.1, j)).1
    have hq₀ := hq x.1 hx
    have hV₀ := hV (D.chart.parent x.1) (by linarith [inverseRadius_nonneg D])
    have hz (j : Fin n) :
        D.chart.coordinates q V (x.1, j) = D.chart.coordinates q' V' (x.1, j) :=
      coordinates_eq D.chart _ hq₀ hV₀
    change chartPush D.chart q V w x = chartPush D.chart q' V' w' x
    unfold chartPush horizontalCoords chartVelocity
    rw [hq₀, openRead_fderiv_eq D.chart x.1 hV₀ hz hw]
  · rw [h.correction_zero q V x (lt_of_not_ge hx),
      h.correction_zero q' V' x (lt_of_not_ge hx)]

end UncutData

private theorem uncut_data (h : AuxGeometry D) {F : FormClass} {A : ℕ → ℝ}
    {σpoly : ℕ → ℕ → ℝ} {Bpoly : ℝ}
    (hn : 3 ≤ n) (hg : D.grid.IsRegular A) (hf : IsForm F D.form)
    (hcoef : CoefBound (D.rules.poly D.level) σpoly Bpoly)
    (hrem : ContDiff ℝ (⊤ : ENat) D.remainder)
    (hb : 1 ≤ D.strength) (hsmall : 2 * spinNoise D.strength * s ^ 60 < 1 / 2)
    (hpos : ∀ V, (cov D V).PosDef) (a : LiftLabel (Coarse D) n) : UncutData D a := by
  obtain ⟨f, hf', htrace⟩ := joint_extension D hn hg hf hcoef hrem (by linarith [h.log]) hb
  have hg₀ : 0 ≤ spinNoise D.strength := by unfold spinNoise; positivity
  have hs₀ : 1 ≤ s := by linarith [h.log]
  have hsmall' : spinNoise D.strength * (2 * (s ^ 3) ^ 20) < 1 := by
    rw [← pow_mul, show 3 * 20 = (60 : ℕ) by decide]
    linarith
  let hmat : ChartStencil D.chart (blockRadius D a.1) R :=
    ⟨AuxGeometry.radius_nonneg, h.kinetic_zero a.1, h.avg_zero⟩
  exact ⟨h, ⟨hmat, joint_local h a.1 (by omega) hg hf⟩, hpos,
    fun V => perturbation_jets D.chart V hg₀ hs₀ hsmall' f hf' htrace,
    fun V => source_jets D V (Pi.single a 1) hg₀ hs₀ hsmall' f hf' htrace⟩

end SigmaModel.LiftRange

namespace SigmaModel

open LiftRange LiftUncut

theorem LiftUncutRange.proof : LiftUncutRange.Stmt := by
  classical
  intro n hn L _ hL φ A F σpoly Bpoly d Cjet J
  have ht : ∀ᶠ b : ℝ in atTop, Real.exp 1 < b ∧ 1 ≤ b ∧ 2 ≤ Real.log b ∧
      (L : ℝ) ≤ Real.log b ∧ 4000 * ((J : ℝ) + 2) ≤ Real.log b ∧
      2 * spinNoise b * Real.log b ^ 60 < 1 / 2 := by
    filter_upwards [eventually_gt_atTop (Real.exp 1), eventually_ge_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (2 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (L : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (4000 * ((J : ℝ) + 2)),
      LiftChartBounds.eventually_clip_small] with b h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 ht
  refine ⟨b₀, (hb₀ b₀ le_rfl).1, ?_⟩
  intro D hb hJ hlocal hpos
  obtain ⟨_, hb₁, hs, hsL, hsJ, hsmall⟩ := hb₀ D.strength hb
  obtain ⟨hgrid, hreg, hform, _, hcoef, _, hrem, _, _⟩ := hlocal
  have hcoarse : (auxFinePeriod D).IsCoarse D.grid (auxCoarsePeriod D) := by
    exact LiftOneProof.aux_coarse D hgrid
  have hside : D.grid.side = L := by rw [hgrid]; rfl
  let h : AuxGeometry D := ⟨hreg.lawful, hcoarse, hside, hs⟩
  have hfit := correction_fits D (by rwa [hside]) (by rwa [hJ])
  dsimp only
  intro a x
  let H := uncut_data h hn hreg hform hcoef hrem hb₁ hsmall hpos a
  refine ⟨?_, ?_⟩
  · intro hx q V
    apply H.correction_zero
    have hh := h.parentDist_le_radius a.1 x.1
    linarith [inverseRadius_nonneg D]
  · intro e q q' V V' _ _ hq hV
    apply H.correction_agree q q' V V' x
    · intro y hy
      apply hq
      have hh := h.parentDist_le_radius a.1 y
      change (liftAux L D.strength).liftParentDist D.grid 0 y a.1 ≤
        Real.log D.strength ^ 11
      linarith [inverseRadius_nonneg D]
    · intro Z hZ
      apply hV
      change (L : ℝ) * (auxCoarsePeriod D).dist Z a.1 ≤ Real.log D.strength ^ 11
      have he : blockRadius D a.1 Z = (L : ℝ) * (auxCoarsePeriod D).dist Z a.1 := by
        unfold blockRadius
        rw [hside]
      rw [← he]
      linarith [Nat.cast_nonneg (α := ℝ) D.grid.side]

end SigmaModel

