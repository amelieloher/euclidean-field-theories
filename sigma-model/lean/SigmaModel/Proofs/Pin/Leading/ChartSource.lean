module

public import SigmaModel.Proofs.Pin.Leading.WideSource
public import SigmaModel.Proofs.Pin.Leading.Frame
public import SigmaModel.Proofs.Lift.UncutEquivariance.ChartJets
import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.Geometry

/-! PinTensorLeading, L4407–L4411 and L4474–L4477. Polynomial jets of the
extended input source and a uniform strength bound on its values. -/

public section

namespace SigmaModel.PinLeading

open Bg LiftUncutSmoothProof LiftFlatScore LiftFlatProof LiftFlat LiftVelocity
open scoped Matrix RealInnerProductSpace

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

structure OutputReady (e : Sph n) (V : Config (LiftFlatScore.Coarse D) n) : Prop where
  positive : ∀ y, 0 < inner ℝ (e : Amb n) (V y : Amb n)
  small : ∀ y, ‖spinProj (e : Amb n) (V y : Amb n)‖ ≤ 1/2
  coord : ‖(fun i : D.OutputCoord => ((spinNoise D.strength)⁻¹ •
    spinProj (e : Amb n) (V i.1 : Amb n) : Amb n) i.2)‖ < radius D

theorem output_ready (hr : ChartReady D) (e : Sph n) (w : D.OutputCoord → ℝ)
    (hw : ‖w‖ ≤ Real.log D.strength ^ (45 : ℕ))
    (hn : (n : ℝ) * Real.log D.strength ^ (45 : ℕ) < radius D) :
    OutputReady D e (D.chart.outputAt e w) := by
  let g := spinNoise D.strength
  let V := D.chart.outputAt e w
  have hg := noise_pos hr
  have hscale : g * radius D < 1/2 := by
    calc
      _ < (8*(n+2:ℝ))⁻¹ := hr.scale_small
      _ ≤ (2:ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      _ = _ := by norm_num
  have hp (y : LiftFlatScore.Coarse D) : ‖spinProj e (coordinatesAt w y)‖ < radius D :=
    ((projection_norm e _).trans ((site_norm_le w y).trans
      (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)))).trans_lt hn
  have hg' (y : LiftFlatScore.Coarse D) : |g| * ‖spinProj e (coordinatesAt w y)‖ < 1/2 := by
    rw [abs_of_pos hg]
    exact ((mul_lt_mul_of_pos_left (hp y) hg).trans hscale)
  have hgraph (y : LiftFlatScore.Coarse D) :=
    output_graph D.chart e w y ((hg' y).le.trans (by norm_num))
  have hproj (y : LiftFlatScore.Coarse D) : spinProj (e : Amb n) (V y : Amb n) =
      g • spinProj e (coordinatesAt w y) := by
    change spinProj (e : Amb n) (D.chart.outputAt e w y : Amb n) = _
    rw [hgraph y]
    unfold spinProj
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      show inner ℝ (e : Amb n) (coordinatesAt w y -
        inner ℝ (e : Amb n) (coordinatesAt w y) • (e : Amb n)) = 0 from
        ZonalWeighted.height_proj e _, mul_zero, add_zero,
      real_inner_self_eq_norm_sq, show ‖(e : Amb n)‖ = 1 by simp,
      one_pow, mul_one]
    abel
  refine ⟨?_,?_,?_⟩
  · intro y
    rw [hgraph y, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      show inner ℝ (e : Amb n) (spinProj (e : Amb n) (coordinatesAt w y)) = 0 from
        ZonalWeighted.height_proj e _, mul_zero, add_zero, real_inner_self_eq_norm_sq]
    rw [show ‖(e : Amb n)‖ = 1 by simp, one_pow, mul_one]
    unfold graphHeight
    apply Real.sqrt_pos.2
    change 0 < 1 - g^2 * ‖spinProj e (coordinatesAt w y)‖^2
    rw [← mul_pow]
    have h := hg' y
    rw [abs_of_pos (show 0 < g from hg)] at h
    nlinarith [mul_nonneg (show 0 ≤ g from hg.le)
      (norm_nonneg (spinProj e (coordinatesAt w y)))]
  · intro y
    rw [hproj, norm_smul, Real.norm_of_nonneg hg.le]
    have hh := (hg' y).le
    rw [abs_of_pos (show 0 < g from hg)] at hh
    exact hh
  · have hbound (y : LiftFlatScore.Coarse D) : ‖(g⁻¹ • spinProj e (V y : Amb n) : Amb n)‖ ≤
        n * Real.log D.strength ^ (45 : ℕ) := by
      rw [hproj, smul_smul, inv_mul_cancel₀ hg.ne', one_smul]
      exact (projection_norm e _).trans ((site_norm_le w y).trans
        (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)))
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity [hr.hs])).mpr
      fun i => (PiLp.norm_apply_le _ i.2).trans (hbound i.1)) hn

/-- The compact set of possible clipped inputs. -/
def clipSet (V : Config (LiftFlatScore.Coarse D) n) : Set (LiftFlatScore.Fine D → Amb n) :=
  Metric.closedBall 0 (2 * radius D) ∩
    {u | ∀ x, inner ℝ (V (D.chart.parent x) : Amb n) (u x) = 0}

theorem compact_clipSet (V : Config (LiftFlatScore.Coarse D) n) : IsCompact (clipSet D V) := by
  apply (isCompact_closedBall _ _).inter_right
  rw [show {u : LiftFlatScore.Fine D → Amb n | ∀ x,
      inner ℝ (V (D.chart.parent x) : Amb n) (u x) = 0} =
      ⋂ x : LiftFlatScore.Fine D,
        {u | inner ℝ (V (D.chart.parent x) : Amb n) (u x) = 0} by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]]
  exact isClosed_iInter fun x => isClosed_eq (continuous_const.inner (continuous_apply x))
    continuous_const

theorem clip_mem (hr : ChartReady D) (V : Config (LiftFlatScore.Coarse D) n)
    (z : D.InputCoord → ℝ) :
    D.chart.clip V z ∈ clipSet D V := by
  constructor
  · rw [Metric.mem_closedBall, dist_zero_right]
    have hR : 0 ≤ 2*radius D := by unfold radius; positivity [hr.hs]
    apply (pi_norm_le_iff_of_nonneg hR).mpr
    intro x
    have h := (SpinOutput.clip_properties (V (D.chart.parent x))
      (pow_pos (zero_lt_one.trans_le hr.hs) 3)).2.1 (spinChartProject (V (D.chart.parent x)) z x)
    change ‖spinChartClip (Real.log D.strength ^ 3)
      (spinChartProject (V (D.chart.parent x)) z x)‖ ≤ 2*radius D
    simpa only [radius, ← pow_mul, show 3*20 = (60 : ℕ) by decide] using h
  · intro x
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (spinChartClip (Real.log D.strength ^ 3)
        (spinChartProject (V (D.chart.parent x)) z x)).property

@[expose] def readGraph (V : Config (LiftFlatScore.Coarse D) n)
    (u : LiftFlatScore.Fine D → Amb n) : LiftFlatScore.Fine D → Amb n :=
  fun x => Real.sqrt (1 - ‖spinNoise D.strength • u x‖ ^ 2) • (V (D.chart.parent x) : Amb n) +
    spinNoise D.strength • u x

omit [NeZero L] in
theorem clip_small (hr : ChartReady D) :
    spinNoise D.strength * (2 * radius D) < 1/2 := by
  have hδ : (8*(n+2:ℝ))⁻¹ ≤ (16:ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h := hr.scale_small.trans_le hδ
  change spinNoise D.strength * radius D < _ at h
  norm_num at h
  linarith

theorem readGraph_smooth (hr : ChartReady D) (V : Config (LiftFlatScore.Coarse D) n)
    (u : LiftFlatScore.Fine D → Amb n) (hu : u ∈ clipSet D V) :
    ContDiffAt ℝ (⊤ : ENat) (readGraph D V) u := by
  apply contDiffAt_pi.mpr
  intro x
  let f : (LiftFlatScore.Fine D → Amb n) → Amb n := fun u => spinNoise D.strength • u x
  have hf : ContDiff ℝ (⊤ : ENat) f := by fun_prop
  have hn : ‖f u‖ < 1 := by
    rw [show f u = spinNoise D.strength • u x from rfl, norm_smul,
      Real.norm_of_nonneg (noise_pos hr).le]
    have hR : 0 ≤ 2*radius D := by unfold radius; positivity [hr.hs]
    have hnorm : ‖u‖ ≤ 2*radius D := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hu.1
    have hx := (pi_norm_le_iff_of_nonneg hR).mp hnorm x
    exact (mul_le_mul_of_nonneg_left hx (noise_pos hr).le).trans_lt
      ((clip_small D hr).trans (by norm_num))
  exact (((contDiffAt_const.sub (hf.contDiffAt.norm_sq ℝ)).sqrt
    (by nlinarith [norm_nonneg (f u)] : 1 - ‖f u‖^2 ≠ 0)).smul
      contDiffAt_const).add hf.contDiffAt

theorem graph_read (hr : ChartReady D) (V : Config (LiftFlatScore.Coarse D) n)
    (z : D.InputCoord → ℝ) :
    readGraph D V (D.chart.clip V z) = ambientConfig (D.chart.read V z) := by
  funext x
  have hsmall : spinNoise D.strength * (2 * (Real.log D.strength ^ 3)^20) < 1 := by
    rw [← pow_mul, show 3*20 = (60 : ℕ) by decide]
    exact (clip_small D hr).trans (by norm_num)
  have h := (SpinOutput.chart_point_graph (V (D.chart.parent x)) (noise_pos hr).le
    (pow_pos (zero_lt_one.trans_le hr.hs) 3) hsmall).1
    (spinChartProject (V (D.chart.parent x)) z x)
  exact h.symm

theorem graph_wide (hr : ChartReady D) (e : Sph n) (V : Config (LiftFlatScore.Coarse D) n)
    (hV : OutputReady D e V) (u : LiftFlatScore.Fine D → Amb n) (hu : u ∈ clipSet D V) :
    ∃ q : Config (LiftFlatScore.Fine D) n, ambientConfig q = readGraph D V u ∧
      WidePair D e (Sum.elim q V) := by
  let g := spinNoise D.strength
  have hg := noise_pos hr
  have hu' (x : LiftFlatScore.Fine D) : ‖u x‖ ≤ 2 * radius D :=
    (pi_norm_le_iff_of_nonneg (by unfold radius; positivity [hr.hs])).mp
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hu.1) x
  have hsmall (x : LiftFlatScore.Fine D) : ‖g • u x‖ < 1/2 := by
    rw [norm_smul, Real.norm_of_nonneg hg.le]
    exact (mul_le_mul_of_nonneg_left (hu' x) hg.le).trans_lt (clip_small D hr)
  let v (x : LiftFlatScore.Fine D) : SpinTangent (V (D.chart.parent x)) :=
    ⟨g • u x, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (by rw [real_inner_smul_right, hu.2 x, mul_zero])⟩
  have hnorm (x : LiftFlatScore.Fine D) : ‖readGraph D V u x‖ = 1 :=
    SpinOutput.norm_graph _ (v x) ((hsmall x).le.trans (by norm_num))
  let q : Config (LiftFlatScore.Fine D) n := fun x =>
    ⟨readGraph D V u x, mem_sphere_zero_iff_norm.mpr (hnorm x)⟩
  have hq (x : LiftFlatScore.Fine D) :
      0 < inner ℝ (V (D.chart.parent x) : Amb n) (q x : Amb n) := by
    change 0 < inner ℝ (V (D.chart.parent x) : Amb n) (readGraph D V u x)
    rw [readGraph, inner_add_right, real_inner_smul_right, real_inner_smul_right, hu.2 x,
      mul_zero, add_zero, real_inner_self_eq_norm_sq,
      show ‖(V (D.chart.parent x) : Amb n)‖ = 1 by simp, one_pow, mul_one]
    exact Real.sqrt_pos.2 (by nlinarith [hsmall x, norm_nonneg (g • u x)])
  have hpr (x : LiftFlatScore.Fine D) :
      spinProj (V (D.chart.parent x) : Amb n) (q x : Amb n) = g • u x := by
    change spinProj (V (D.chart.parent x) : Amb n) (readGraph D V u x) = _
    unfold readGraph spinProj
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hu.2 x,
      mul_zero, add_zero, real_inner_self_eq_norm_sq,
      show ‖(V (D.chart.parent x) : Amb n)‖ = 1 by simp, one_pow, mul_one]
    abel
  refine ⟨q, rfl, ⟨hV.positive,hq,hV.coord,hV.small,?_⟩⟩
  intro x
  change ‖shortestRotation (V (D.chart.parent x)) e
    (spinProj (V (D.chart.parent x) : Amb n) (q x : Amb n))‖ ≤ 1/2
  rw [(ShortestRotation.proof n (V (D.chart.parent x)) e
    (by rw [real_inner_comm]; linarith [hV.positive (D.chart.parent x)])).1, hpr]
  exact (hsmall x).le

@[expose] def ambientChartSource (e : Sph n) (V : Config (LiftFlatScore.Coarse D) n)
    (S : PinSource (LiftFlatScore.Coarse D) n) (a : D.InputCoord) (u : AmbientPair D) : ℝ :=
  ((spinNoise D.strength)⁻¹ • spinProj (V (D.chart.parent a.1) : Amb n)
    (liftGenerator (ambientPin D e V S u) a.1 (u (Sum.inl a.1))) : Amb n) a.2

theorem ambientChartSource_smooth (e : Sph n) (V : Config (LiftFlatScore.Coarse D) n)
    (S : PinSource (LiftFlatScore.Coarse D) n) (a : D.InputCoord) (u : AmbientPair D)
    (h : ∀ i j, ContDiffAt ℝ (⊤ : ENat) (fun v => ambientKernel D e v i j) u) :
    ContDiffAt ℝ (⊤ : ENat) (ambientChartSource D e V S a) u := by
  have hgen : ContDiffAt ℝ (⊤ : ENat)
      (fun v => liftGenerator (ambientPin D e V S v) a.1) u := by
    unfold liftGenerator
    exact ContDiffAt.sum fun j _ =>
      (ambientPin_smooth D e V u S h (a.1,j)).smul contDiffAt_const
  have hvel := hgen.clm_apply
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : JointSite D => Amb n)
      (Sum.inl a.1)).contDiff.contDiffAt
  exact (EuclideanSpace.proj (𝕜 := ℝ) a.2).contDiff.contDiffAt.comp u
    ((contDiffAt_const (c := (spinNoise D.strength)⁻¹)).smul
      ((projection (V (D.chart.parent a.1))).contDiff.contDiffAt.comp u hvel))

theorem ambientChartSource_trace (e : Sph n) (hr : RawReady D)
    (q : Config (LiftFlatScore.Fine D) n) (V : Config (LiftFlatScore.Coarse D) n)
    (S : PinSource (LiftFlatScore.Coarse D) n)
    (hV : ∀ j, 0 < inner ℝ (e : Amb n) (V j : Amb n))
    (hq : ∀ x, 0 < inner ℝ (V (D.chart.parent x) : Amb n) (q x : Amb n))
    (hsm : ∀ i j, DifferentiableAt ℝ (fun u => ambientKernel D e u i j)
      (ambientConfig (Sum.elim q V))) (a : D.InputCoord) :
    ambientChartSource D e V S a (ambientConfig (Sum.elim q V)) =
      ((spinNoise D.strength)⁻¹ • spinProj (V (D.chart.parent a.1) : Amb n)
        (liftGenerator (pinSource D.uncut q V S) a.1 (q a.1)) : Amb n) a.2 := by
  rw [ambientChartSource, ambientPin_trace D e hr q V hV hq hsm S]
  rfl

/-- A fixed smooth lift on the wide chart gives polynomial jets of the full clipped
source, without any differentiability requirement at a cutoff boundary. -/
theorem chart_source_jets (e : Sph n) (hr : RawReady D)
    (V : Config (LiftFlatScore.Coarse D) n) (hV : OutputReady D e V)
    (hsm : ∀ (q : Config (LiftFlatScore.Fine D) n), WidePair D e (Sum.elim q V) →
      ∀ i j, ContDiffAt ℝ (⊤ : ENat) (fun v => ambientKernel D e v i j)
        (ambientConfig (Sum.elim q V)))
    (S : PinSource (LiftFlatScore.Coarse D) n) (a : D.InputCoord) :
    HasPolynomialJets (fun z => D.pinChartSource V S z a) := by
  let f := fun u => ambientChartSource D e V S a (Sum.elim (readGraph D V u) (ambientConfig V))
  have hf (u : LiftFlatScore.Fine D → Amb n) (hu : u ∈ clipSet D V) :
      ContDiffAt ℝ (⊤ : ENat) f u := by
    obtain ⟨q,hq,hwide⟩ := graph_wide D hr.chart e V hV u hu
    have he : Sum.elim (readGraph D V u) (ambientConfig V) = ambientConfig (Sum.elim q V) := by
      rw [← hq]
      funext i
      cases i <;> rfl
    have hinner : ContDiffAt ℝ (⊤ : ENat)
        (fun u => Sum.elim (readGraph D V u) (ambientConfig V)) u := by
      apply contDiffAt_pi.mpr
      intro i
      cases i with
      | inl x => exact contDiffAt_pi.mp (readGraph_smooth D hr.chart V u hu) x
      | inr y => exact contDiffAt_const
    have hjet : ∀ i j, ContDiffAt ℝ (⊤ : ENat) (fun v => ambientKernel D e v i j)
        (Sum.elim (readGraph D V u) (ambientConfig V)) := by
      rw [he]
      exact hsm q hwide
    change ContDiffAt ℝ (⊤ : ENat) ((ambientChartSource D e V S a) ∘
      fun u => Sum.elim (readGraph D V u) (ambientConfig V)) u
    exact (ambientChartSource_smooth D e V S a _ hjet).comp u hinner
  have he (z : D.InputCoord → ℝ) :
      D.pinChartSource V S z a = f (D.chart.clip V z) := by
    obtain ⟨q,hq,hwide⟩ := graph_wide D hr.chart e V hV _ (clip_mem D hr.chart V z)
    have hq' : q = D.chart.read V z := by
      have hh := hq.trans (graph_read D hr.chart V z)
      funext x
      exact Subtype.ext (congrFun hh x)
    subst q
    dsimp [f]
    rw [graph_read D hr.chart V z]
    rw [show Sum.elim (ambientConfig (D.chart.read V z)) (ambientConfig V) =
      ambientConfig (Sum.elim (D.chart.read V z) V) from by funext i; cases i <;> rfl]
    rw [ambientChartSource_trace D e hr (D.chart.read V z) V S
      hwide.outputPos hwide.inputPos
      (fun i j => (hsm _ hwide i j).differentiableAt (by simp)) a]
    rfl
  rw [funext he]
  exact LiftUncut.polynomialJets_compact (compact_clipSet D V) (clip_mem D hr.chart V)
    (LiftUncut.clip_jets D.chart V hr.chart.hs) hf

theorem chart_source_bound (e : Sph n) (hr : RawReady D) (V : Config (LiftFlatScore.Coarse D) n)
    (hV : OutputReady D e V) (R : ℝ) (hR : 1 ≤ R) (hb : D.strength ≤ R)
    (hn : (n : ℝ) ≤ R) (hplanes : (Fintype.card (RotPlane n) : ℝ) ≤ R)
    (hfine : (Fintype.card (FineLabel D) : ℝ) ≤ R)
    (hcoarse : (Fintype.card (CoarseLabel D) : ℝ) ≤ R)
    (h : ∀ (q : Config (LiftFlatScore.Fine D) n), WidePair D e (Sum.elim q V) →
      ∀ i j, LiftFlatScore.JetAt 1 (fun v => ambientKernel D e v i j)
        (ambientConfig (Sum.elim q V)) R)
    (S : PinSource (LiftFlatScore.Coarse D) n) (z : D.InputCoord → ℝ) (a : D.InputCoord) :
    |D.pinChartSource V S z a| ≤ 8*R^6 := by
  obtain ⟨q,hq,hwide⟩ := graph_wide D hr.chart e V hV _ (clip_mem D hr.chart V z)
  have hq' : q = D.chart.read V z := by
    have hh := hq.trans (graph_read D hr.chart V z)
    funext x
    exact Subtype.ext (congrFun hh x)
  subst q
  let q := D.chart.read V z
  have hs := ambientPin_trace D e hr q V hwide.outputPos hwide.inputPos
    (fun i j => (h q hwide i j).smooth.differentiableAt (by decide)) S
  have hbnd (i : FineLabel D) : |pinSource D.uncut q V S i| ≤ 8*R^4 := by
    rw [← hs]
    exact ambientPin_bound D e q V R hR hn hplanes hfine hcoarse (h q hwide) S i
  have hg : ‖(spinNoise D.strength)⁻¹‖ ≤ R := by
    rw [spinNoise, inv_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact ((Real.sqrt_le_iff).mpr ⟨hr.chart.positive.le, by nlinarith [hr.chart.hb]⟩).trans hb
  change ‖((spinNoise D.strength)⁻¹ • spinProj (V (D.chart.parent a.1) : Amb n)
    (liftGenerator (pinSource D.uncut q V S) a.1 (q a.1)) : Amb n) a.2‖ ≤ _
  refine (PiLp.norm_apply_le _ _).trans ?_
  rw [norm_smul]
  calc
    _ ≤ R * ‖liftGenerator (pinSource D.uncut q V S) a.1 (q a.1)‖ :=
      mul_le_mul hg (projection_norm _ _) (norm_nonneg _) (by linarith)
    _ ≤ R * (Fintype.card (RotPlane n) * (8*R^4)) := by
      gcongr
      exact ((liftGenerator (pinSource D.uncut q V S) a.1).le_opNorm _).trans
        (by simpa using generator_bound (pinSource D.uncut q V S) a.1 _ hbnd)
    _ ≤ R * (R * (8*R^4)) := by gcongr
    _ = _ := by ring

/-- Global value and qualitative jet bounds for the common-frame source.
The coefficient count and fixed inverse order enter only polynomially in strength. -/
theorem source_data (hn : 3 ≤ n) (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass)
    (σpoly : ℕ → ℕ → ℝ) (Bpoly : ℝ) (d : ℕ → ℕ) (c C : ℝ)
    (hc : 0 < c) (hcC : c ≤ C) (J : ℕ) (Cjet : ℕ → ℝ) :
    ∃ K : ℝ, ∃ E : ℕ, 0 < K ∧
      ∀ (D : LiftStepData n L), ChartReady D → D.order = J →
      D.IsLocal φ A F σpoly Bpoly d Cjet → D.upper = C →
      (∀ V, MatrixInSpectralInterval c C (D.chart.precision V)) →
      ∀ e (w : D.OutputCoord → ℝ), ‖w‖ ≤ Real.log D.strength ^ (45 : ℕ) →
      (n:ℝ) * Real.log D.strength ^ (45 : ℕ) < radius D →
      ∀ S : PinSource (LiftFlatScore.Coarse D) n,
        let V := D.chart.outputAt e w
        HasPolynomialJets (D.chart.perturbation V) ∧
        (∀ i, HasPolynomialJets (fun z => D.pinChartSource V S z i)) ∧
        (∀ i, HasPolynomialJets (fun z => commonPinSource D e S w z i)) ∧
        ∀ z i, |commonPinSource D e S w z i| ≤ K * D.strength ^ E := by
  classical
  obtain ⟨K,E,hK,hjet⟩ := wide_ambient_jets (L := L) hn φ A F σpoly Bpoly d c C hc hcC J 1 Cjet
  let P := (Fintype.card (RotPlane n) : ℝ)
  let B := 1 + K + n + P + 4*((L:ℝ)^2+1)*P
  let N := max E 81
  have hP0 : 0 ≤ P := by positivity
  have hn0 : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hterm : 0 ≤ 4*((L:ℝ)^2+1)*P := by positivity
  have hB : 1 ≤ B := by dsimp only [B]; linarith
  refine ⟨8*(n+1)*B^6,6*N,by positivity,?_⟩
  intro D hready hJ hl hu hspec e w hw hwide S V
  have hb := hready.hb
  let R := B * D.strength^N
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hb)
  have hB_R : B ≤ R := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hb)
  have hK_R : K*D.strength^E ≤ R := by
    apply mul_le_mul
    · dsimp [B]; linarith [show 0 ≤ P by positivity, Nat.cast_nonneg (α := ℝ) n,
        show 0 ≤ 4*((L:ℝ)^2+1)*P by positivity]
    · exact pow_le_pow_right₀ hb (le_max_left _ _)
    · positivity [hready.positive]
    · linarith
  have hcount := LiftFlat.auxiliary_card (L := L) hready.hs
  have hs_b : Real.log D.strength ≤ D.strength := Real.log_le_self hready.positive.le
  have hlabels₀ : (Fintype.card (FineLabel D) : ℝ) ≤ R := by
    change (Fintype.card (LiftFlatScore.Fine D × RotPlane n) : ℝ) ≤ R
    rw [Fintype.card_prod, Nat.cast_mul]
    change _ * P ≤ R
    calc
      _ ≤ (4*(L:ℝ)^2*Real.log D.strength^80)*P :=
        mul_le_mul_of_nonneg_right hcount.1 (by positivity)
      _ ≤ 4*(L:ℝ)^2*D.strength^80*P := by gcongr; exact hready.hs.trans' zero_le_one
      _ = 4*(L:ℝ)^2*P*D.strength^80 := by ring
      _ ≤ R := by
        apply mul_le_mul
        · dsimp [B]; nlinarith [show 0 ≤ P by positivity, Nat.cast_nonneg (α := ℝ) n]
        · exact pow_le_pow_right₀ hb ((by decide : 80 ≤ 81).trans (le_max_right _ _))
        · positivity [hready.positive]
        · linarith
  have hlabels₁ : (Fintype.card (CoarseLabel D) : ℝ) ≤ R := by
    change (Fintype.card (LiftFlatScore.Coarse D × RotPlane n) : ℝ) ≤ R
    rw [Fintype.card_prod, Nat.cast_mul]
    change _ * P ≤ R
    calc
      _ ≤ (4*Real.log D.strength^80)*P :=
        mul_le_mul_of_nonneg_right hcount.2 (by positivity)
      _ ≤ 4*D.strength^80*P := by gcongr; exact hready.hs.trans' zero_le_one
      _ = 4*P*D.strength^80 := by ring
      _ ≤ R := by
        apply mul_le_mul
        · dsimp [B]; nlinarith [show 0 ≤ (L:ℝ)^2*P by positivity, Nat.cast_nonneg (α := ℝ) n]
        · exact pow_le_pow_right₀ hb ((by decide : 80 ≤ 81).trans (le_max_right _ _))
        · positivity [hready.positive]
        · linarith
  have hhn : (n:ℝ) ≤ R := (by dsimp [B]; linarith [show 0 ≤ P by positivity,
    show 0 ≤ 4*((L:ℝ)^2+1)*P by positivity] : (n:ℝ) ≤ B).trans hB_R
  have hP : P ≤ R := (by dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) n,
    show 0 ≤ 4*((L:ℝ)^2+1)*P by positivity] : P ≤ B).trans hB_R
  have hb_R : D.strength ≤ R := by
    calc
      _ ≤ D.strength^N := le_self_pow₀ hb (by dsimp [N]; omega)
      _ ≤ _ := le_mul_of_one_le_left (by positivity [hready.positive]) hB
  have hraw : RawReady D :=
    ⟨hready, raw_cov_posDef D c C hc hcC hu hspec, raw_polynomial_jets D hn hready hl⟩
  have hV : OutputReady D e V := output_ready D hready e w hw hwide
  have hsm (q : Config (LiftFlatScore.Fine D) n) (hq : WidePair D e (Sum.elim q V)) (i j) :
      ContDiffAt ℝ (⊤ : ENat) (fun v => ambientKernel D e v i j)
        (ambientConfig (Sum.elim q V)) := by
    apply contDiffAt_infty.mpr
    intro r
    obtain ⟨K',E',_,h'⟩ := wide_ambient_jets (L := L) hn φ A F σpoly Bpoly d c C
      hc hcC J r Cjet
    exact (h' D hready hJ hl hu hspec e i j _ hq).smooth
  have hparent := chart_source_jets D e hraw V hV hsm S
  have hparent_bnd := chart_source_bound D e hraw V hV R hR hb_R hhn hP
    hlabels₀ hlabels₁ (fun q hq i j =>
      (hjet D hready hJ hl hu hspec e i j _ hq).mono hK_R) S
  let Q := D.chart.commonFrame e V
  have hcommon (i : D.InputCoord) :
      HasPolynomialJets (fun z => commonPinSource D e S w z i) := by
    change HasPolynomialJets (fun z => ∑ j, Qᵀ i j * D.pinChartSource V S (Q *ᵥ z) j)
    rw [show (fun z => ∑ j, Qᵀ i j * D.pinChartSource V S (Q *ᵥ z) j) =
      ∑ j, (fun z => Qᵀ i j * D.pinChartSource V S (Q *ᵥ z) j) from by
      funext z; simp [Finset.sum_apply]]
    exact Bg.Homotopy.jets_sum _ fun j _ => Bg.Homotopy.jets_mul
      (Bg.Homotopy.jets_const _) (LiftVectorPatchTools.jets_comp_linear
        Q.mulVecLin.toContinuousLinearMap (hparent j))
  refine ⟨(hraw.polynomial V).1,hparent,hcommon,?_⟩
  intro z i
  let f := D.pinChartSource V S (Q *ᵥ z)
  have hf : ‖f‖ ≤ 8*R^6 :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr (hparent_bnd (Q *ᵥ z))
  have hanti : -1 < inner ℝ (V (D.chart.parent i.1) : Amb n) (e : Amb n) := by
    rw [real_inner_comm]; linarith [hV.positive (D.chart.parent i.1)]
  change ‖coordinatesAt (Qᵀ *ᵥ f) i.1 i.2‖ ≤ _
  rw [coordinatesAt_frame_transpose D.chart e V]
  calc
    _ ≤ ‖shortestRotation (V (D.chart.parent i.1)) e (coordinatesAt f i.1)‖ :=
      PiLp.norm_apply_le _ _
    _ = ‖coordinatesAt f i.1‖ := (ShortestRotation.proof n _ _ hanti).1 _
    _ ≤ n * ‖f‖ := site_norm_le f i.1
    _ ≤ n * (8*R^6) := mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _)
    _ ≤ _ := by
      dsimp [R]
      rw [mul_pow, ← pow_mul D.strength N 6, Nat.mul_comm N 6]
      calc
        _ = 8*(n:ℝ)*B^6*D.strength^(6*N) := by ring
        _ ≤ _ := by gcongr; linarith

end

end SigmaModel.PinLeading
