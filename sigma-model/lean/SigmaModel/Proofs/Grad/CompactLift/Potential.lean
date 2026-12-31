module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import SigmaModel.Defs.Grad.Lift
public import SigmaModel.Statements.Grad.Lift
public import SigmaModel.Proofs.Grad.CompactLift.Mean
public import SigmaModel.Proofs.Grad.CompactLift.Profiles

/-!
The potential of the target `GradCompactLift.Stmt` (Paper 2, P2:L2465–2497) as a smooth
function of the coarse field, a linear frame and the coordinates, on a neighbourhood of the
base point. The hypotheses of the target which it uses are bundled in `Setup`.
-/

public section

namespace SigmaModel.GradCompactLift

open MeasureTheory Set Filter Metric SigmaModel.Stiff SigmaModel.Compact SigmaModel.Grad
open scoped Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {g : Grid} {d : ℕ}

/-! ## Unit vectors and charts -/

theorem hat_eq_self {n : ℕ} {v : Amb n} (h : ‖v‖ = 1) : hat v = v := by
  unfold hat
  rw [h, inv_one, one_smul]

theorem norm_hat {n : ℕ} {v : Amb n} (h : v ≠ 0) : ‖hat v‖ = 1 := by
  unfold hat
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem ne_zero_of_norm_one {n : ℕ} {v : Amb n} (h : ‖v‖ = 1) : v ≠ 0 := by
  rintro rfl
  simp at h

theorem contDiffAt_hat {n : ℕ} {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {f : α → Amb n} {a : α} (hf : ContDiffAt ℝ ∞ f a) (h : f a ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => hat (f y)) a :=
  ((hf.norm ℝ h).inv (norm_ne_zero_iff.mpr h)).smul hf

theorem continuousAt_hat {n : ℕ} {α : Type*} [TopologicalSpace α] {f : α → Amb n} {a : α}
    (hf : ContinuousAt f a) (h : f a ≠ 0) : ContinuousAt (fun y => hat (f y)) a :=
  (hf.norm.inv₀ (norm_ne_zero_iff.mpr h)).smul hf

theorem norm_config {X : Type*} {n : ℕ} (V : Config X n) (x : X) : ‖(V x : Amb n)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (V x).2

theorem normalizedExtension_of {X E : Type*} [Zero E] {n : ℕ} (U : Config X n → E)
    {v : X → Amb n} (h : ∀ x, v x ≠ 0) :
    normalizedExtension U v = U fun x => unitSpin (v x) (h x) := by
  unfold normalizedExtension
  exact dite_eq_left h

theorem unitSpin_config {X : Type*} {n : ℕ} (V : Config X n) (x : X)
    (h : (V x : Amb n) ≠ 0) : unitSpin (V x : Amb n) h = V x :=
  Subtype.ext (hat_eq_self (norm_config V x))

theorem normalizedExtension_config {X E : Type*} [Zero E] {n : ℕ} (U : Config X n → E)
    (V : Config X n) : normalizedExtension U (fun x => (V x : Amb n)) = U V := by
  rw [normalizedExtension_of U fun x => ne_zero_of_norm_one (norm_config V x)]
  congr 1
  funext x
  exact unitSpin_config V x _

theorem mem_ambientChart_chart {R n : ℕ} (τ : ℝ) (v : Site R R → Amb n) :
    v ∈ ambientChart (chart τ) ↔
      (∀ x, v x ≠ 0) ∧ ∀ e : Bond R, ‖hat (v e.1) - hat (v e.tip)‖ < τ :=
  ⟨fun ⟨h, h'⟩ => ⟨h, h'⟩, fun ⟨h, h'⟩ => ⟨h, h'⟩⟩

theorem eventually_mem_ambientChart {α : Type*} [TopologicalSpace α] {R n : ℕ} [NeZero R]
    {τ : ℝ} {v : α → Site R R → Amb n} {a : α} (hv : ∀ x, ContinuousAt (fun y => v y x) a)
    (h : v a ∈ ambientChart (chart τ)) : ∀ᶠ y in 𝓝 a, v y ∈ ambientChart (chart τ) := by
  rw [mem_ambientChart_chart] at h
  have h1 : ∀ᶠ y in 𝓝 a, ∀ x, v y x ≠ 0 :=
    eventually_all.mpr fun x => (hv x).eventually_ne (h.1 x)
  have hhat (x : Site R R) : ContinuousAt (fun y => hat (v y x)) a :=
    continuousAt_hat (hv x) (h.1 x)
  have h2 : ∀ᶠ y in 𝓝 a, ∀ e : Bond R, ‖hat (v y e.1) - hat (v y e.tip)‖ < τ :=
    eventually_all.mpr fun e =>
      ((hhat e.1).sub (hhat e.tip)).norm.eventually_lt_const (h.2 e)
  filter_upwards [h1, h2] with y hy1 hy2
  exact (mem_ambientChart_chart _ _).mpr ⟨hy1, hy2⟩

/-! ## The parametrized potential -/

/-- A coarse field and a linear frame. -/
abbrev Param (g : Grid) (d : ℕ) :=
  (g.Y → Amb (d + 1)) × (g.X → Amb d →L[ℝ] Amb (d + 1))

/-- The coordinates of all sites. -/
@[expose] def sites (z : EuclidCoords g.X d) : g.X → Amb d := fun x => euclidSite z x

/-- The cut coordinates of all sites. -/
@[expose] noncomputable def cuts (D : ConditionalData g d) (z : EuclidCoords g.X d) :
    g.X → Amb d :=
  fun x => cutCoord D.trunc D.tests.τ (euclidSite z x)

@[expose] noncomputable def predP (D : ConditionalData g d) (v : g.Y → Amb (d + 1))
    (x : g.X) : Amb (d + 1) :=
  hat (∑ Y, g.P D.φ D.incoming.K x Y • hat (v Y))

@[expose] noncomputable def qc (D : ConditionalData g d) (p : Param g d) (c : g.X → Amb d) :
    g.X → Amb (d + 1) :=
  fun x => Real.sqrt (1 - ‖c x‖ ^ 2) • predP D p.1 x + p.2 x (c x)

@[expose] noncomputable def noiseP (D : ConditionalData g d) (p : Param g d)
    (c : g.X → Amb d) : ℝ :=
  ∑ Y, ‖hat (p.1 Y) - hat (∑ x, g.Q D.φ Y x • hat (qc D p c x))‖ ^ 2 / 2

@[expose] noncomputable def kappaP (D : ConditionalData g d) (p : Param g d) (x : g.X) :
    Amb d :=
  WithLp.toLp 2 fun k => inner ℝ (p.2 x (WithLp.toLp 2 (Pi.single k 1)))
    (normalizedExtension (fun V => (D.centres V x : Amb (d + 1))) p.1)

@[expose] noncomputable def coreA (D : ConditionalData g d) (p : Param g d)
    (c : g.X → Amb d) : ℝ :=
  normalizedExtension D.incoming.U (qc D p c) +
    (∑ x, Real.log (1 - ‖c x‖ ^ 2)) / (2 * D.b) - D.quad (fun x => p.2 x) c

@[expose] noncomputable def zed (D : ConditionalData g d) (p : Param g d)
    (c : g.X → Amb d) : ℝ :=
  normalizedExtension (D.Z ∘ splitState) (Sum.elim (qc D p c) p.1)

/-- The part of the potential which depends on the cut coordinates only. -/
@[expose] noncomputable def coreS (D : ConditionalData g d) (p : Param g d)
    (c : g.X → Amb d) : ℝ :=
  coreA D p c + noiseP D p c - Real.log (zed D p c) / D.b

@[expose] noncomputable def penH (D : ConditionalData g d) (m : ℕ) : ℝ → ℝ :=
  prim2 (penDensity D.tests D.penCut D.wallCut D.b m)

@[expose] noncomputable def penSum (D : ConditionalData g d) (m : ℕ) (p : Param g d)
    (z : EuclidCoords g.X d) : ℝ :=
  ∑ x, penH D m (radialChord D.radial (euclidSite z x) (kappaP D p x))

/-- The unbounded-mass potential. -/
@[expose] noncomputable def phi0 (D : ConditionalData g d) (p : Param g d)
    (z : EuclidCoords g.X d) : ℝ :=
  coreA D p (cuts D z) + noiseP D p (cuts D z) + D.quad (fun x => p.2 x) (sites z)

/-- The regularized potential with wall index `m`. -/
@[expose] noncomputable def phiM (D : ConditionalData g d) (m : ℕ) (p : Param g d)
    (z : EuclidCoords g.X d) : ℝ :=
  coreS D p (cuts D z) + D.quad (fun x => p.2 x) (sites z) + penSum D m p z

/-! ## The hypotheses of the target -/

/-- The hypotheses of `GradCompactLift.Stmt` on the base point. -/
structure Setup (g : Grid) (d : ℕ) where
  D : ConditionalData g d
  V : Config g.Y (d + 1)
  E : Frame d g.X
  hd : 2 ≤ d
  input : ∃ (c B a csp M' p Cc ac Ch ch vh : ℝ) (M Ader : ℕ → ℝ) (j : ℕ),
    D.Input c B a csp M' p Cc ac Ch ch vh M Ader j
  hV : V ∈ chart D.tests.τ
  frame : Stiff.IsFrame (D.pred V) E
  margin : ∀ x, ‖(D.centres V x : Amb (d + 1)) - D.pred V x‖ + 2 * D.tests.σ < D.tests.τ / 32
  chartq : ∀ z, (∀ x, ‖D.q V E z x‖ = 1) ∧ D.q V E z ∈ ambientChart (chart (D.tests.τ / 2))
  conv : ∃ (γ : ℝ) (N₀ : ℕ), 0 < γ ∧ ∀ m ≥ N₀, EuclidPotential (D.WM V E m) γ

namespace Setup

variable (S : Setup g d)

include S in
theorem legal : g.Legal := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := S.input
  exact h.1

theorem bump : IsBump S.D.φ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := S.input
  exact h.2.1

theorem valid : S.D.tests.Valid := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := S.input
  exact h.2.2.1

theorem tau_pos : 0 < S.D.tests.τ := S.valid.2.2.2.2.1

theorem tau_lt : S.D.tests.τ < 1 := S.valid.2.2.2.2.2.1

theorem sigma_pos : 0 < S.D.tests.σ := S.valid.2.2.2.2.2.2.2.2.2.2.1

theorem b_pos : 0 < S.D.b := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := S.input
  refine lt_of_lt_of_le ?_ h.2.2.2.2.2.2.1
  exact inv_pos.mpr (pow_pos S.tau_pos 2)

theorem smooth_U :
    ContDiffOn ℝ ∞ (normalizedExtension S.D.incoming.U) (ambientChart (chart S.D.tests.τ)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := S.input
  exact h.2.2.2.2.2.1.1

theorem smooth_centres (x : g.X) : ContDiffOn ℝ ∞
    (normalizedExtension fun V => (S.D.centres V x : Amb (d + 1)))
    (ambientChart (chart (4 * S.D.tests.τ))) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := S.input
  obtain ⟨-, -, -, -, -, -, -, ⟨_, hc⟩, -⟩ := h
  exact hc.2.1.2.2 x

theorem smooth_Z : ContDiffOn ℝ ∞ (normalizedExtension (S.D.Z ∘ splitState))
    (ambientChart (splitState ⁻¹' S.D.HistoryDomain)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := S.input
  obtain ⟨-, -, -, -, -, -, -, -, hz⟩ := h
  exact hz.2.1

theorem Z_pos : ∀ r ∈ S.D.HistoryDomain, 0 < S.D.Z r := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := S.input
  obtain ⟨-, -, -, -, -, -, -, -, hz⟩ := h
  exact hz.2.2.1

theorem Q_nonneg (Y : g.Y) (x : g.X) : 0 ≤ g.Q S.D.φ Y x := by
  have hr (Y : g.Y) (x : g.X) : 0 ≤ g.raw S.D.φ Y x := by
    unfold Grid.raw
    split_ifs
    · exact mul_nonneg (S.bump.nonneg _) (S.bump.nonneg _)
    · exact le_rfl
  exact div_nonneg (hr Y x) (Finset.sum_nonneg fun z _ => hr Y z)

theorem Q_block (Y Y' : g.Y) (x : g.X) (h : g.Q S.D.φ Y x ≠ 0)
    (h' : g.Q S.D.φ Y' x ≠ 0) : Y = Y' := by
  have key (Y : g.Y) (h : g.Q S.D.φ Y x ≠ 0) : g.index x = Y := by
    by_contra hne
    apply h
    simp [Grid.Q, Grid.raw, hne]
  rw [← key Y h, key Y' h']

/-! ### The base point -/

/-- The frame at the base point as a family of linear maps. -/
@[expose] noncomputable def F0 : g.X → Amb d →L[ℝ] Amb (d + 1) := fun x =>
  (Classical.choose (S.frame x).2.1).toContinuousLinearMap

theorem F0_apply (x : g.X) (u : Amb d) : S.F0 x u = S.E x u :=
  (congrFun (Classical.choose_spec (S.frame x).2.1) u).symm

theorem coe_F0 : (fun x => ⇑(S.F0 x)) = S.E :=
  funext fun x => funext fun u => S.F0_apply x u

theorem norm_F0 (x : g.X) (u : Amb d) : ‖S.F0 x u‖ = ‖u‖ :=
  (Classical.choose (S.frame x).2.1).norm_map u

theorem inner_F0 (x : g.X) (u : Amb d) : inner ℝ (S.D.pred S.V x) (S.F0 x u) = 0 := by
  rw [S.F0_apply]
  exact (S.frame x).2.2 u

theorem norm_pred (x : g.X) : ‖S.D.pred S.V x‖ = 1 := (S.frame x).1

@[expose] noncomputable def v0 : g.Y → Amb (d + 1) := fun Y => (S.V Y : Amb (d + 1))

@[expose] noncomputable def p0 : Param g d := (S.v0, S.F0)

theorem hat_v0 (Y : g.Y) : hat (S.v0 Y) = S.v0 Y := hat_eq_self (norm_config S.V Y)

theorem predP_config (V' : Config g.Y (d + 1)) (x : g.X) :
    predP S.D (fun Y => (V' Y : Amb (d + 1))) x = S.D.pred V' x := by
  have h (Y : g.Y) : hat (V' Y : Amb (d + 1)) = (V' Y : Amb (d + 1)) :=
    hat_eq_self (norm_config V' Y)
  simp only [predP, h]
  rfl

theorem q_eq_qc (V' : Config g.Y (d + 1)) (F : g.X → Amb d →L[ℝ] Amb (d + 1))
    (z : EuclidCoords g.X d) : S.D.q V' (fun x => F x) z =
      qc S.D (fun Y => (V' Y : Amb (d + 1)), F) (cuts S.D z) := by
  funext x
  simp only [qc, ConditionalData.q, spinAt, S.predP_config]
  rfl

theorem qc_p0 (z : EuclidCoords g.X d) : qc S.D S.p0 (cuts S.D z) = S.D.q S.V S.E z := by
  rw [← S.coe_F0, S.q_eq_qc]
  rfl

theorem norm_cuts (z : EuclidCoords g.X d) (x : g.X) : ‖cuts S.D z x‖ ≤ S.D.tests.τ / 16 :=
  norm_cutCoord_le _ S.tau_pos _

theorem norm_cuts_lt (z : EuclidCoords g.X d) (x : g.X) : ‖cuts S.D z x‖ < 1 :=
  (S.norm_cuts z x).trans_lt (by linarith [S.tau_lt, S.tau_pos])

/-! ### Identification with the potentials of the statement -/

theorem noise_eq (V' : Config g.Y (d + 1)) (p : Param g d)
    (hp : p.1 = fun Y => (V' Y : Amb (d + 1))) (c : g.X → Amb d)
    (h : ∀ x, qc S.D p c x ≠ 0) :
    g.Wzero S.D.φ (fun x => unitSpin (qc S.D p c x) (h x)) V' = noiseP S.D p c := by
  unfold Grid.Wzero noiseP
  refine Finset.sum_congr rfl fun Y _ => ?_
  have h1 : hat (p.1 Y) = (V' Y : Amb (d + 1)) := by
    rw [hp]
    exact hat_eq_self (norm_config V' Y)
  rw [h1]
  rfl

theorem W_eq (V' : Config g.Y (d + 1)) (F : g.X → Amb d →L[ℝ] Amb (d + 1))
    (z : EuclidCoords g.X d)
    (h : ∀ x, qc S.D (fun Y => (V' Y : Amb (d + 1)), F) (cuts S.D z) x ≠ 0) :
    S.D.W V' (fun x => F x) z = phi0 S.D (fun Y => (V' Y : Amb (d + 1)), F) z := by
  unfold ConditionalData.W phi0 coreA
  dsimp only
  rw [S.q_eq_qc, normalizedExtension_of _ h, normalizedExtension_of _ h,
    S.noise_eq V' (fun Y => (V' Y : Amb (d + 1)), F) rfl]
  unfold cuts sites
  ring

theorem zed_eq (V' : Config g.Y (d + 1)) (p : Param g d)
    (hp : p.1 = fun Y => (V' Y : Amb (d + 1))) (c : g.X → Amb d)
    (h : ∀ x, qc S.D p c x ≠ 0) :
    normalizedExtension (fun q => S.D.Z (q, V')) (qc S.D p c) = zed S.D p c := by
  have hs : ∀ i, Sum.elim (qc S.D p c) p.1 i ≠ 0 := by
    rintro (x | Y)
    · exact h x
    · rw [hp]
      exact ne_zero_of_norm_one (norm_config V' Y)
  rw [normalizedExtension_of _ h, zed, normalizedExtension_of _ hs]
  refine congrArg S.D.Z (Prod.ext rfl (funext fun Y => ?_))
  change V' Y = unitSpin (p.1 Y) (hs (Sum.inr Y))
  refine Subtype.ext ?_
  change (V' Y : Amb (d + 1)) = hat (p.1 Y)
  rw [hp]
  exact (hat_eq_self (norm_config V' Y)).symm

theorem WM_eq (V' : Config g.Y (d + 1)) (F : g.X → Amb d →L[ℝ] Amb (d + 1)) (m : ℕ)
    (z : EuclidCoords g.X d)
    (h : ∀ x, qc S.D (fun Y => (V' Y : Amb (d + 1)), F) (cuts S.D z) x ≠ 0) :
    S.D.WM V' (fun x => F x) m z = phiM S.D m (fun Y => (V' Y : Amb (d + 1)), F) z := by
  have hk (x : g.X) : S.D.centreCoord V' (fun x => F x) x =
      kappaP S.D (fun Y => (V' Y : Amb (d + 1)), F) x := by
    unfold ConditionalData.centreCoord kappaP
    dsimp only
    rw [normalizedExtension_config (fun V => (S.D.centres V x : Amb (d + 1))) V']
  have hpen : (∑ x, (penExtension S.D.tests S.D.penCut
        (radialChord S.D.radial (euclidSite z x) (S.D.centreCoord V' (fun x => F x) x)) +
      wallApprox S.D.tests S.D.wallCut m
        (radialChord S.D.radial (euclidSite z x) (S.D.centreCoord V' (fun x => F x) x)) /
        S.D.b)) = penSum S.D m (fun Y => (V' Y : Amb (d + 1)), F) z := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hk]
    exact penalty_eq S.D.tests S.valid S.D.penCut S.D.wallCut S.b_pos m _
  have hW := S.W_eq V' F z h
  unfold ConditionalData.WM
  rw [Pi.add_apply, hW]
  unfold ConditionalData.J
  dsimp only
  rw [hpen, S.q_eq_qc, S.zed_eq V' (fun Y => (V' Y : Amb (d + 1)), F) rfl _ h]
  unfold phi0 phiM coreS
  ring

/-! ### The domain of smoothness -/

/-- The conditions under which all parts except the noise energy are smooth. -/
@[expose] def good0 : Set (Param g d × (g.X → Amb d)) :=
  {y | (∀ Y, y.1.1 Y ≠ 0) ∧ (∀ x, ∑ Y, g.P S.D.φ S.D.incoming.K x Y • hat (y.1.1 Y) ≠ 0) ∧
    (∀ x, ‖y.2 x‖ < 1) ∧ qc S.D y.1 y.2 ∈ ambientChart (chart S.D.tests.τ) ∧
    y.1.1 ∈ ambientChart (chart (4 * S.D.tests.τ)) ∧ ∀ x, ‖kappaP S.D y.1 x‖ < 1}

/-- The domain on which the whole potential is smooth. -/
@[expose] def good : Set (Param g d × (g.X → Amb d)) :=
  S.good0 ∩ {y | ∀ Y x0, g.Q S.D.φ Y x0 ≠ 0 →
    ∑ x, g.Q S.D.φ Y x • hat (qc S.D y.1 y.2 x) ≠ 0}

private theorem smooth_v (Y : g.Y) :
    ContDiff ℝ ∞ (fun y : Param g d × (g.X → Amb d) => y.1.1 Y) :=
  (contDiff_apply ℝ _ Y).comp (contDiff_fst.comp contDiff_fst)

private theorem at_predP {y : Param g d × (g.X → Amb d)} (h1 : ∀ Y, y.1.1 Y ≠ 0) (x : g.X)
    (h2 : ∑ Y, g.P S.D.φ S.D.incoming.K x Y • hat (y.1.1 Y) ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : Param g d × (g.X → Amb d) => predP S.D y.1.1 x) y := by
  have h3 : ContDiffAt ℝ ∞ (fun y : Param g d × (g.X → Amb d) =>
      ∑ Y, g.P S.D.φ S.D.incoming.K x Y • hat (y.1.1 Y)) y := by
    refine ContDiffAt.sum fun Y _ => ContDiffAt.const_smul _ ?_
    exact contDiffAt_hat (smooth_v Y).contDiffAt (h1 Y)
  exact contDiffAt_hat h3 h2

private theorem smooth_frame (x : g.X) :
    ContDiff ℝ ∞ (fun y : Param g d × (g.X → Amb d) => y.1.2 x) :=
  (contDiff_apply ℝ _ x).comp (contDiff_snd.comp contDiff_fst)

private theorem smooth_c (x : g.X) :
    ContDiff ℝ ∞ (fun y : Param g d × (g.X → Amb d) => y.2 x) :=
  (contDiff_apply ℝ _ x).comp contDiff_snd

theorem at_qc {y : Param g d × (g.X → Amb d)} (h1 : ∀ Y, y.1.1 Y ≠ 0) (x : g.X)
    (h2 : ∑ Y, g.P S.D.φ S.D.incoming.K x Y • hat (y.1.1 Y) ≠ 0) (h3 : ‖y.2 x‖ < 1) :
    ContDiffAt ℝ ∞ (fun y : Param g d × (g.X → Amb d) => qc S.D y.1 y.2 x) y := by
  have h4 : 1 - ‖y.2 x‖ ^ 2 ≠ 0 := by
    have : ‖y.2 x‖ ^ 2 < 1 := by nlinarith [norm_nonneg (y.2 x)]
    linarith
  have h5 : ContDiffAt ℝ ∞ (fun y : Param g d × (g.X → Amb d) =>
      Real.sqrt (1 - ‖y.2 x‖ ^ 2)) y :=
    (contDiffAt_const.sub ((smooth_c x).contDiffAt.norm_sq ℝ)).sqrt h4
  exact (h5.smul (S.at_predP h1 x h2)).add
    ((smooth_frame x).contDiffAt.clm_apply (smooth_c x).contDiffAt)

private theorem isOpen_ambient4 :
    IsOpen (ambientChart (chart (4 * S.D.tests.τ)) : Set (g.Y → Amb (d + 1))) :=
  isOpen_iff_mem_nhds.mpr fun _ hv =>
    eventually_mem_ambientChart (v := fun v => v) (fun x => (continuous_apply x).continuousAt)
      hv

theorem at_kappa {y : Param g d × (g.X → Amb d)}
    (h : y.1.1 ∈ ambientChart (chart (4 * S.D.tests.τ))) (x : g.X) :
    ContDiffAt ℝ ∞ (fun y : Param g d × (g.X → Amb d) => kappaP S.D y.1 x) y := by
  have h1 : ContDiffAt ℝ ∞ (fun y : Param g d × (g.X → Amb d) =>
      normalizedExtension (fun V => (S.D.centres V x : Amb (d + 1))) y.1.1) y := by
    have h2 := (S.smooth_centres x).contDiffAt (S.isOpen_ambient4.mem_nhds h)
    exact h2.comp y (contDiff_fst.comp contDiff_fst).contDiffAt
  refine (contDiffAt_piLp 2).mpr fun k => ?_
  exact ((smooth_frame x).contDiffAt.clm_apply contDiffAt_const).inner ℝ h1

theorem isOpen_good0 : IsOpen S.good0 := by
  refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hy
  have e1 : ∀ᶠ y' : Param g d × (g.X → Amb d) in 𝓝 y, ∀ Y, y'.1.1 Y ≠ 0 :=
    eventually_all.mpr fun Y => (((continuous_apply Y).comp
      (continuous_fst.comp continuous_fst)).continuousAt).eventually_ne (h1 Y)
  have e2 : ∀ᶠ y' : Param g d × (g.X → Amb d) in 𝓝 y,
      ∀ x, ∑ Y, g.P S.D.φ S.D.incoming.K x Y • hat (y'.1.1 Y) ≠ 0 := by
    refine eventually_all.mpr fun x => ContinuousAt.eventually_ne ?_ (h2 x)
    refine tendsto_finsetSum _ fun Y _ => Tendsto.const_smul ?_ _
    exact continuousAt_hat (smooth_v Y).continuous.continuousAt (h1 Y)
  have e3 : ∀ᶠ y' : Param g d × (g.X → Amb d) in 𝓝 y, ∀ x, ‖y'.2 x‖ < 1 :=
    eventually_all.mpr fun x =>
      ((smooth_c x).continuous.norm.continuousAt).eventually_lt_const (h3 x)
  have e4 := eventually_mem_ambientChart (v := fun y : Param g d × (g.X → Amb d) =>
    qc S.D y.1 y.2) (fun x => (S.at_qc h1 x (h2 x) (h3 x)).continuousAt) h4
  have e5 := eventually_mem_ambientChart (v := fun y : Param g d × (g.X → Amb d) => y.1.1)
    (fun x => ((continuous_apply x).comp (continuous_fst.comp continuous_fst)).continuousAt) h5
  have e6 : ∀ᶠ y' : Param g d × (g.X → Amb d) in 𝓝 y, ∀ x, ‖kappaP S.D y'.1 x‖ < 1 :=
    eventually_all.mpr fun x =>
      (S.at_kappa h5 x).continuousAt.norm.eventually_lt_const (h6 x)
  filter_upwards [e1, e2, e3, e4, e5, e6] with y' a b c d e f
  exact ⟨a, b, c, d, e, f⟩

theorem isOpen_good : IsOpen S.good := by
  refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
  have h0 := hy.1
  have e1 := S.isOpen_good0.mem_nhds h0
  have e2 : ∀ᶠ y' : Param g d × (g.X → Amb d) in 𝓝 y, ∀ Y x0, g.Q S.D.φ Y x0 ≠ 0 →
      ∑ x, g.Q S.D.φ Y x • hat (qc S.D y'.1 y'.2 x) ≠ 0 := by
    refine eventually_all.mpr fun Y => eventually_all.mpr fun x0 => ?_
    by_cases h : g.Q S.D.φ Y x0 = 0
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · have hc : ContinuousAt (fun y' : Param g d × (g.X → Amb d) =>
          ∑ x, g.Q S.D.φ Y x • hat (qc S.D y'.1 y'.2 x)) y := by
        refine tendsto_finsetSum _ fun x _ => Tendsto.const_smul ?_ _
        have h4 := (mem_ambientChart_chart _ _).mp h0.2.2.2.1
        exact continuousAt_hat (S.at_qc h0.1 x (h0.2.1 x) (h0.2.2.1 x)).continuousAt (h4.1 x)
      filter_upwards [hc.eventually_ne (hy.2 Y x0 h)] with y' hy' _ using hy'
  filter_upwards [e1, e2] with y' a b
  exact ⟨a, b⟩

theorem qc_ne {y : Param g d × (g.X → Amb d)} (h : y ∈ S.good0) (x : g.X) :
    qc S.D y.1 y.2 x ≠ 0 :=
  ((mem_ambientChart_chart _ _).mp h.2.2.2.1).1 x

private theorem sum_ne {y : Param g d × (g.X → Amb d)} (h : y ∈ S.good0) (i : g.X ⊕ g.Y) :
    Sum.elim (qc S.D y.1 y.2) y.1.1 i ≠ 0 := by
  rcases i with x | Y
  · exact S.qc_ne h x
  · exact h.1 Y

private theorem sum_mem {y : Param g d × (g.X → Amb d)} (h : y ∈ S.good0) :
    Sum.elim (qc S.D y.1 y.2) y.1.1 ∈
      ambientChart (splitState ⁻¹' S.D.HistoryDomain) := by
  refine ⟨S.sum_ne h, ?_⟩
  have h4 := (mem_ambientChart_chart _ _).mp h.2.2.2.1
  have h5 := (mem_ambientChart_chart _ _).mp h.2.2.2.2.1
  exact ⟨h4.2, h5.2⟩

theorem zed_pos {y : Param g d × (g.X → Amb d)} (h : y ∈ S.good0) :
    0 < zed S.D y.1 y.2 := by
  obtain ⟨h1, h2⟩ := S.sum_mem h
  rw [zed, normalizedExtension_of _ h1]
  exact S.Z_pos _ h2

theorem at_zed {y : Param g d × (g.X → Amb d)} (h : y ∈ S.good0) :
    ContDiffAt ℝ ∞ (fun y : Param g d × (g.X → Amb d) => zed S.D y.1 y.2) y := by
  have hm : ContDiffAt ℝ ∞ (fun y : Param g d × (g.X → Amb d) =>
      Sum.elim (qc S.D y.1 y.2) y.1.1) y := by
    refine contDiffAt_pi.mpr fun i => ?_
    rcases i with x | Y
    · exact S.at_qc h.1 x (h.2.1 x) (h.2.2.1 x)
    · exact ((contDiff_apply ℝ _ Y).comp (contDiff_fst.comp contDiff_fst)).contDiffAt
  have hn : ambientChart (splitState ⁻¹' S.D.HistoryDomain) ∈
      𝓝 (Sum.elim (qc S.D y.1 y.2) y.1.1) := by
    have e1 : ∀ᶠ w : g.X ⊕ g.Y → Amb (d + 1) in 𝓝 (Sum.elim (qc S.D y.1 y.2) y.1.1),
        (fun x => w (Sum.inl x)) ∈ ambientChart (chart S.D.tests.τ) :=
      eventually_mem_ambientChart (v := fun w : g.X ⊕ g.Y → Amb (d + 1) => fun x =>
        w (Sum.inl x)) (fun x => (continuous_apply _).continuousAt) h.2.2.2.1
    have e2 : ∀ᶠ w : g.X ⊕ g.Y → Amb (d + 1) in 𝓝 (Sum.elim (qc S.D y.1 y.2) y.1.1),
        (fun Y => w (Sum.inr Y)) ∈ ambientChart (chart (4 * S.D.tests.τ)) :=
      eventually_mem_ambientChart (v := fun w : g.X ⊕ g.Y → Amb (d + 1) => fun Y =>
        w (Sum.inr Y)) (fun x => (continuous_apply _).continuousAt) h.2.2.2.2.1
    filter_upwards [e1, e2] with w hw1 hw2
    have h4 := (mem_ambientChart_chart _ _).mp hw1
    have h5 := (mem_ambientChart_chart _ _).mp hw2
    refine ⟨fun i => ?_, h4.2, h5.2⟩
    rcases i with x | Y
    · exact h4.1 x
    · exact h5.1 Y
  have hz := S.smooth_Z.contDiffAt hn
  exact ContDiffAt.comp y (g := normalizedExtension (S.D.Z ∘ splitState))
    (f := fun y : Param g d × (g.X → Amb d) => Sum.elim (qc S.D y.1 y.2) y.1.1) hz hm

theorem at_coreA {y : Param g d × (g.X → Amb d)} (h : y ∈ S.good0) :
    ContDiffAt ℝ ∞ (fun y : Param g d × (g.X → Amb d) => coreA S.D y.1 y.2) y := by
  have hq : ContDiffAt ℝ ∞ (fun y : Param g d × (g.X → Amb d) => qc S.D y.1 y.2) y :=
    contDiffAt_pi.mpr fun x => S.at_qc h.1 x (h.2.1 x) (h.2.2.1 x)
  have hn : ambientChart (chart S.D.tests.τ) ∈ 𝓝 (qc S.D y.1 y.2) :=
    eventually_mem_ambientChart (v := fun q : g.X → Amb (d + 1) => q)
      (fun x => (continuous_apply x).continuousAt) h.2.2.2.1
  have hU : ContDiffAt ℝ ∞ (fun y : Param g d × (g.X → Amb d) =>
      normalizedExtension S.D.incoming.U (qc S.D y.1 y.2)) y :=
    ContDiffAt.comp y (g := normalizedExtension S.D.incoming.U)
      (f := fun y : Param g d × (g.X → Amb d) => qc S.D y.1 y.2) (S.smooth_U.contDiffAt hn) hq
  have hlog : ContDiffAt ℝ ∞ (fun y : Param g d × (g.X → Amb d) =>
      ∑ x, Real.log (1 - ‖y.2 x‖ ^ 2)) y := by
    refine ContDiffAt.sum fun x _ => ?_
    have h4 : 1 - ‖y.2 x‖ ^ 2 ≠ 0 := by
      have h3 := h.2.2.1 x
      have : ‖y.2 x‖ ^ 2 < 1 := by nlinarith [norm_nonneg (y.2 x)]
      linarith
    exact (contDiffAt_const.sub ((smooth_c x).contDiffAt.norm_sq ℝ)).log h4
  have hquad : ContDiffAt ℝ ∞ (fun y : Param g d × (g.X → Amb d) =>
      S.D.quad (fun x => y.1.2 x) y.2) y := by
    unfold ConditionalData.quad
    refine ContDiffAt.div_const (ContDiffAt.sum fun x _ => ContDiffAt.sum fun x' _ => ?_) _
    exact contDiffAt_const.mul
      (((smooth_frame x).contDiffAt.clm_apply (smooth_c x).contDiffAt).inner ℝ
        ((smooth_frame x').contDiffAt.clm_apply (smooth_c x').contDiffAt))
  exact (hU.add (hlog.div_const _)).sub hquad

theorem at_noise {y : Param g d × (g.X → Amb d)} (h : y ∈ S.good) :
    ContDiffAt ℝ ∞ (fun y : Param g d × (g.X → Amb d) => noiseP S.D y.1 y.2) y := by
  unfold noiseP
  refine ContDiffAt.sum fun Y _ => ContDiffAt.div_const (ContDiffAt.norm_sq ℝ ?_) _
  have h1 : ContDiffAt ℝ ∞ (fun y : Param g d × (g.X → Amb d) => hat (y.1.1 Y)) y :=
    contDiffAt_hat (smooth_v Y).contDiffAt (h.1.1 Y)
  refine h1.sub ?_
  by_cases hQ : ∃ x0, g.Q S.D.φ Y x0 ≠ 0
  · obtain ⟨x0, hx0⟩ := hQ
    have h2 : ContDiffAt ℝ ∞ (fun y : Param g d × (g.X → Amb d) =>
        ∑ x, g.Q S.D.φ Y x • hat (qc S.D y.1 y.2 x)) y := by
      refine ContDiffAt.sum fun x _ => ContDiffAt.const_smul _ ?_
      exact contDiffAt_hat (S.at_qc h.1.1 x (h.1.2.1 x) (h.1.2.2.1 x)) (S.qc_ne h.1 x)
    exact contDiffAt_hat h2 (h.2 Y x0 hx0)
  · have h3 : (fun y : Param g d × (g.X → Amb d) =>
        hat (∑ x, g.Q S.D.φ Y x • hat (qc S.D y.1 y.2 x))) = fun _ => 0 := by
      funext y
      have h4 (x : g.X) : g.Q S.D.φ Y x = 0 := by
        by_contra h5
        exact hQ ⟨x, h5⟩
      simp [h4, hat]
    rw [h3]
    exact contDiffAt_const

theorem at_coreS {y : Param g d × (g.X → Amb d)} (h : y ∈ S.good) :
    ContDiffAt ℝ ∞ (fun y : Param g d × (g.X → Amb d) => coreS S.D y.1 y.2) y :=
  ((S.at_coreA h.1).add (S.at_noise h)).sub
    (((S.at_zed h.1).log (S.zed_pos h.1).ne').div_const _)

/-! ### The base point lies in the domain -/

theorem norm_kappa0 (x : g.X) : ‖kappaP S.D S.p0 x‖ < 1 := by
  set s : Amb (d + 1) := (S.D.centres S.V x : Amb (d + 1)) with hs
  set t : Amb (d + 1) := S.D.pred S.V x with ht
  set κ : Amb d := kappaP S.D S.p0 x with hκ
  have h1 (k : Fin d) : κ k = inner ℝ (S.F0 x (EuclideanSpace.single k 1)) (s - t) := by
    have h2 : inner ℝ (S.F0 x (EuclideanSpace.single k 1)) t = 0 := by
      rw [real_inner_comm]
      exact S.inner_F0 x _
    rw [inner_sub_right, h2, sub_zero]
    have h3 : normalizedExtension (fun V => (S.D.centres V x : Amb (d + 1))) S.v0 = s :=
      normalizedExtension_config _ S.V
    change inner ℝ (S.F0 x _)
      (normalizedExtension (fun V => (S.D.centres V x : Amb (d + 1))) S.v0) = _
    rw [h3]
    rfl
  have h4 : ‖κ‖ ^ 2 = inner ℝ (S.F0 x κ) (s - t) := by
    have h5 : κ = ∑ k, κ k • EuclideanSpace.single k (1 : ℝ) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr κ]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    conv_rhs => rw [h5]
    rw [map_sum, sum_inner, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, real_inner_smul_left, ← h1, sq]
  have h6 : ‖κ‖ ≤ ‖s - t‖ := by
    have h7 := real_inner_le_norm (S.F0 x κ) (s - t)
    rw [← h4, S.norm_F0] at h7
    rcases eq_or_lt_of_le (norm_nonneg κ) with h | h
    · rw [← h]
      exact norm_nonneg _
    · rw [sq] at h7
      exact le_of_mul_le_mul_left h7 h
  have h8 := S.margin x
  have := S.sigma_pos
  have := S.tau_lt
  refine h6.trans_lt ?_
  rw [← hs, ← ht] at h8
  linarith

theorem base_good0 (z : EuclidCoords g.X d) : (S.p0, cuts S.D z) ∈ S.good0 := by
  refine ⟨fun Y => ne_zero_of_norm_one (norm_config S.V Y), fun x => ?_,
    fun x => S.norm_cuts_lt z x, ?_, ?_, S.norm_kappa0⟩
  · change ∑ Y, g.P S.D.φ S.D.incoming.K x Y • hat (S.v0 Y) ≠ 0
    intro h
    have h1 := S.norm_pred x
    rw [← S.predP_config, predP] at h1
    change ‖hat (∑ Y, g.P S.D.φ S.D.incoming.K x Y • hat (S.v0 Y))‖ = 1 at h1
    rw [h] at h1
    simp [hat] at h1
  · change qc S.D S.p0 (cuts S.D z) ∈ _
    rw [S.qc_p0]
    obtain ⟨h1, h2⟩ := (mem_ambientChart_chart _ _).mp (S.chartq z).2
    exact (mem_ambientChart_chart _ _).mpr
      ⟨h1, fun e => (h2 e).trans (half_lt_self S.tau_pos)⟩
  · refine (mem_ambientChart_chart _ _).mpr
      ⟨fun Y => ne_zero_of_norm_one (norm_config S.V Y), fun e => ?_⟩
    change ‖hat (S.v0 e.1) - hat (S.v0 e.tip)‖ < _
    rw [S.hat_v0, S.hat_v0]
    have h1 : ‖S.v0 e.1 - S.v0 e.tip‖ < S.D.tests.τ := S.hV e
    exact h1.trans (by linarith [S.tau_pos])

private theorem hat_q (z : EuclidCoords g.X d) (x : g.X) :
    hat (qc S.D S.p0 (cuts S.D z) x) = S.D.q S.V S.E z x := by
  rw [S.qc_p0]
  exact hat_eq_self ((S.chartq z).1 x)

/-- The block means do not vanish at the base point. -/
theorem base_mean (z : EuclidCoords g.X d) (Y : g.Y) (x0 : g.X)
    (hx0 : g.Q S.D.φ Y x0 ≠ 0) :
    ∑ x, g.Q S.D.φ Y x • hat (qc S.D S.p0 (cuts S.D z) x) ≠ 0 := by
  obtain ⟨γ, N₀, -, h⟩ := S.conv
  have hW : Continuous (S.D.WM S.V S.E N₀) := (h N₀ le_rfl).2.1.1.continuous
  set rest : EuclidCoords g.X d → ℝ := fun z => coreA S.D S.p0 (cuts S.D z) -
    Real.log (zed S.D S.p0 (cuts S.D z)) / S.D.b +
    S.D.quad (fun x => S.p0.2 x) (sites z) + penSum S.D N₀ S.p0 z with hrest
  have hsite (x : g.X) : Continuous fun z : EuclidCoords g.X d => euclidSite z x := by
    unfold euclidSite
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => continuous_apply (x, a))
  have hcuts : Continuous fun z => cuts S.D z :=
    continuous_pi fun x => (contDiff_cutCoord _ S.tau_pos).continuous.comp (hsite x)
  have hpair : Continuous fun z => (S.p0, cuts S.D z) := continuous_const.prodMk hcuts
  have hrc : Continuous rest := by
    have h1 : Continuous fun z => coreA S.D S.p0 (cuts S.D z) :=
      continuous_iff_continuousAt.mpr fun z =>
        (S.at_coreA (S.base_good0 z)).continuousAt.comp (f := fun z => (S.p0, cuts S.D z))
          hpair.continuousAt
    have h2 : Continuous fun z => Real.log (zed S.D S.p0 (cuts S.D z)) :=
      continuous_iff_continuousAt.mpr fun z =>
        ((S.at_zed (S.base_good0 z)).log (S.zed_pos (S.base_good0 z)).ne'
          ).continuousAt.comp (f := fun z => (S.p0, cuts S.D z)) hpair.continuousAt
    have h3 : Continuous fun z : EuclidCoords g.X d =>
        S.D.quad (fun x => S.p0.2 x) (sites z) := by
      unfold ConditionalData.quad sites
      refine Continuous.div_const (continuous_finsetSum _ fun x _ =>
        continuous_finsetSum _ fun y _ => ?_) _
      exact continuous_const.mul (((S.p0.2 x).continuous.comp (hsite x)).inner
        ((S.p0.2 y).continuous.comp (hsite y)))
    have h4 : Continuous fun z => penSum S.D N₀ S.p0 z := by
      refine continuous_finsetSum _ fun x _ => ?_
      have h5 : Continuous (penH S.D N₀) :=
        (bump2_penDensity S.D.tests S.valid S.D.penCut S.D.wallCut S.b_pos N₀
          ).prim2_facts.1.continuous
      refine h5.comp ?_
      have h6 : Continuous fun z : EuclidCoords g.X d =>
          radial S.D.radial (euclidSite z x) :=
        (contDiff_radial _).continuous.comp (hsite x)
      exact ((continuous_const.add (continuous_const.mul h6)).sub
        (continuous_const.inner (hsite x)))
    exact ((h1.sub (h2.div_const _)).add h3).add h4
  have hnoise : Continuous fun z => noiseP S.D S.p0 (cuts S.D z) := by
    have h1 : (fun z => noiseP S.D S.p0 (cuts S.D z)) =
        fun z => S.D.WM S.V S.E N₀ z - rest z := by
      funext z
      have h2 := S.WM_eq S.V S.F0 N₀ z (fun x => S.qc_ne (S.base_good0 z) x)
      rw [S.coe_F0] at h2
      have h3 : phiM S.D N₀ (fun Y => (S.V Y : Amb (d + 1)), S.F0) z =
          rest z + noiseP S.D S.p0 (cuts S.D z) := by
        change phiM S.D N₀ S.p0 z = _
        simp only [phiM, coreS, hrest]
        ring
      rw [h2, h3]
      ring
    rw [h1]
    exact hW.sub hrc
  have hmean := blockMean_ne_zero (X := g.X) (Y := g.Y) S.hd S.D.trunc S.tau_pos S.tau_lt
    (fun Y x => g.Q S.D.φ Y x) S.Q_nonneg S.Q_block (S.D.pred S.V) S.E S.frame S.v0
    (fun Y => norm_config S.V Y)
    (by
      refine hnoise.congr fun z => ?_
      unfold noiseP
      refine Finset.sum_congr rfl fun Y _ => ?_
      have h1 : hat (S.p0.1 Y) = S.v0 Y := S.hat_v0 Y
      simp only [h1, S.hat_q]
      rfl)
    z Y x0 hx0
  simp only [S.hat_q]
  exact hmean

theorem base_good (z : EuclidCoords g.X d) : (S.p0, cuts S.D z) ∈ S.good :=
  ⟨S.base_good0 z, fun Y x0 h => S.base_mean z Y x0 h⟩

/-! ### The parameter neighbourhood -/

theorem isCompact_cuts : IsCompact (range (cuts S.D : EuclidCoords g.X d → g.X → Amb d)) := by
  set R : ℝ := S.D.tests.τ with hR
  have hsite (x : g.X) : Continuous fun z : EuclidCoords g.X d => euclidSite z x := by
    unfold euclidSite
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => continuous_apply (x, a))
  have hcuts : Continuous (cuts S.D : EuclidCoords g.X d → g.X → Amb d) :=
    continuous_pi fun x => (contDiff_cutCoord _ S.tau_pos).continuous.comp (hsite x)
  have h1 : range (cuts S.D : EuclidCoords g.X d → g.X → Amb d) =
      cuts S.D '' closedBall 0 R := by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro - ⟨z, rfl⟩
    classical
    set w : EuclidCoords g.X d := fun q => if ‖euclidSite z q.1‖ ≤ R then z q else 0 with hw
    have h2 (x : g.X) : euclidSite w x = if ‖euclidSite z x‖ ≤ R then euclidSite z x else 0 := by
      ext a
      change w (x, a) = _
      simp only [hw]
      split_ifs <;> rfl
    refine ⟨w, mem_closedBall_zero_iff.mpr ?_, funext fun x => ?_⟩
    · refine (pi_norm_le_iff_of_nonneg S.tau_pos.le).mpr fun q => ?_
      simp only [hw]
      split_ifs with h
      · exact (PiLp.norm_apply_le (euclidSite z q.1) q.2).trans h
      · simpa using S.tau_pos.le
    · simp only [cuts, h2]
      split_ifs with h
      · rfl
      · have h3 : 1/16 ≤ ‖euclidSite z x‖ / S.D.tests.τ := by
          rw [le_div_iff₀ S.tau_pos]
          have h4 := S.tau_pos
          rw [← hR] at h4 ⊢
          linarith [not_le.mp h]
        rw [cutCoord, cutCoord, S.D.trunc.zero _ h3, zero_smul, smul_zero]
  rw [h1]
  exact (isCompact_closedBall _ _).image hcuts

/-- Parameters at which the potential is smooth for every coordinate. -/
@[expose] def nbhd : Set (Param g d) := {p | ∀ z : EuclidCoords g.X d, (p, cuts S.D z) ∈ S.good}

theorem isOpen_nbhd : IsOpen S.nbhd := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  have h := S.isCompact_cuts.eventually_forall_of_forall_eventually (x₀ := p)
    (P := fun p c => (p, c) ∈ S.good) (by
      rintro - ⟨z, rfl⟩
      exact S.isOpen_good.mem_nhds (hp z))
  filter_upwards [h] with p' hp' z using hp' _ ⟨z, rfl⟩

theorem p0_mem : S.p0 ∈ S.nbhd := S.base_good

end Setup

end SigmaModel.GradCompactLift
