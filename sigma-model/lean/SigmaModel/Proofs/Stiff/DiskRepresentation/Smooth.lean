module

public import SigmaModel.Proofs.Stiff.DiskRepresentation.Site
public import SigmaModel.Proofs.Stiff.DiskExtension.Inputs

/-!
# DiskRepresentation: the potential on the disk is smooth and bounded (P2:L2783–2796)

In projection coordinates at the centres, the fine spins stay in the chart of the incoming
energy and of the history factor, so `diskBase` is smooth on a neighbourhood of the closed disk
and it is bounded there together with its gradient.
-/

public section

namespace SigmaModel.DiskRepresentation

open Compact Stiff Finset
open scoped RealInnerProductSpace Topology

variable {g : Grid} {d : ℕ}

/-- What is used of the data at one coarse field `V`, with frames `e` at the centres. -/
structure Setting (D : ConditionalData g d) (V : Config g.Y (d+1))
    (e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)) : Prop where
  orth : ∀ x a, ⟪(D.centres V x : Amb (d+1)), e x a⟫ = 0
  valid : D.tests.Valid
  σ_le : D.tests.σ ≤ 1/128
  b_pos : 0 < D.b
  chartV : V ∈ chart (4 * D.tests.τ)
  near : ∀ q : Config g.X (d+1),
    (∀ x, ‖(q x : Amb (d+1)) - D.centres V x‖ ≤ 6 * D.tests.σ) →
      q ∈ chart D.tests.τ ∧ ∀ Y, g.mean D.φ q Y ≠ 0
  smoothU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension D.incoming.U)
    (ambientChart (chart D.tests.τ))
  history : ∃ Ch ch vh : ℝ, 0 ≤ vh ∧ D.HistoryControl Ch ch vh

/-- The fine spins in projection coordinates. -/
@[expose] noncomputable def spins (D : ConditionalData g d) (V : Config g.Y (d+1))
    (e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)) (u : g.X → Amb d) : g.X → Amb (d+1) :=
  fun x => spinAt (D.centres V x : Amb (d+1)) (e x) (u x)

/-- `diskBase` on the sites of the grid. -/
@[expose] noncomputable def core (D : ConditionalData g d) (V : Config g.Y (d+1))
    (e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)) (u : g.X → Amb d) : ℝ :=
  normalizedExtension (fun q' =>
    D.incoming.U q' + g.Wzero D.φ q' V - Real.log (D.Z (q',V))/D.b) (spins D V e u) +
  (∑ x, Real.log (1-‖u x‖^2))/(2*D.b)

/-- A neighbourhood of the closed disk. -/
@[expose] def box (g : Grid) (d : ℕ) (σ : ℝ) : Set (g.X → Amb d) := {u | ∀ x, ‖u x‖ < 3 * σ}

theorem isOpen_box (σ : ℝ) : IsOpen (box g d σ) := by
  unfold box
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun x =>
    isOpen_lt (continuous_apply x).norm continuous_const

variable {D : ConditionalData g d} {V : Config g.Y (d+1)} {e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)}

theorem norm_lt_one_of_box (H : Setting D V e) {u : g.X → Amb d} (hu : u ∈ box g d D.tests.σ)
    (x : g.X) : ‖u x‖ < 1 :=
  (hu x).trans_le (by linarith [H.σ_le])

theorem exists_config (H : Setting D V e) {u : g.X → Amb d} (hu : u ∈ box g d D.tests.σ) :
    ∃ q : Config g.X (d+1), (fun x => (q x : Amb (d+1))) = spins D V e u ∧
      q ∈ chart D.tests.τ ∧ ∀ Y, g.mean D.φ q Y ≠ 0 := by
  have hS (x : g.X) : ‖(D.centres V x : Amb (d+1))‖ = 1 := by simp
  have hn (x : g.X) : ‖spins D V e u x‖ = 1 :=
    norm_spinAt_sq (e x) (hS x) (H.orth x) (norm_lt_one_of_box H hu x).le
  let q : Config g.X (d+1) := fun x => ⟨spins D V e u x, by simpa using hn x⟩
  refine ⟨q, rfl, H.near q fun x => ?_⟩
  refine (norm_spinAt_sub_le (e x) (hS x) (H.orth x) (norm_lt_one_of_box H hu x).le).trans ?_
  linarith [hu x]

private theorem log_normalizedExtension {X : Type*} {n : ℕ} (F : Config X n → ℝ)
    (v : X → Amb n) :
    normalizedExtension (fun q => Real.log (F q)) v = Real.log (normalizedExtension F v) := by
  unfold normalizedExtension
  split_ifs
  · rfl
  · rw [Real.log_zero]

private theorem historyLog_coe (q : Config g.X (d+1)) :
    CentreDiskExtension.historyLog D V (fun x => (q x : Amb (d+1))) = Real.log (D.Z (q, V)) := by
  have h : (Sum.elim (fun x => (q x : Amb (d+1))) fun Y => (V Y : Amb (d+1))) =
      fun i => (joinState (q, V) i : Amb (d+1)) := by
    funext i
    rcases i with x | Y <;> rfl
  rw [CentreDiskExtension.historyLog, h, CompactLocalCentres.normalizedExtension_coe]
  rfl

/-- The expression of `core` whose terms are smooth separately. -/
theorem core_eq (H : Setting D V e) {u : g.X → Amb d} (hu : u ∈ box g d D.tests.σ) :
    core D V e u = normalizedExtension D.incoming.U (spins D V e u) +
      (∑ Y, ‖(V Y : Amb (d+1)) - hat (∑ x, g.Q D.φ Y x • spins D V e u x)‖ ^ 2 / 2) -
      CentreDiskExtension.historyLog D V (spins D V e u) / D.b +
      (∑ x, Real.log (1-‖u x‖^2))/(2*D.b) := by
  obtain ⟨q, hq, -, -⟩ := exists_config H hu
  unfold core
  rw [← hq, CompactLocalCentres.normalizedExtension_coe,
    CompactLocalCentres.normalizedExtension_coe, historyLog_coe]
  rfl

private theorem contDiffAt_spins (H : Setting D V e) {u : g.X → Amb d}
    (hu : u ∈ box g d D.tests.σ) : ContDiffAt ℝ (⊤ : ℕ∞) (spins D V e) u := by
  refine contDiffAt_pi.mpr fun x => ?_
  have hx : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : g.X → Amb d => u x) u :=
    (contDiff_apply ℝ (Amb d) x).contDiffAt
  have h1 : 1 - ‖u x‖ ^ 2 ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (norm_lt_one_of_box H hu x) two_ne_zero)).ne'
  unfold spins spinAt
  exact (((contDiffAt_const.sub (hx.norm_sq ℝ)).sqrt h1).smul contDiffAt_const).add
    ((e x).toContinuousLinearMap.contDiff.contDiffAt.comp u hx)

theorem contDiffOn_core (H : Setting D V e) :
    ContDiffOn ℝ (⊤ : ℕ∞) (core D V e) (box g d D.tests.σ) := by
  intro u hu
  refine ContDiffAt.contDiffWithinAt ?_
  have heq : core D V e =ᶠ[𝓝 u] fun u =>
      normalizedExtension D.incoming.U (spins D V e u) +
      (∑ Y, ‖(V Y : Amb (d+1)) - hat (∑ x, g.Q D.φ Y x • spins D V e u x)‖ ^ 2 / 2) -
      CentreDiskExtension.historyLog D V (spins D V e u) / D.b +
      (∑ x, Real.log (1-‖u x‖^2))/(2*D.b) :=
    Filter.mem_of_superset ((isOpen_box _).mem_nhds hu) fun v hv => core_eq H hv
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  obtain ⟨q, hq, hqc, hmean⟩ := exists_config H hu
  have hs := contDiffAt_spins H hu
  have hU : ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension D.incoming.U) (spins D V e u) := by
    have hopen : IsOpen (ambientChart (chart D.tests.τ : Set (Config g.X (d+1)))) := by
      refine CompactLocalCentres.isOpen_ambientChart _ ?_
      unfold chart
      rw [Set.ofPred_forall]
      refine isOpen_iInter_of_finite fun b => isOpen_lt ?_ continuous_const
      unfold chord
      fun_prop
    refine H.smoothU.contDiffAt (hopen.mem_nhds ?_)
    rw [← hq]
    exact CompactLocalCentres.ambientChart_coe _ q hqc
  have hZ : ContDiffAt ℝ (⊤ : ℕ∞) (CentreDiskExtension.historyLog D V) (spins D V e u) := by
    obtain ⟨Ch, ch, vh, hvh, hh⟩ := H.history
    rw [← hq]
    exact (CentreDiskExtension.history_bounds D hh hvh V H.chartV q hqc).1
  refine ContDiffAt.add (ContDiffAt.sub (ContDiffAt.add (hU.comp u hs) ?_)
    ((hZ.comp u hs).div_const _)) (ContDiffAt.div_const (ContDiffAt.sum fun x _ => ?_) _)
  · refine ContDiffAt.sum fun Y _ => ?_
    have hm : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => ∑ x, g.Q D.φ Y x • spins D V e u x) u :=
      ContDiffAt.sum fun x _ => (contDiffAt_pi.mp hs x).const_smul (g.Q D.φ Y x)
    have hm0 : (∑ x, g.Q D.φ Y x • spins D V e u x) ≠ 0 := by
      rw [← hq]
      exact hmean Y
    have hhat : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun u => hat (∑ x, g.Q D.φ Y x • spins D V e u x)) u := by
      unfold hat
      exact ((hm.norm ℝ hm0).inv (norm_ne_zero_iff.mpr hm0)).smul hm
    exact ((contDiffAt_const.sub hhat).norm_sq ℝ).div_const _
  · have hx : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : g.X → Amb d => u x) u :=
      (contDiff_apply ℝ (Amb d) x).contDiffAt
    have h1 : 1 - ‖u x‖ ^ 2 ≠ 0 :=
      (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (norm_lt_one_of_box H hu x) two_ne_zero)).ne'
    exact (contDiffAt_const.sub (hx.norm_sq ℝ)).log h1

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Classical in
theorem diskBase_eq (emb : g.X ↪ ι) (z : EuclidCoords ι d) :
    diskBase D V (fun x => e x) emb z = core D V e (fun x => euclidSite z (emb x)) +
      ∑ x : ι, if x ∈ Set.range emb then 0 else ‖euclidSite z x‖ ^ 2 / 2 := by
  unfold diskBase core spins
  congr

omit [DecidableEq ι] in
private theorem contDiff_euclidSite (x : ι) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclidCoords ι d => euclidSite z x) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclidCoords ι d => fun a => z (x, a)) :=
    contDiff_pi.mpr fun a => contDiff_apply ℝ ℝ (x, a)
  exact (PiLp.contDiff_toLp (p := 2)).comp h

/-- The open set in the coordinates on `ι` over `box`. -/
private def nbhd (g : Grid) (σ : ℝ) (emb : g.X ↪ ι) : Set (EuclidCoords ι d) :=
  (fun z x => euclidSite z (emb x)) ⁻¹' box g d σ

omit [DecidableEq ι] in
private theorem isOpen_nbhd (σ : ℝ) (emb : g.X ↪ ι) : IsOpen (nbhd (d := d) g σ emb) :=
  (isOpen_box σ).preimage (continuous_pi fun x => (contDiff_euclidSite (emb x)).continuous)

private theorem contDiffOn_nbhd (H : Setting D V e) (emb : g.X ↪ ι) :
    ContDiffOn ℝ (⊤ : ℕ∞) (diskBase D V (fun x => e x) emb) (nbhd g D.tests.σ emb) := by
  classical
  rw [funext (diskBase_eq (D := D) (V := V) (e := e) emb)]
  refine ContDiffOn.add ?_ (ContDiffOn.sum fun x _ => ?_)
  · exact (contDiffOn_core H).comp
      (contDiff_pi.mpr fun x => contDiff_euclidSite (emb x)).contDiffOn fun z hz => hz
  · split_ifs
    · exact contDiffOn_const
    · exact (((contDiff_euclidSite x).norm_sq ℝ).div_const _).contDiffOn

/-- The closed disk. -/
private def closedDisk (ι : Type) (d : ℕ) (σ : ℝ) : Set (EuclidCoords ι d) :=
  {z | ∀ x, ‖euclidSite z x‖ ≤ diskRadius σ}

omit [DecidableEq ι] in
private theorem isCompact_closedDisk (σ : ℝ) : IsCompact (closedDisk ι d σ) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · unfold closedDisk
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun x =>
      isClosed_le (contDiff_euclidSite x).continuous.norm continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : EuclidCoords ι d))
      (r := diskRadius σ)).subset fun z hz => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (show 0 ≤ diskRadius σ by
      unfold diskRadius; positivity)]
    intro c
    exact (PiLp.norm_apply_le (euclidSite z c.1) c.2).trans (hz c.1)

omit [DecidableEq ι] in
theorem isOpen_diskDomain (σ : ℝ) : IsOpen (diskDomain (ι := ι) (d := d) σ) := by
  unfold diskDomain
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun x =>
    isOpen_lt (contDiff_euclidSite x).continuous.norm continuous_const

omit [DecidableEq ι] in
theorem volume_diskDomain_lt_top (σ : ℝ) :
    MeasureTheory.volume (diskDomain (ι := ι) (d := d) σ) < ⊤ := by
  have h : diskDomain (ι := ι) (d := d) σ ⊆ closedDisk ι d σ := fun _ hz x => (hz x).le
  exact (MeasureTheory.measure_mono h).trans_lt (isCompact_closedDisk σ).measure_lt_top

omit [Fintype ι] [DecidableEq ι] in
private theorem closedDisk_subset (H : Setting D V e) (emb : g.X ↪ ι) :
    closedDisk ι d D.tests.σ ⊆ nbhd g D.tests.σ emb := by
  have hσ : 0 < D.tests.σ := H.valid.2.2.2.2.2.2.2.2.2.2.1
  intro z hz x
  refine ((hz (emb x)).trans (diskRadius_le_two_mul hσ.le)).trans_lt ?_
  linarith

theorem contDiffOn_diskBase (H : Setting D V e) (emb : g.X ↪ ι) :
    ContDiffOn ℝ (⊤ : ℕ∞) (diskBase D V (fun x => e x) emb) (diskDomain D.tests.σ) :=
  (contDiffOn_nbhd H emb).mono fun _ hz => closedDisk_subset H emb fun x => (hz x).le

/-- The potential and its gradient are bounded on the disk. -/
theorem diskBase_bounds (H : Setting D V e) (emb : g.X ↪ ι) :
    ∃ K : ℝ, ∀ z ∈ diskDomain (d := d) D.tests.σ,
      |diskBase D V (fun x => e x) emb z| ≤ K ∧
      ∀ x, ‖euclidSite (euclidGrad (diskBase D V (fun x => e x) emb) z) x‖ ≤ K := by
  have hsm := contDiffOn_nbhd H emb
  have hsub := closedDisk_subset (ι := ι) H emb
  obtain ⟨K₀, hK₀⟩ := (isCompact_closedDisk D.tests.σ).exists_bound_of_continuousOn
    (hsm.continuousOn.mono hsub)
  have hd : ContinuousOn (fderiv ℝ (diskBase D V (fun x => e x) emb))
      (nbhd g D.tests.σ emb) :=
    hsm.continuousOn_fderiv_of_isOpen (isOpen_nbhd _ _) (by simp)
  obtain ⟨K₁, hK₁⟩ := (isCompact_closedDisk D.tests.σ).exists_bound_of_continuousOn
    (hd.mono hsub)
  refine ⟨max K₀ (∑ _a : Fin d, K₁), fun z hz => ?_⟩
  have hz' : z ∈ closedDisk ι d D.tests.σ := fun x => (hz x).le
  refine ⟨(hK₀ z hz').trans (le_max_left _ _), fun x => ?_⟩
  refine le_trans ?_ (le_max_right _ _)
  set v := euclidSite (euclidGrad (diskBase D V (fun x => e x) emb) z) x with hv
  have hv' (a : Fin d) : ‖v a‖ ≤ K₁ := by
    change ‖fderiv ℝ (diskBase D V (fun x => e x) emb) z (Pi.single (x, a) 1)‖ ≤ K₁
    refine ((fderiv ℝ (diskBase D V (fun x => e x) emb) z).le_opNorm _).trans ?_
    rw [Pi.norm_single, norm_one, mul_one]
    exact hK₁ z hz'
  calc ‖v‖ = ‖∑ a, EuclideanSpace.single a (v a)‖ := by
        congr 1
        ext a
        simp [Finset.sum_apply, Pi.single_apply]
    _ ≤ ∑ a, ‖EuclideanSpace.single a (v a)‖ := norm_sum_le _ _
    _ ≤ ∑ _a : Fin d, K₁ := sum_le_sum fun a _ => by
        rw [PiLp.norm_single]
        exact hv' a

end SigmaModel.DiskRepresentation
