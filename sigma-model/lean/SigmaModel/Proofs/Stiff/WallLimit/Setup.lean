module

public import SigmaModel.Proofs.Stiff.WallLimit.Change
public import SigmaModel.Defs.Stiff.Input
public import SigmaModel.Defs.Moves.Rules

/-!
# ConditionalWallLimit: the data in ambient coordinates (P2:L2465–2497)

The hypotheses of `ConditionalWallLimit.Stmt` are bundled in `Setup`. The frame, the spins,
the block means and the centre coordinates are written as functions of an ambient coarse field
`w` and of cut tangent coordinates `u`.
-/

public section

open MeasureTheory Set Filter SigmaModel.Compact SigmaModel.Stiff SigmaModel.CompactLocalCentres
open scoped Topology Matrix

namespace SigmaModel.ConditionalWallLimit

noncomputable section

variable {d : ℕ} {g : Grid}

/-! ## Tangent frames under the local rotation -/

/-- The local rotation of a tangent frame at `T` to a tangent frame at `T'`. -/
theorem transport_frame {T T' : Amb (d+1)} (e : Amb d →ₗᵢ[ℝ] Amb (d+1)) (hT : ‖T‖ = 1)
    (hT' : ‖T'‖ = 1) (h : 1 + inner ℝ T T' ≠ 0) (he : ∀ a, inner ℝ T (e a) = 0) :
    ∃ e' : Amb d →ₗᵢ[ℝ] Amb (d+1), (∀ a, e' a = transport T T' (e a)) ∧
      ∀ a, inner ℝ T' (e' a) = 0 := by
  have htan : ∀ a, inner ℝ T' (transport T T' (e a)) = 0 := by
    intro a
    unfold transport
    rw [inner_sub_right, real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, hT',
      real_inner_comm T T']
    field_simp
    ring
  have hnorm : ∀ a, ‖transport T T' (e a)‖ = ‖a‖ := by
    intro a
    have h1 : inner ℝ (e a) (T + T') = inner ℝ T' (e a) := by
      rw [inner_add_right, real_inner_comm T, he, zero_add, real_inner_comm]
    have h2 : ‖T + T'‖^2 = 2 * (1 + inner ℝ T T') := by
      rw [norm_add_sq_real, hT, hT']
      ring
    have h3 : ‖transport T T' (e a)‖^2 = ‖a‖^2 := by
      unfold transport
      rw [norm_sub_sq_real, real_inner_smul_right, h1, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs, h2, e.norm_map]
      field_simp
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3
  let L : Amb d →ₗ[ℝ] Amb (d+1) :=
    { toFun := fun a => transport T T' (e a)
      map_add' := fun a b => by
        simp only [transport, map_add, inner_add_right, add_div, add_smul]
        abel
      map_smul' := fun c a => by
        simp only [transport, map_smul, real_inner_smul_right, RingHom.id_apply, smul_sub,
          smul_smul, mul_div_assoc] }
  exact ⟨⟨L, hnorm⟩, fun _ => rfl, htan⟩

/-! ## The bundled hypotheses -/

/-- The hypotheses of the wall limit at one coarse field. -/
structure Setup (g : Grid) (d : ℕ) where
  D : ConditionalData g d
  V : Config g.Y (d+1)
  E : Frame d g.X
  two_le : 2 ≤ d
  c : ℝ
  B : ℝ
  a : ℝ
  csp : ℝ
  M' : ℝ
  p : ℝ
  Cc : ℝ
  ac : ℝ
  Ch : ℝ
  ch : ℝ
  vh : ℝ
  M : ℕ → ℝ
  Ader : ℕ → ℝ
  j : ℕ
  input : D.Input c B a csp M' p Cc ac Ch ch vh M Ader j
  centres_chart : ∀ V ∈ chart (2*D.tests.τ), ∀ q : Config g.X (d+1),
    (∀ x, residualChord q (D.centres V) x ≤ 2*D.tests.σ) → q ∈ chart (D.tests.τ/2)
  V_mem : V ∈ chart (2*D.tests.τ)
  frame : Stiff.IsFrame (D.pred V) E
  close : ∀ x, ‖(D.centres V x : Amb (d+1)) - D.pred V x‖ + 2*D.tests.σ < D.tests.τ/32
  convex : ∃ (γ : ℝ) (N₀ : ℕ), 0 < γ ∧ ∀ m ≥ N₀, EuclidPotential (D.WM V E m) γ

namespace Setup

variable (S : Setup g d)

theorem legal (S : Setup g d) : g.Legal := S.input.1
theorem bump : IsBump S.D.φ := S.input.2.1
theorem valid : S.D.tests.Valid := S.input.2.2.1

theorem stepRegular : Pred.StepRegular S.D.tests.τ S.csp S.D.b S.M S.M' S.p
    S.D.incoming.U S.D.incoming.K :=
  S.input.2.2.2.2.2.1

theorem tau_pos : 0 < S.D.tests.τ := S.valid.2.2.2.2.1
theorem tau_lt : S.D.tests.τ < 1 := S.valid.2.2.2.2.2.1
theorem sigma_pos : 0 < S.D.tests.σ := S.valid.2.2.2.2.2.2.2.2.2.2.1
theorem zeta_pos : 0 < S.D.tests.ζ := S.valid.2.2.1

theorem kd_pos : 0 < S.D.tests.kpen * S.D.tests.δ :=
  mul_pos S.valid.2.1 S.valid.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem b_pos : 0 < S.D.b := by
  have h := S.input.2.2.2.2.2.2.1
  have := S.tau_pos
  exact lt_of_lt_of_le (by positivity) h

theorem centres_smooth (x : g.X) : ContDiffOn ℝ (⊤ : ℕ∞)
    (normalizedExtension (fun V => (S.D.centres V x : Amb (d+1))))
    (ambientChart (chart (4 * S.D.tests.τ))) := by
  obtain ⟨_, h⟩ := S.input.2.2.2.2.2.2.2.1
  exact h.2.1.2.2 x

theorem history : S.D.HistoryControl S.Ch S.ch S.vh := S.input.2.2.2.2.2.2.2.2

/-- The history partition function on ambient fields. -/
@[expose] def Zl (v : g.X ⊕ g.Y → Amb (d+1)) : ℝ :=
  normalizedExtension (S.D.Z ∘ splitState) v

theorem Z_smooth : ContDiffOn ℝ (⊤ : ℕ∞) S.Zl
    (ambientChart (splitState ⁻¹' S.D.HistoryDomain)) :=
  S.history.2.1

theorem isOpen_history :
    IsOpen (ambientChart (splitState ⁻¹' S.D.HistoryDomain) : Set (g.X ⊕ g.Y → Amb (d+1))) := by
  refine isOpen_ambientChart _ (IsOpen.preimage ?_ ((isOpen_chart _).prod (isOpen_chart _)))
  exact (continuous_pi fun x => continuous_apply (Sum.inl x)).prodMk
    (continuous_pi fun y => continuous_apply (Sum.inr y))

/-! ## The maps -/

/-- The base coarse field as an ambient field. -/
@[expose] def w0 : g.Y → Amb (d+1) := fun Y => (S.V Y : Amb (d+1))

/-- The prediction before normalization. -/
@[expose] def preF (w : g.Y → Amb (d+1)) (x : g.X) : Amb (d+1) :=
  ∑ Y, g.P S.D.φ S.D.incoming.K x Y • hat (w Y)

@[expose] def tanF (w : g.Y → Amb (d+1)) (x : g.X) : Amb (d+1) := hat (S.preF w x)

@[expose] def frm (w : g.Y → Amb (d+1)) (x : g.X) (a : Amb d) : Amb (d+1) :=
  transport (S.D.pred S.V x) (S.tanF w x) (S.E x a)

@[expose] def spin (w : g.Y → Amb (d+1)) (u : EuclidCoords g.X d) (x : g.X) : Amb (d+1) :=
  spinAt (S.tanF w x) (S.frm w x) (euclidSite u x)

@[expose] def meanF (w : g.Y → Amb (d+1)) (u : EuclidCoords g.X d) (Y : g.Y) : Amb (d+1) :=
  ∑ x, g.Q S.D.φ Y x • S.spin w u x

@[expose] def cenF (w : g.Y → Amb (d+1)) (x : g.X) : Amb (d+1) :=
  normalizedExtension (fun V' => (S.D.centres V' x : Amb (d+1))) w

@[expose] def cco (w : g.Y → Amb (d+1)) (x : g.X) : Amb d :=
  frameCoord (S.frm w x) (S.cenF w x)

/-- The radial chord at one site. -/
@[expose] def sx (w : g.Y → Amb (d+1)) (z : EuclidCoords g.X d) (x : g.X) : ℝ :=
  radialChord S.D.radial (euclidSite z x) (S.cco w x)

/-- The cut coordinates. -/
@[expose] def cut (z : EuclidCoords g.X d) : EuclidCoords g.X d :=
  fun p => S.D.trunc.f (‖euclidSite z p.1‖ / S.D.tests.τ) * z p

@[expose] def cutSet : Set (EuclidCoords g.X d) :=
  S.cut '' {z | ∀ x, ‖euclidSite z x‖ ≤ S.D.tests.τ/16}

theorem site_cut (z : EuclidCoords g.X d) (x : g.X) :
    euclidSite (S.cut z) x = cutCoord S.D.trunc S.D.tests.τ (euclidSite z x) := by
  ext a
  simp [euclidSite, cut, cutCoord]

theorem norm_site_cut_le (z : EuclidCoords g.X d) (x : g.X) :
    ‖euclidSite (S.cut z) x‖ ≤ S.D.tests.τ/16 := by
  have hτ := S.tau_pos
  rw [S.site_cut, cutCoord, norm_smul, Real.norm_of_nonneg (S.D.trunc.bounds _).1]
  by_cases h : (1/16 : ℝ) ≤ ‖euclidSite z x‖ / S.D.tests.τ
  · rw [S.D.trunc.zero _ h, zero_mul]
    positivity
  · rw [not_le, div_lt_iff₀ hτ] at h
    have := mul_le_of_le_one_left (norm_nonneg (euclidSite z x))
      (S.D.trunc.bounds (‖euclidSite z x‖ / S.D.tests.τ)).2
    linarith

theorem cut_eq_self {z : EuclidCoords g.X d}
    (h : ∀ x, ‖euclidSite z x‖ ≤ S.D.tests.τ/32) : S.cut z = z := by
  have hτ := S.tau_pos
  funext p
  have h1 : ‖euclidSite z p.1‖ / S.D.tests.τ ≤ 1/32 := by
    rw [div_le_iff₀ hτ]
    linarith [h p.1]
  rw [cut, S.D.trunc.one _ h1, one_mul]

theorem continuous_site (x : g.X) : Continuous fun z : EuclidCoords g.X d => euclidSite z x :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => continuous_apply (x, a))

theorem continuous_cut : Continuous S.cut := by
  refine continuous_pi fun p => ?_
  exact (S.D.trunc.smooth.continuous.comp
    ((continuous_site p.1).norm.div_const _)).mul (continuous_apply p)

theorem cut_mem (z : EuclidCoords g.X d) : S.cut z ∈ S.cutSet := by
  have hτ := S.tau_pos
  let z' : EuclidCoords g.X d := fun p =>
    if ‖euclidSite z p.1‖ ≤ S.D.tests.τ/16 then z p else 0
  have hz' : ∀ x, euclidSite z' x =
      if ‖euclidSite z x‖ ≤ S.D.tests.τ/16 then euclidSite z x else 0 := by
    intro x
    by_cases h : ‖euclidSite z x‖ ≤ S.D.tests.τ/16
    · rw [ite_eq_left h]
      ext a
      change z' (x, a) = z (x, a)
      simp only [z', ite_eq_left h]
    · rw [ite_eq_right h]
      ext a
      change z' (x, a) = 0
      simp only [z', ite_eq_right h]
  refine ⟨z', fun x => ?_, ?_⟩
  · rw [hz']
    split_ifs with h
    · exact h
    · rw [norm_zero]
      positivity
  funext q
  by_cases h : ‖euclidSite z q.1‖ ≤ S.D.tests.τ/16
  · simp only [cut, hz', ite_eq_left h]
    simp only [z', ite_eq_left h]
  · have h1 : (1/16 : ℝ) ≤ ‖euclidSite z q.1‖ / S.D.tests.τ := by
      rw [le_div_iff₀ hτ]
      linarith [not_le.1 h]
    simp only [cut, S.D.trunc.zero _ h1, zero_mul]
    simp only [z', ite_eq_right h, mul_zero]

theorem isCompact_cutSet : IsCompact S.cutSet := by
  refine IsCompact.image ?_ S.continuous_cut
  refine (isCompact_univ_pi fun _ : g.X × Fin d =>
    isCompact_Icc (a := -(S.D.tests.τ/16)) (b := S.D.tests.τ/16)).of_isClosed_subset ?_ ?_
  · simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le (continuous_site x).norm continuous_const
  · intro z hz p _
    have h := (PiLp.norm_apply_le (euclidSite z p.1) p.2).trans (hz p.1)
    rw [Real.norm_eq_abs] at h
    exact abs_le.1 h

theorem norm_site_cutSet {u : EuclidCoords g.X d} (hu : u ∈ S.cutSet) (x : g.X) :
    ‖euclidSite u x‖ ≤ S.D.tests.τ/16 := by
  obtain ⟨z, _, rfl⟩ := hu
  exact S.norm_site_cut_le z x

/-! ## The base point -/

/-- The isometry of the base frame. -/
def eiso (x : g.X) : Amb d →ₗᵢ[ℝ] Amb (d+1) := (S.frame x).2.1.choose

theorem E_eq (x : g.X) : S.E x = S.eiso x := (S.frame x).2.1.choose_spec

theorem norm_pred (x : g.X) : ‖S.D.pred S.V x‖ = 1 := (S.frame x).1

theorem pred_tangent (x : g.X) (a : Amb d) : inner ℝ (S.D.pred S.V x) (S.eiso x a) = 0 := by
  have h := (S.frame x).2.2 a
  rwa [S.E_eq] at h

theorem hat_coe (s : Sph (d+1)) : hat (s : Amb (d+1)) = s := by
  have h : ‖(s : Amb (d+1))‖ = 1 := by simp
  rw [hat, h, inv_one, one_smul]

theorem preF_w0 (x : g.X) : S.preF S.w0 x = g.predict S.D.φ S.D.incoming.K S.V x := by
  unfold preF Grid.predict w0
  simp only [hat_coe]

theorem tanF_w0 (x : g.X) : S.tanF S.w0 x = S.D.pred S.V x := by
  rw [tanF, preF_w0]
  rfl

theorem frm_w0 (x : g.X) : S.frm S.w0 x = S.E x := by
  funext a
  have h := (S.frame x).2.2 a
  simp [frm, tanF_w0, transport, h]

theorem cenF_w0 (x : g.X) : S.cenF S.w0 x = (S.D.centres S.V x : Amb (d+1)) :=
  normalizedExtension_coe _ _

/-! ## The good set -/

/-- The conditions under which all maps are smooth and the geometry is that of the base. -/
structure Good (w : g.Y → Amb (d+1)) (u : EuclidCoords g.X d) : Prop where
  nz : ∀ Y, w Y ≠ 0
  dom : w ∈ ambientChart (chart (2 * S.D.tests.τ))
  pre : ∀ x, S.preF w x ≠ 0
  anti : ∀ x, 1 + inner ℝ (S.D.pred S.V x) (S.tanF w x) ≠ 0
  ulin : ∀ x, ‖euclidSite u x‖ < 1
  chartq : S.spin w u ∈ ambientChart (chart S.D.tests.τ)
  mean : ∀ Y, (∀ x, g.Q S.D.φ Y x = 0) ∨ S.meanF w u Y ≠ 0
  close : ∀ x, ‖S.cenF w x - S.tanF w x‖ + 2*S.D.tests.σ < S.D.tests.τ/32

theorem contDiffAt_hat {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {n : WithTop ℕ∞}
    {f : H → Amb (d+1)} {x : H} (hf : ContDiffAt ℝ n f x) (h : f x ≠ 0) :
    ContDiffAt ℝ n (fun y => hat (f y)) x :=
  ((hf.norm ℝ h).inv (norm_ne_zero_iff.2 h)).smul hf

theorem contDiffAt_tanF {w : g.Y → Amb (d+1)} (h1 : ∀ Y, w Y ≠ 0) (h2 : ∀ x, S.preF w x ≠ 0)
    {n : WithTop ℕ∞} (x : g.X) : ContDiffAt ℝ n (fun w => S.tanF w x) w := by
  refine contDiffAt_hat ?_ (h2 x)
  exact ContDiffAt.sum fun Y _ =>
    (contDiffAt_hat (contDiffAt_apply ℝ (Amb (d+1)) Y w) (h1 Y)).const_smul _

/-- The local rotation applied to a smooth vector. -/
theorem contDiffAt_rot {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {n : WithTop ℕ∞}
    {T : Amb (d+1)} {t v : H → Amb (d+1)} {x : H} (ht : ContDiffAt ℝ n t x)
    (hv : ContDiffAt ℝ n v x) (h : 1 + inner ℝ T (t x) ≠ 0) :
    ContDiffAt ℝ n (fun y => transport T (t y) (v y)) x := by
  unfold transport
  exact hv.sub (((ht.inner ℝ hv).div (contDiffAt_const.add (contDiffAt_const.inner ℝ ht))
    h).smul (contDiffAt_const.add ht))

theorem contDiffAt_frm {w : g.Y → Amb (d+1)} (h1 : ∀ Y, w Y ≠ 0) (h2 : ∀ x, S.preF w x ≠ 0)
    (h3 : ∀ x, 1 + inner ℝ (S.D.pred S.V x) (S.tanF w x) ≠ 0) {n : WithTop ℕ∞} (x : g.X)
    (a : Amb d) : ContDiffAt ℝ n (fun w => S.frm w x a) w :=
  contDiffAt_rot (S.contDiffAt_tanF h1 h2 x) contDiffAt_const (h3 x)

/-- The coordinates of one site as a continuous linear map. -/
def siteL (x : g.X) : EuclidCoords g.X d →L[ℝ] Amb d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (x, a))

theorem siteL_apply (x : g.X) (u : EuclidCoords g.X d) : siteL x u = euclidSite u x := (rfl)

theorem contDiff_site (x : g.X) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun u : EuclidCoords g.X d => euclidSite u x :=
  (siteL x).contDiff

theorem contDiffAt_spin {w : g.Y → Amb (d+1)} {u : EuclidCoords g.X d} (h1 : ∀ Y, w Y ≠ 0)
    (h2 : ∀ x, S.preF w x ≠ 0)
    (h3 : ∀ x, 1 + inner ℝ (S.D.pred S.V x) (S.tanF w x) ≠ 0)
    (h4 : ∀ x, ‖euclidSite u x‖ < 1) {n : WithTop ℕ∞} (x : g.X) :
    ContDiffAt ℝ n (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d => S.spin p.1 p.2 x)
      (w, u) := by
  have ht : ContDiffAt ℝ n (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d => S.tanF p.1 x)
      (w, u) := ContDiffAt.comp (g := fun w => S.tanF w x) (f := Prod.fst) (w, u)
        (S.contDiffAt_tanF h1 h2 x) contDiffAt_fst
  have hs : ContDiffAt ℝ n (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d => euclidSite p.2 x)
      (w, u) := (contDiff_site x).contDiffAt.comp (w, u) contDiffAt_snd
  have hsq : 1 - ‖euclidSite u x‖^2 ≠ 0 := by
    have := pow_lt_one₀ (norm_nonneg _) (h4 x) two_ne_zero
    exact (sub_pos.2 this).ne'
  have hr : ContDiffAt ℝ n (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
      Real.sqrt (1 - ‖euclidSite p.2 x‖^2)) (w, u) :=
    (contDiffAt_const.sub (hs.norm_sq ℝ)).sqrt hsq
  have he : ContDiffAt ℝ n (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
      S.eiso x (euclidSite p.2 x)) (w, u) :=
    (S.eiso x).toContinuousLinearMap.contDiff.contDiffAt.comp (w, u) hs
  have hf := contDiffAt_rot (T := S.D.pred S.V x) ht he (h3 x)
  refine ((hr.smul ht).add hf).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => ?_)
  simp only [spin, spinAt, frm, S.E_eq]
  rfl

theorem contDiffAt_cenF {w : g.Y → Amb (d+1)}
    (h : w ∈ ambientChart (chart (4 * S.D.tests.τ))) (x : g.X) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w => S.cenF w x) w :=
  (S.centres_smooth x).contDiffAt
    ((isOpen_ambientChart _ (isOpen_chart _)).mem_nhds h)

omit S in
theorem chart_mono {R n : ℕ} [NeZero R] {s t : ℝ} (h : s ≤ t) :
    chart (n := n) (R := R) s ⊆ chart t :=
  fun _ hq e => (hq e).trans_le h

theorem dom4 {w : g.Y → Amb (d+1)} (h : w ∈ ambientChart (chart (2 * S.D.tests.τ))) :
    w ∈ ambientChart (chart (4 * S.D.tests.τ)) := by
  obtain ⟨h0, hc⟩ := h
  exact ⟨h0, chart_mono (by linarith [S.tau_pos]) hc⟩

/-- The spins at the base field stay in the fine chart. -/
theorem spin_w0_chart {u : EuclidCoords g.X d} (hu : ∀ x, ‖euclidSite u x‖ ≤ S.D.tests.τ/16) :
    S.spin S.w0 u ∈ ambientChart (chart S.D.tests.τ) := by
  have hτ := S.tau_pos
  have hτ1 := S.tau_lt
  have hu1 : ∀ x, ‖euclidSite u x‖ ≤ 1 := fun x => (hu x).trans (by linarith)
  have hs : ∀ x, S.spin S.w0 u x = spinAt (S.D.pred S.V x) (S.eiso x) (euclidSite u x) := by
    intro x
    simp only [spin, tanF_w0, frm_w0, S.E_eq]
  have hn : ∀ x, ‖S.spin S.w0 u x‖ = 1 := fun x => by
    rw [hs]
    exact norm_spinAt _ (S.norm_pred x) (S.pred_tangent x) (hu1 x)
  let q : Config g.X (d+1) := fun x => ⟨S.spin S.w0 u x, by simp [hn x]⟩
  have hc : S.D.centres S.V ∈ chart (S.D.tests.τ/2) := by
    refine S.centres_chart S.V S.V_mem _ fun x => ?_
    rw [residualChord, sub_self, norm_zero]
    linarith [S.sigma_pos]
  have hq : q ∈ chart S.D.tests.τ := by
    intro e
    have hcap : ∀ x, ‖S.spin S.w0 u x - S.D.pred S.V x‖ ≤ S.D.tests.τ/8 := fun x => by
      rw [hs]
      exact (norm_spinAt_sub_le _ (S.norm_pred x) (hu1 x)).trans (by linarith [hu x])
    have hcl : ∀ x, ‖(S.D.centres S.V x : Amb (d+1)) - S.D.pred S.V x‖ < S.D.tests.τ/32 :=
      fun x => by linarith [S.close x, S.sigma_pos]
    exact chord_of_caps hτ (hcap e.1) (hcl e.1) (hc e) (hcl e.tip) (hcap e.tip)
  exact ambientChart_coe (chart S.D.tests.τ) q hq

/-- The good set is a neighbourhood of the base over the compact set of cut coordinates. -/
theorem eventually_good
    (hmean : ∀ u ∈ S.cutSet, ∀ Y, (∀ x, g.Q S.D.φ Y x = 0) ∨ S.meanF S.w0 u Y ≠ 0) :
    ∀ᶠ w in 𝓝 S.w0, ∀ u ∈ S.cutSet, S.Good w u := by
  refine S.isCompact_cutSet.eventually_forall_of_forall_eventually fun u hu => ?_
  have hτ := S.tau_pos
  have hτ1 := S.tau_lt
  have hu16 := S.norm_site_cutSet hu
  have hnz : ∀ Y, S.w0 Y ≠ 0 := fun Y => spin_ne_zero (S.V Y)
  have hpre : ∀ x, S.preF S.w0 x ≠ 0 := by
    intro x h
    have h1 := S.tanF_w0 x
    rw [tanF, h] at h1
    have h2 := S.norm_pred x
    rw [← h1, hat, smul_zero, norm_zero] at h2
    exact zero_ne_one h2
  have hanti : ∀ x, 1 + inner ℝ (S.D.pred S.V x) (S.tanF S.w0 x) ≠ 0 := by
    intro x
    rw [tanF_w0, real_inner_self_eq_norm_sq, norm_pred]
    norm_num
  have hulin : ∀ x, ‖euclidSite u x‖ < 1 := fun x => (hu16 x).trans_lt (by linarith)
  have hdom : S.w0 ∈ ambientChart (chart (2 * S.D.tests.τ)) :=
    ambientChart_coe _ S.V S.V_mem
  have hfst : Tendsto Prod.fst (𝓝 (S.w0, u)) (𝓝 S.w0) := continuous_fst.tendsto _
  have hnz' : ∀ᶠ p : (g.Y → Amb (d+1)) × EuclidCoords g.X d in 𝓝 (S.w0, u),
      ∀ Y, p.1 Y ≠ 0 := by
    refine eventually_all.2 fun Y => ?_
    exact ((continuous_apply Y).comp continuous_fst).continuousAt.eventually_ne (hnz Y)
  have hdom' : ∀ᶠ p : (g.Y → Amb (d+1)) × EuclidCoords g.X d in 𝓝 (S.w0, u),
      p.1 ∈ ambientChart (chart (2 * S.D.tests.τ)) :=
    hfst.eventually ((isOpen_ambientChart _ (isOpen_chart _)).mem_nhds hdom)
  have htan : ∀ x, ContinuousAt (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
      S.tanF p.1 x) (S.w0, u) := fun x =>
    ContinuousAt.comp (g := fun w => S.tanF w x) (f := Prod.fst) (x := (S.w0, u))
      (S.contDiffAt_tanF (n := 0) hnz hpre x).continuousAt continuousAt_fst
  have hpre' : ∀ᶠ p : (g.Y → Amb (d+1)) × EuclidCoords g.X d in 𝓝 (S.w0, u),
      ∀ x, S.preF p.1 x ≠ 0 := by
    refine eventually_all.2 fun x => ?_
    have h : ContinuousAt (fun w => S.preF w x) S.w0 := by
      exact (ContDiffAt.sum (𝕜 := ℝ) (n := 0) fun Y _ =>
        (contDiffAt_hat (contDiffAt_apply ℝ (Amb (d+1)) Y _) (hnz Y)).const_smul _).continuousAt
    exact (h.comp_of_eq continuousAt_fst rfl).eventually_ne (hpre x)
  have hanti' : ∀ᶠ p : (g.Y → Amb (d+1)) × EuclidCoords g.X d in 𝓝 (S.w0, u),
      ∀ x, 1 + inner ℝ (S.D.pred S.V x) (S.tanF p.1 x) ≠ 0 := by
    refine eventually_all.2 fun x => ?_
    exact (continuousAt_const.add (continuousAt_const.inner (htan x))).eventually_ne (hanti x)
  have hulin' : ∀ᶠ p : (g.Y → Amb (d+1)) × EuclidCoords g.X d in 𝓝 (S.w0, u),
      ∀ x, ‖euclidSite p.2 x‖ < 1 := by
    refine eventually_all.2 fun x => ?_
    exact ((continuous_site x).comp continuous_snd).norm.continuousAt.eventually_lt_const (hulin x)
  have hspin : ContinuousAt (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
      S.spin p.1 p.2) (S.w0, u) :=
    continuousAt_pi.2 fun x =>
      (S.contDiffAt_spin (n := 0) hnz hpre hanti hulin x).continuousAt
  have hchart' : ∀ᶠ p : (g.Y → Amb (d+1)) × EuclidCoords g.X d in 𝓝 (S.w0, u),
      S.spin p.1 p.2 ∈ ambientChart (chart S.D.tests.τ) :=
    hspin.eventually
      ((isOpen_ambientChart _ (isOpen_chart _)).mem_nhds (S.spin_w0_chart hu16))
  have hmean' : ∀ᶠ p : (g.Y → Amb (d+1)) × EuclidCoords g.X d in 𝓝 (S.w0, u),
      ∀ Y, (∀ x, g.Q S.D.φ Y x = 0) ∨ S.meanF p.1 p.2 Y ≠ 0 := by
    refine eventually_all.2 fun Y => ?_
    rcases hmean u hu Y with h | h
    · exact Eventually.of_forall fun _ => Or.inl h
    · have hc : ContinuousAt (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
          S.meanF p.1 p.2 Y) (S.w0, u) := by
        refine tendsto_finsetSum _ fun x _ => ?_
        exact Filter.Tendsto.const_smul (continuousAt_pi.1 hspin x) _
      exact (hc.eventually_ne h).mono fun _ hp => Or.inr hp
  have hclose' : ∀ᶠ p : (g.Y → Amb (d+1)) × EuclidCoords g.X d in 𝓝 (S.w0, u),
      ∀ x, ‖S.cenF p.1 x - S.tanF p.1 x‖ + 2*S.D.tests.σ < S.D.tests.τ/32 := by
    refine eventually_all.2 fun x => ?_
    have hc : ContinuousAt (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d => S.cenF p.1 x)
        (S.w0, u) :=
      ContinuousAt.comp (g := fun w => S.cenF w x) (f := Prod.fst) (x := (S.w0, u))
        (S.contDiffAt_cenF (S.dom4 hdom) x).continuousAt continuousAt_fst
    refine ((hc.sub (htan x)).norm.add continuousAt_const).eventually_lt_const ?_
    change ‖S.cenF S.w0 x - S.tanF S.w0 x‖ + 2*S.D.tests.σ < S.D.tests.τ/32
    rw [cenF_w0, tanF_w0]
    exact S.close x
  filter_upwards [hnz', hdom', hpre', hanti', hulin', hchart', hmean', hclose']
    with p h1 h2 h3 h4 h5 h6 h7 h8 using ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

end Setup

end

end SigmaModel.ConditionalWallLimit
