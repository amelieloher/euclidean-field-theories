module

public import SigmaModel.Proofs.Stiff.Interpolation.Chart
public import SigmaModel.Statements.Stiff.Taylor
public import SigmaModel.Proofs.Compact.MinimumMatch.Smooth
public import SigmaModel.Proofs.Compact.LocalCentres.Decay
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# ConditionalInterpolation: the potential at one coarse field
The remainder of the potential of P2:L2467–2471 after the precision quadratic form is
smooth with bounded jets, and `ConditionalTaylor` (P2:L2523–2536) gives its gradient
and Hessian in the site variables.
-/

public section

namespace SigmaModel.ConditionalInterpolation

open Set Filter
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.CompactMinimumComparison
open scoped Topology RealInnerProductSpace

variable {g : Grid} {d : ℕ}

/-- The potential without the precision quadratic form. -/
@[expose] noncomputable def coreRem (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (z : EuclidCoords g.X d) : ℝ :=
  D.W V E z - D.quad E (euclidSite z)

/-- What is used about one coarse field and its frame. -/
structure FieldData (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) : Prop where
  frame : Stiff.IsFrame (D.pred V) E
  tau_pos : 0 < D.tests.τ
  tau_lt : D.tests.τ < 1
  energy : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension D.incoming.U)
    (ambientChart (chart D.tests.τ))
  unit : ∀ z x, ‖D.q V E z x‖ = 1
  inside : ∀ z (q : Config g.X (d+1)), (∀ x, (q x : Amb (d+1)) = D.q V E z x) →
    q ∈ chart (D.tests.τ/2) ∧ ∀ Y, 3/4 < ‖g.mean D.φ q Y‖

/-- An explicit formula for the remainder in the ambient coarse variables. -/
private noncomputable def coreAmbient (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (p : (g.Y → Amb (d+1)) × EuclidCoords g.X d) : ℝ :=
  let N : g.Y → Amb (d+1) := fun Y => hat (p.1 Y)
  let T : g.X → Amb (d+1) := fun x => D.pred V x
  let T' : g.X → Amb (d+1) := fun x => hat (∑ Y, g.P D.φ D.incoming.K x Y • N Y)
  let F : g.X → Amb d → Amb (d+1) := fun x u =>
    E x u - (⟪T' x, E x u⟫ / (1 + ⟪T x, T' x⟫)) • (T x + T' x)
  let u : g.X → Amb d := fun x => cutCoord D.trunc D.tests.τ (euclidSite p.2 x)
  let q : g.X → Amb (d+1) := fun x => Real.sqrt (1 - ‖u x‖^2) • T' x + F x (u x)
  normalizedExtension D.incoming.U q +
      (∑ Y, ‖N Y - hat (∑ x, g.Q D.φ Y x • hat (q x))‖^2 / 2) -
    (∑ x, ∑ y, g.A D.φ D.incoming.K x y * ⟪F x (u x), F y (u y)⟫) / 2 +
    (∑ x, Real.log (1 - ‖u x‖^2)) / (2 * D.b)

/-- The ambient extension at a nowhere vanishing field. -/
theorem nExt_of_ne {X F : Type*} [Zero F] {n : ℕ} (U : Config X n → F)
    {v : X → Amb n} (hv : ∀ x, v x ≠ 0) :
    normalizedExtension U v = U (fun x => unitSpin (v x) (hv x)) := by
  rw [normalizedExtension, dite_eq_left hv]

theorem transport_self {n : ℕ} {T v : Amb n} (hv : ⟪T, v⟫ = 0) : transport T T v = v := by
  simp [transport, hv]

theorem pred_unit {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}
    (h : Stiff.IsFrame (D.pred V) E) (x : g.X) : ‖D.pred V x‖ = 1 := (h x).1

theorem localFrame_self {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}
    (h : Stiff.IsFrame (D.pred V) E) : D.localFrame V E V = E := by
  funext x u
  exact transport_self ((h x).2.2 u)

theorem conditionalRemainder_self {D : ConditionalData g d} {V : Config g.Y (d+1)}
    {E : Frame d g.X} (h : Stiff.IsFrame (D.pred V) E) (z : EuclidCoords g.X d) :
    conditionalRemainder D V E V z = coreRem D V E z := by
  unfold conditionalRemainder ConditionalData.family coreRem
  rw [localFrame_self h]

/-- The ambient extension agrees with the formula where the spins do not vanish. -/
private theorem coreAmbient_eq (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (p : (g.Y → Amb (d+1)) × EuclidCoords g.X d)
    (hV : ∀ Y, p.1 Y ≠ 0)
    (hq : ∀ x, D.q (fun Y => unitSpin (p.1 Y) (hV Y))
      (D.localFrame V E (fun Y => unitSpin (p.1 Y) (hV Y))) p.2 x ≠ 0) :
    normalizedExtension (fun V' => conditionalRemainder D V E V' p.2) p.1 =
      coreAmbient D V E p := by
  rw [nExt_of_ne _ hV]
  set V'' : Config g.Y (d+1) := fun Y => unitSpin (p.1 Y) (hV Y) with hV''
  set E'' := D.localFrame V E V'' with hE''
  set u : g.X → Amb d := fun x => cutCoord D.trunc D.tests.τ (euclidSite p.2 x) with hu
  set w : Config g.X (d+1) := fun x => unitSpin (D.q V'' E'' p.2 x) (hq x) with hw
  have hform : coreAmbient D V E p =
      normalizedExtension D.incoming.U (D.q V'' E'' p.2) + g.Wzero D.φ w V'' -
        D.quad E'' u + (∑ x, Real.log (1 - ‖u x‖^2)) / (2 * D.b) := rfl
  have hW : normalizedExtension (fun q => D.incoming.U q + g.Wzero D.φ q V'') (D.q V'' E'' p.2) =
      D.incoming.U w + g.Wzero D.φ w V'' := nExt_of_ne _ hq
  have hU : normalizedExtension D.incoming.U (D.q V'' E'' p.2) = D.incoming.U w :=
    nExt_of_ne _ hq
  have e : ∀ a c l : ℝ, a + c - D.quad E'' u + l - c = a - D.quad E'' u + l :=
    fun a c l => by ring
  change D.W V'' E'' p.2 - D.quad E'' (euclidSite p.2) = _
  rw [hform, hU]
  unfold ConditionalData.W
  simp only
  rw [hW]
  exact e _ _ _

theorem core_smoothAt {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}
    (h : FieldData D V E) (z : EuclidCoords g.X d) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        normalizedExtension (fun V' => conditionalRemainder D V E V' p.2) p.1)
      (fun Y => (V Y : Amb (d+1)), z) := by
  set p0 : (g.Y → Amb (d+1)) × EuclidCoords g.X d := (fun Y => (V Y : Amb (d+1)), z)
  have hτ := h.tau_pos
  choose e he using fun x => (h.frame x).2.1
  have hV0 : ∀ Y, p0.1 Y ≠ 0 := fun Y => by
    have : ‖(V Y : Amb (d+1))‖ = 1 := by simp
    exact norm_ne_zero_iff.mp (by change ‖(V Y : Amb (d+1))‖ ≠ 0; rw [this]; norm_num)
  have hunitV : (fun Y => unitSpin (p0.1 Y) (hV0 Y)) = V :=
    funext fun Y => Subtype.ext (hat_coe (V Y))
  have hq0 : ∀ x, D.q V E z x ≠ 0 := fun x =>
    norm_ne_zero_iff.mp (by rw [h.unit]; norm_num)
  -- the pieces of the formula at the base point
  have hN0 : ∀ Y, hat (p0.1 Y) = (V Y : Amb (d+1)) := fun Y => hat_coe (V Y)
  have hT0 : ∀ x, hat (∑ Y, g.P D.φ D.incoming.K x Y • hat (p0.1 Y)) = D.pred V x := by
    intro x
    simp only [hN0]
    rfl
  have hpred : ∀ x, (∑ Y, g.P D.φ D.incoming.K x Y • hat (p0.1 Y)) ≠ 0 := by
    intro x hc
    have h1 := pred_unit h.frame x
    rw [← hT0 x, hc] at h1
    simp [hat] at h1
  have hN : ∀ Y, ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d => hat (p.1 Y)) p0 := fun Y =>
    (hat_smooth (hV0 Y)).comp p0 (f := fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d => p.1 Y)
      (((contDiff_apply ℝ (Amb (d+1)) Y).comp contDiff_fst).contDiffAt)
  have hT' : ∀ x, ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        hat (∑ Y, g.P D.φ D.incoming.K x Y • hat (p.1 Y))) p0 := fun x =>
    (hat_smooth (hpred x)).comp p0
      (f := fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        ∑ Y, g.P D.φ D.incoming.K x Y • hat (p.1 Y))
      (ContDiffAt.sum fun Y _ => (hN Y).const_smul _)
  have hu : ∀ x, ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        cutCoord D.trunc D.tests.τ (euclidSite p.2 x)) p0 := fun x =>
    ((cut_smooth D.trunc hτ).comp ((siteL x).contDiff.comp contDiff_snd)).contDiffAt
  have hEu : ∀ x, ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        E x (cutCoord D.trunc D.tests.τ (euclidSite p.2 x))) p0 := fun x => by
    rw [he x]
    exact (e x).toContinuousLinearMap.contDiff.contDiffAt.comp p0 (hu x)
  have hF : ∀ x, ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        E x (cutCoord D.trunc D.tests.τ (euclidSite p.2 x)) -
          (⟪hat (∑ Y, g.P D.φ D.incoming.K x Y • hat (p.1 Y)),
              E x (cutCoord D.trunc D.tests.τ (euclidSite p.2 x))⟫ /
            (1 + ⟪D.pred V x, hat (∑ Y, g.P D.φ D.incoming.K x Y • hat (p.1 Y))⟫)) •
            (D.pred V x + hat (∑ Y, g.P D.φ D.incoming.K x Y • hat (p.1 Y)))) p0 := by
    intro x
    have hden : (1 : ℝ) +
        ⟪D.pred V x, hat (∑ Y, g.P D.φ D.incoming.K x Y • hat (p0.1 Y))⟫ ≠ 0 := by
      rw [hT0, real_inner_self_eq_norm_sq, pred_unit h.frame]
      norm_num
    exact (hEu x).sub ((((hT' x).inner ℝ (hEu x)).div
      (contDiffAt_const.add (contDiffAt_const.inner ℝ (hT' x))) hden).smul
      (contDiffAt_const.add (hT' x)))
  have hlt : ∀ x, 0 < 1 - ‖cutCoord D.trunc D.tests.τ (euclidSite p0.2 x)‖^2 := fun x => by
    have h1 := cut_norm_le D.trunc hτ (euclidSite p0.2 x)
    have h2 := h.tau_lt
    nlinarith [norm_nonneg (cutCoord D.trunc D.tests.τ (euclidSite p0.2 x))]
  let q : g.X → (g.Y → Amb (d+1)) × EuclidCoords g.X d → Amb (d+1) := fun x p =>
    Real.sqrt (1 - ‖cutCoord D.trunc D.tests.τ (euclidSite p.2 x)‖^2) •
        hat (∑ Y, g.P D.φ D.incoming.K x Y • hat (p.1 Y)) +
      (E x (cutCoord D.trunc D.tests.τ (euclidSite p.2 x)) -
        (⟪hat (∑ Y, g.P D.φ D.incoming.K x Y • hat (p.1 Y)),
            E x (cutCoord D.trunc D.tests.τ (euclidSite p.2 x))⟫ /
          (1 + ⟪D.pred V x, hat (∑ Y, g.P D.φ D.incoming.K x Y • hat (p.1 Y))⟫)) •
          (D.pred V x + hat (∑ Y, g.P D.φ D.incoming.K x Y • hat (p.1 Y))))
  have hq : ∀ x, ContDiffAt ℝ (⊤ : ℕ∞) (q x) p0 := fun x =>
    (((contDiffAt_const.sub ((hu x).norm_sq ℝ)).sqrt (hlt x).ne').smul (hT' x)).add (hF x)
  have hqbase : ∀ x, q x p0 = D.q V E z x := by
    intro x
    have hperp : ⟪D.pred V x, E x (cutCoord D.trunc D.tests.τ (euclidSite z x))⟫ = 0 :=
      (h.frame x).2.2 _
    simp only [q]
    rw [hT0]
    change _ • D.pred V x + _ = _ • D.pred V x + E x _
    rw [hperp, zero_div, zero_smul, sub_zero]
  let w : g.X → Sph (d+1) := fun x => ⟨D.q V E z x, by
    rw [mem_sphere_zero_iff_norm]; exact h.unit z x⟩
  obtain ⟨hwchart, hwmean⟩ := h.inside z w fun _ => rfl
  have hwfine : w ∈ chart D.tests.τ := fun b =>
    (hwchart b).trans (by linarith)
  have hqsmooth : ContDiffAt ℝ (⊤ : ℕ∞) (fun p x => q x p) p0 := contDiffAt_pi.mpr hq
  have hqw : (fun x => q x p0) = fun x => (w x : Amb (d+1)) := funext hqbase
  have hU : ContDiffAt ℝ (⊤ : ℕ∞) (fun p => normalizedExtension D.incoming.U (fun x => q x p))
      p0 := by
    refine ContDiffAt.comp p0 (g := normalizedExtension D.incoming.U) ?_ hqsmooth
    rw [hqw]
    refine h.energy.contDiffAt ((ambientChart_open _).mem_nhds ?_)
    have hn : ∀ x, (w x : Amb (d+1)) ≠ 0 := fun x => hq0 x
    refine ⟨hn, ?_⟩
    have : (fun x => unitSpin (w x : Amb (d+1)) (hn x)) = w :=
      funext fun x => Subtype.ext (hat_coe (w x))
    rwa [this]
  have hhatq : ∀ x, ContDiffAt ℝ (⊤ : ℕ∞) (fun p => hat (q x p)) p0 := fun x => by
    refine (hat_smooth ?_).comp p0 (hq x)
    rw [hqbase]
    exact hq0 x
  have hmean : ∀ Y, ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p => hat (∑ x, g.Q D.φ Y x • hat (q x p))) p0 := fun Y => by
    have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun p => ∑ x, g.Q D.φ Y x • hat (q x p)) p0 :=
      ContDiffAt.sum fun x _ => (hhatq x).const_smul _
    refine (hat_smooth ?_).comp p0 hs
    have hm : (∑ x, g.Q D.φ Y x • hat (q x p0)) = g.mean D.φ w Y := by
      unfold Grid.mean
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hqbase]
      exact congrArg _ (hat_coe (w x))
    rw [hm]
    intro hc
    have := hwmean Y
    rw [hc, norm_zero] at this
    linarith
  have hform : ContDiffAt ℝ (⊤ : ℕ∞) (coreAmbient D V E) p0 := by
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p =>
        ∑ Y, ‖hat (p.1 Y) - hat (∑ x, g.Q D.φ Y x • hat (q x p))‖^2 / 2) p0 :=
      ContDiffAt.sum fun Y _ => (((hN Y).sub (hmean Y)).norm_sq ℝ).div_const _
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        ∑ x, ∑ y, g.A D.φ D.incoming.K x y *
          ⟪E x (cutCoord D.trunc D.tests.τ (euclidSite p.2 x)) -
              (⟪hat (∑ Y, g.P D.φ D.incoming.K x Y • hat (p.1 Y)),
                  E x (cutCoord D.trunc D.tests.τ (euclidSite p.2 x))⟫ /
                (1 + ⟪D.pred V x, hat (∑ Y, g.P D.φ D.incoming.K x Y • hat (p.1 Y))⟫)) •
                (D.pred V x + hat (∑ Y, g.P D.φ D.incoming.K x Y • hat (p.1 Y))),
            E y (cutCoord D.trunc D.tests.τ (euclidSite p.2 y)) -
              (⟪hat (∑ Y, g.P D.φ D.incoming.K y Y • hat (p.1 Y)),
                  E y (cutCoord D.trunc D.tests.τ (euclidSite p.2 y))⟫ /
                (1 + ⟪D.pred V y, hat (∑ Y, g.P D.φ D.incoming.K y Y • hat (p.1 Y))⟫)) •
                (D.pred V y + hat (∑ Y, g.P D.φ D.incoming.K y Y • hat (p.1 Y)))⟫) p0 :=
      ContDiffAt.sum fun x _ => ContDiffAt.sum fun y _ =>
        contDiffAt_const.mul ((hF x).inner ℝ (hF y))
    have h3 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        ∑ x, Real.log (1 - ‖cutCoord D.trunc D.tests.τ (euclidSite p.2 x)‖^2)) p0 :=
      ContDiffAt.sum fun x _ => (contDiffAt_const.sub ((hu x).norm_sq ℝ)).log (hlt x).ne'
    exact ((hU.add h1).sub (h2.div_const 2)).add (h3.div_const _)
  refine hform.congr_of_eventuallyEq ?_
  have hev1 : ∀ᶠ p in 𝓝 p0, ∀ Y, p.1 Y ≠ 0 := by
    rw [eventually_all]
    intro Y
    exact ((continuous_apply Y).comp continuous_fst).continuousAt.eventually_ne (hV0 Y)
  have hev2 : ∀ᶠ p in 𝓝 p0, ∀ x, q x p ≠ 0 := by
    rw [eventually_all]
    intro x
    exact (hq x).continuousAt.eventually_ne (by rw [hqbase]; exact hq0 x)
  filter_upwards [hev1, hev2] with p hp1 hp2
  refine coreAmbient_eq D V E p hp1 fun x => ?_
  have hqe : D.q (fun Y => unitSpin (p.1 Y) (hp1 Y))
      (D.localFrame V E (fun Y => unitSpin (p.1 Y) (hp1 Y))) p.2 x = q x p := rfl
  rw [hqe]
  exact hp2 x

/-- The restriction of the ambient extension to the site variables. -/
private theorem core_slice {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}
    (h : FieldData D V E) :
    (fun z => (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        normalizedExtension (fun V' => conditionalRemainder D V E V' p.2) p.1)
      (fun Y => (V Y : Amb (d+1)), z)) = coreRem D V E := by
  funext z
  change normalizedExtension (fun V' => conditionalRemainder D V E V' z)
    (fun Y => (V Y : Amb (d+1))) = _
  rw [normalizedExtension_coe, conditionalRemainder_self h.frame]

theorem core_smooth {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}
    (h : FieldData D V E) : ContDiff ℝ (⊤ : ℕ∞) (coreRem D V E) := by
  rw [← core_slice h]
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  exact (core_smoothAt h z).comp z
    (f := fun z : EuclidCoords g.X d => ((fun Y => (V Y : Amb (d+1))), z))
    (contDiff_const.prodMk contDiff_id).contDiffAt

/-- Gradient and Hessian in the site variables as jets of the ambient extension. -/
private theorem core_jets {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}
    (h : FieldData D V E) (z : EuclidCoords g.X d) :
    (∀ x (a : Amb d), fderiv ℝ (coreRem D V E) z (ins x a) =
      conditionalJet (conditionalRemainder D V E) V z ![Sum.inl x] ![(a, 0)]) ∧
    ∀ x y (a a' : Amb d), fderiv ℝ (fderiv ℝ (coreRem D V E)) z (ins x a) (ins y a') =
      conditionalJet (conditionalRemainder D V E) V z ![Sum.inl x, Sum.inl y]
        ![(a, 0), (a', 0)] := by
  set G := fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
    normalizedExtension (fun V' => conditionalRemainder D V E V' p.2) p.1 with hG
  let ι := ContinuousLinearMap.inr ℝ (g.Y → Amb (d+1)) (EuclidCoords g.X d)
  let a0 : (g.Y → Amb (d+1)) × EuclidCoords g.X d := (fun Y => (V Y : Amb (d+1)), 0)
  let Q : EuclidCoords g.X d → (g.Y → Amb (d+1)) × EuclidCoords g.X d := fun w => a0 + ι w
  have hQ : ∀ w, Q w = (fun Y => (V Y : Amb (d+1)), w) := fun w => by
    simp [Q, a0, ι]
  have hrem : coreRem D V E = fun w => G (Q w) := by
    rw [← core_slice h]
    funext w
    rw [hQ]
  have hQs : ContDiff ℝ 2 Q := contDiff_const.add ι.contDiff
  have hQd : fderiv ℝ Q = fun _ => ι := by
    funext w
    exact (ι.hasFDerivAt.const_add a0).fderiv
  have hGs : ContDiffAt ℝ 2 G (Q z) := by
    rw [hQ]
    exact (core_smoothAt h z).of_le (WithTop.coe_le_coe.mpr le_top)
  have hdir : ∀ x (a : Amb d), (ι (ins x a)) =
      (0, fun c : EuclidCoord g.X d => if c.1 = x then a c.2 else 0) := by
    intro x a
    refine Prod.ext rfl (funext fun c => ?_)
    exact ins_apply x a c
  constructor
  · intro x a
    rw [hrem, first_comp (hGs.differentiableAt (by simp))
      (hQs.differentiable (by simp) z), hQd]
    unfold conditionalJet
    rw [iteratedFDeriv_one_apply, ← hQ, hdir]
    rfl
  · intro x y a a'
    rw [hrem, second_comp hGs hQs, hQd]
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, map_zero, add_zero]
    unfold conditionalJet
    rw [iteratedFDeriv_two_apply, ← hQ, hdir, hdir]
    rfl

/-- The bounds of `ConditionalTaylor` in operator form. -/
theorem core_bounds {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}
    (h : FieldData D V E) {C rate : ℝ} (hrate : 0 ≤ rate) (hC : 0 ≤ C)
    (hT : ∀ z m, 1 ≤ m → m ≤ 4 →
      ∀ (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb d × Amb (d+1)),
        (∃ i, (I i).isLeft) → (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) →
        |conditionalJet (conditionalRemainder D V E) V z I v| ≤
          C * D.tests.τ^(4-m) * Real.exp (-rate * diameter (blockLabel g ∘ I)))
    (z : EuclidCoords g.X d) :
    (∀ x (a : Amb d), |fderiv ℝ (coreRem D V E) z (ins x a)| ≤ C * D.tests.τ^3 * ‖a‖) ∧
    ∀ x y (a a' : Amb d),
      |fderiv ℝ (fderiv ℝ (coreRem D V E)) z (ins x a) (ins y a')| ≤
        C * D.tests.τ^2 * Real.exp (-rate * siteDist (g.index x) (g.index y)) * ‖a‖ * ‖a'‖ := by
  have hτ := h.tau_pos
  obtain ⟨j1, j2⟩ := core_jets h z
  have hscale : ∀ a : Amb d, ∃ b : Amb d, ‖b‖ ≤ 1 ∧ a = ‖a‖ • b := by
    intro a
    rcases eq_or_ne a 0 with rfl | ha
    · exact ⟨0, by simp, by simp⟩
    have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
    exact ⟨‖a‖⁻¹ • a, by simp [norm_smul, hn], by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]⟩
  constructor
  · intro x a
    obtain ⟨b, hb, hab⟩ := hscale a
    have h1 := hT z 1 le_rfl (by norm_num) ![Sum.inl x] ![(b, 0)] ⟨0, rfl⟩
      (fun i => by fin_cases i; exact ⟨hb, by simp⟩)
    rw [← j1] at h1
    have h2 : |fderiv ℝ (coreRem D V E) z (ins x b)| ≤ C * D.tests.τ^3 := by
      refine h1.trans (mul_le_of_le_one_right (by positivity) ?_)
      rw [Real.exp_le_one_iff, neg_mul]
      exact neg_nonpos.mpr (mul_nonneg hrate (Nat.cast_nonneg _))
    conv_lhs => rw [hab]
    rw [map_smul, map_smul, smul_eq_mul, abs_mul, abs_norm, mul_comm (C * D.tests.τ^3)]
    exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  · intro x y a a'
    obtain ⟨b, hb, hab⟩ := hscale a
    obtain ⟨b', hb', hab'⟩ := hscale a'
    have h1 := hT z 2 (by norm_num) (by norm_num) ![Sum.inl x, Sum.inl y] ![(b, 0), (b', 0)]
      ⟨0, rfl⟩ (fun i => by
        fin_cases i
        · exact ⟨hb, by simp⟩
        · exact ⟨hb', by simp⟩)
    rw [← j2] at h1
    have h2 : |fderiv ℝ (fderiv ℝ (coreRem D V E)) z (ins x b) (ins y b')| ≤
        C * D.tests.τ^2 * Real.exp (-rate * siteDist (g.index x) (g.index y)) := by
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [Real.exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
        (CompactLocalCentres.siteDist_le_diameter
          (blockLabel g ∘ ![Sum.inl x, Sum.inl y]) 0 1)) hrate
    conv_lhs => rw [hab, hab']
    simp only [map_smul, smul_apply, smul_eq_mul, abs_mul, abs_norm]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      (norm_nonneg _)).trans_eq ?_
    ring

/-- The remainder depends on each site variable through the truncated coordinate only. -/
theorem core_saturated (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
    (hτ : 0 < D.tests.τ) (z w : EuclidCoords g.X d)
    (h : ∀ x, euclidSite z x = euclidSite w x ∨
      (D.tests.τ < ‖euclidSite z x‖ ∧ D.tests.τ < ‖euclidSite w x‖)) :
    coreRem D V E z = coreRem D V E w := by
  have hu : (fun x => cutCoord D.trunc D.tests.τ (euclidSite z x)) =
      fun x => cutCoord D.trunc D.tests.τ (euclidSite w x) := by
    funext x
    rcases h x with h | ⟨h1, h2⟩
    · rw [h]
    · rw [cut_eq_zero D.trunc hτ (by linarith), cut_eq_zero D.trunc hτ (by linarith)]
  have hq : D.q V E z = D.q V E w := by
    funext x
    unfold ConditionalData.q
    rw [congrFun hu x]
  have e : ∀ a b c l : ℝ, a + b - c + l - b = a - c + l := fun a b c l => by ring
  unfold coreRem ConditionalData.W
  have hu' := congrFun hu
  simp only [e, hq, hu']

theorem core_bounded_jets {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}
    (h : FieldData D V E) (hd : 0 < d) (n : ℕ) :
    ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ n (coreRem D V E) z‖ ≤ C :=
  bounded_jets_of_saturated hd (core_smooth h) h.tau_pos.le
    (core_saturated D V E h.tau_pos) n

end SigmaModel.ConditionalInterpolation
