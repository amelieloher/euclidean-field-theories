module

public import SigmaModel.Statements.Grad.Lift
public import SigmaModel.Proofs.Compact.MinimumMatch.Smooth
public import SigmaModel.Proofs.Stiff.DiskExtension.Cut
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# GradCoordinateMoments: the gradient of the conditional potential
P2:L3111, L3131. The remainder of the potential after the precision quadratic form is jointly
differentiable in the coarse field and the coordinates, so its pure fine one-jet, which
`GradLocalTaylor` bounds, is a coordinate derivative. The gradient of the potential is that
jet plus the compressed precision.
-/

public section

namespace SigmaModel.GradCoordinateMoments

open Set Filter Finset
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad SigmaModel.CompactMinimumComparison
open scoped Topology RealInnerProductSpace

variable {g : Grid} {d : ℕ}

/-- The image of the coordinate vector `c` in the frame. -/
@[expose] noncomputable def frameVec {X : Type} (E : Frame d X) (c : EuclidCoord X d) :
    Amb (d+1) :=
  E c.1 (EuclideanSpace.single c.2 1)

/-- The compression of the precision to the frames. -/
@[expose] noncomputable def compressed (D : ConditionalData g d) (E : Frame d g.X) :
    Matrix (EuclidCoord g.X d) (EuclidCoord g.X d) ℝ :=
  Matrix.of fun c c' => g.A D.φ D.incoming.K c.1 c'.1 * ⟪frameVec E c, frameVec E c'⟫

private theorem nExt_of_ne {X F : Type*} [Zero F] {n : ℕ} (U : Config X n → F)
    {v : X → Amb n} (hv : ∀ x, v x ≠ 0) :
    normalizedExtension U v = U (fun x => unitSpin (v x) (hv x)) := by
  rw [normalizedExtension, dite_eq_left hv]

/-- What is used about one coarse field and its frame. -/
structure Field (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X) : Prop where
  frame : Stiff.IsFrame (D.pred V) E
  predict : ∀ x, g.predict D.φ D.incoming.K V x ≠ 0
  tau_pos : 0 < D.tests.τ
  tau_lt : D.tests.τ < 1
  energy : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension D.incoming.U)
    (ambientChart (chart D.tests.τ))
  unit : ∀ z x, ‖D.q V E z x‖ = 1
  inside : ∀ z (w : Config g.X (d+1)), (∀ x, (w x : Amb (d+1)) = D.q V E z x) →
    w ∈ chart D.tests.τ ∧ ∀ Y, g.mean D.φ w Y ≠ 0

variable {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}

theorem localFrame_self (h : Field D V E) : D.localFrame V E V = E := by
  funext x u
  change transport (D.pred V x) (D.pred V x) (E x u) = E x u
  rw [transport, (h.frame x).2.2 u, zero_div, zero_smul, sub_zero]

theorem remainder_self (h : Field D V E) (z : EuclidCoords g.X d) :
    conditionalRemainder D V E V z = D.W V E z - D.quad E (euclidSite z) := by
  unfold conditionalRemainder ConditionalData.family
  rw [localFrame_self h]

/-- The remainder is jointly smooth at the field. -/
theorem remainder_smoothAt (h : Field D V E) (z : EuclidCoords g.X d) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        normalizedExtension (fun V' => conditionalRemainder D V E V' p.2) p.1)
      (fun Y => (V Y : Amb (d+1)), z) := by
  set p0 : (g.Y → Amb (d+1)) × EuclidCoords g.X d := (fun Y => (V Y : Amb (d+1)), z)
  have hτ := h.tau_pos
  choose e he using fun x => (h.frame x).2.1
  have hunit (x : g.X) : ‖D.pred V x‖ = 1 := (h.frame x).1
  let N : g.Y → (g.Y → Amb (d+1)) × EuclidCoords g.X d → Amb (d+1) := fun Y p => hat (p.1 Y)
  let T : g.X → (g.Y → Amb (d+1)) × EuclidCoords g.X d → Amb (d+1) := fun x p =>
    hat (∑ Y, g.P D.φ D.incoming.K x Y • N Y p)
  let u : g.X → (g.Y → Amb (d+1)) × EuclidCoords g.X d → Amb d := fun x p =>
    cutCoord D.trunc D.tests.τ (euclidSite p.2 x)
  let F : g.X → (g.Y → Amb (d+1)) × EuclidCoords g.X d → Amb (d+1) := fun x p =>
    E x (u x p) - (⟪T x p, E x (u x p)⟫ / (1 + ⟪D.pred V x, T x p⟫)) • (D.pred V x + T x p)
  let q : g.X → (g.Y → Amb (d+1)) × EuclidCoords g.X d → Amb (d+1) := fun x p =>
    Real.sqrt (1 - ‖u x p‖^2) • T x p + F x p
  have hV0 (Y : g.Y) : p0.1 Y ≠ 0 := by
    have : ‖(V Y : Amb (d+1))‖ = 1 := by simp
    change (V Y : Amb (d+1)) ≠ 0
    exact norm_ne_zero_iff.mp (by rw [this]; norm_num)
  have hN0 (Y : g.Y) : N Y p0 = (V Y : Amb (d+1)) := hat_coe (V Y)
  have hP0 (x : g.X) : (∑ Y, g.P D.φ D.incoming.K x Y • N Y p0) =
      g.predict D.φ D.incoming.K V x := by
    simp only [hN0]
    rfl
  have hT0 (x : g.X) : T x p0 = D.pred V x := by
    change hat (∑ Y, g.P D.φ D.incoming.K x Y • N Y p0) = _
    rw [hP0]
    rfl
  have hN (Y : g.Y) : ContDiffAt ℝ (⊤ : ℕ∞) (N Y) p0 :=
    (hat_smooth (hV0 Y)).comp p0 (f := fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d => p.1 Y)
      (((contDiff_apply ℝ (Amb (d+1)) Y).comp contDiff_fst).contDiffAt)
  have hT (x : g.X) : ContDiffAt ℝ (⊤ : ℕ∞) (T x) p0 := by
    refine (hat_smooth ?_).comp p0
      (f := fun p => ∑ Y, g.P D.φ D.incoming.K x Y • N Y p)
      (ContDiffAt.sum fun Y _ => (hN Y).const_smul _)
    rw [hP0]
    exact h.predict x
  have hsite (x : g.X) : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d => euclidSite p.2 x) := by
    have : ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclidCoords g.X d => euclidSite z x) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.contDiff.comp
        (contDiff_pi.mpr fun a => contDiff_apply ℝ ℝ (x, a))
    exact this.comp contDiff_snd
  have hu (x : g.X) : ContDiffAt ℝ (⊤ : ℕ∞) (u x) p0 :=
    ((CentreDiskExtension.contDiff_cut D.trunc hτ).comp (hsite x)).contDiffAt
  have hEu (x : g.X) : ContDiffAt ℝ (⊤ : ℕ∞) (fun p => E x (u x p)) p0 := by
    rw [he x]
    exact (e x).toContinuousLinearMap.contDiff.contDiffAt.comp p0 (hu x)
  have hF (x : g.X) : ContDiffAt ℝ (⊤ : ℕ∞) (F x) p0 := by
    have hden : (1 : ℝ) + ⟪D.pred V x, T x p0⟫ ≠ 0 := by
      rw [hT0, real_inner_self_eq_norm_sq, hunit]
      norm_num
    exact (hEu x).sub ((((hT x).inner ℝ (hEu x)).div
      (contDiffAt_const.add (contDiffAt_const.inner ℝ (hT x))) hden).smul
      (contDiffAt_const.add (hT x)))
  have hlt (x : g.X) : 0 < 1 - ‖u x p0‖^2 := by
    have h1 : ‖u x p0‖ ≤ D.tests.τ / 16 := CentreDiskExtension.norm_cut_le D.trunc hτ _
    have h2 := h.tau_lt
    nlinarith [norm_nonneg (u x p0)]
  have hq (x : g.X) : ContDiffAt ℝ (⊤ : ℕ∞) (q x) p0 :=
    (((contDiffAt_const.sub ((hu x).norm_sq ℝ)).sqrt (hlt x).ne').smul (hT x)).add (hF x)
  have hqbase (x : g.X) : q x p0 = D.q V E z x := by
    have hperp : ⟪D.pred V x, E x (u x p0)⟫ = 0 := (h.frame x).2.2 _
    change Real.sqrt (1 - ‖u x p0‖^2) • T x p0 +
      (E x (u x p0) - (⟪T x p0, E x (u x p0)⟫ / (1 + ⟪D.pred V x, T x p0⟫)) •
        (D.pred V x + T x p0)) = _
    rw [hT0, hperp, zero_div, zero_smul, sub_zero]
    rfl
  have hq0 (x : g.X) : D.q V E z x ≠ 0 := norm_ne_zero_iff.mp (by rw [h.unit]; norm_num)
  let w : g.X → Sph (d+1) := fun x => ⟨D.q V E z x, by
    rw [mem_sphere_zero_iff_norm]; exact h.unit z x⟩
  obtain ⟨hwchart, hwmean⟩ := h.inside z w fun _ => rfl
  have hU : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p => normalizedExtension D.incoming.U (fun x => q x p)) p0 := by
    refine ContDiffAt.comp p0 (g := normalizedExtension D.incoming.U) ?_ (contDiffAt_pi.mpr hq)
    have hqw : (fun x => q x p0) = fun x => (w x : Amb (d+1)) := funext hqbase
    rw [hqw]
    refine h.energy.contDiffAt ((ambientChart_open _).mem_nhds ?_)
    have hn (x : g.X) : (w x : Amb (d+1)) ≠ 0 := hq0 x
    refine ⟨hn, ?_⟩
    have : (fun x => unitSpin (w x : Amb (d+1)) (hn x)) = w :=
      funext fun x => Subtype.ext (hat_coe (w x))
    rwa [this]
  have hmean (Y : g.Y) : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p => hat (∑ x, g.Q D.φ Y x • hat (q x p))) p0 := by
    have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun p => ∑ x, g.Q D.φ Y x • hat (q x p)) p0 :=
      ContDiffAt.sum fun x _ =>
        ((hat_smooth (by rw [hqbase]; exact hq0 x)).comp p0 (hq x)).const_smul _
    refine (hat_smooth ?_).comp p0 hs
    have hm : (∑ x, g.Q D.φ Y x • hat (q x p0)) = g.mean D.φ w Y := by
      refine sum_congr rfl fun x _ => ?_
      rw [hqbase]
      exact congrArg _ (hat_coe (w x))
    rw [hm]
    exact hwmean Y
  have hform : ContDiffAt ℝ (⊤ : ℕ∞) (fun p =>
      normalizedExtension D.incoming.U (fun x => q x p) +
        (∑ Y, ‖N Y p - hat (∑ x, g.Q D.φ Y x • hat (q x p))‖^2 / 2) -
        (∑ x, ∑ y, g.A D.φ D.incoming.K x y * ⟪F x p, F y p⟫) / 2 +
        (∑ x, Real.log (1 - ‖u x p‖^2)) / (2 * D.b)) p0 := by
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p =>
        ∑ Y, ‖N Y p - hat (∑ x, g.Q D.φ Y x • hat (q x p))‖^2 / 2) p0 :=
      ContDiffAt.sum fun Y _ => (((hN Y).sub (hmean Y)).norm_sq ℝ).div_const _
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p =>
        ∑ x, ∑ y, g.A D.φ D.incoming.K x y * ⟪F x p, F y p⟫) p0 :=
      ContDiffAt.sum fun x _ => ContDiffAt.sum fun y _ =>
        contDiffAt_const.mul ((hF x).inner ℝ (hF y))
    have h3 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p => ∑ x, Real.log (1 - ‖u x p‖^2)) p0 :=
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
  have hqe (x : g.X) : D.q (fun Y => unitSpin (p.1 Y) (hp1 Y))
      (D.localFrame V E (fun Y => unitSpin (p.1 Y) (hp1 Y))) p.2 x = q x p := rfl
  have hq' (x : g.X) : D.q (fun Y => unitSpin (p.1 Y) (hp1 Y))
      (D.localFrame V E (fun Y => unitSpin (p.1 Y) (hp1 Y))) p.2 x ≠ 0 := by
    rw [hqe]
    exact hp2 x
  rw [nExt_of_ne _ hp1]
  unfold conditionalRemainder ConditionalData.family ConditionalData.W
  simp only
  rw [nExt_of_ne _ hq', nExt_of_ne D.incoming.U (v := fun x => q x p) hp2]
  unfold ConditionalData.quad Grid.Wzero Grid.noiseChord Grid.mean
  have e1 : ∀ a b c l m : ℝ, a + b + c - l + m - c = a + b - l + m := fun a b c l m => by ring
  exact e1 _ _ _ _ _

/-- The pure fine one-jet of the remainder is a coordinate derivative. -/
theorem jet_eq_coordDeriv (h : Field D V E) (z : EuclidCoords g.X d) (x : g.X) (k : Fin d) :
    conditionalJet (conditionalRemainder D V E) V z ![Sum.inl x]
        ![(EuclideanSpace.single k 1, 0)] =
      Bg.coordDeriv (x, k) (conditionalRemainder D V E V) z := by
  set f := fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
    normalizedExtension (fun V' => conditionalRemainder D V E V' p.2) p.1 with hf
  set p0 : (g.Y → Amb (d+1)) × EuclidCoords g.X d := (fun Y => (V Y : Amb (d+1)), z) with hp0
  have hs : DifferentiableAt ℝ f p0 := (remainder_smoothAt h z).differentiableAt (by simp)
  have hslice : conditionalRemainder D V E V =
      fun z' : EuclidCoords g.X d => f (fun Y => (V Y : Amb (d+1)), z') := by
    funext z'
    exact (normalizedExtension_coe (fun V' => conditionalRemainder D V E V' z') V).symm
  have hline : HasFDerivAt
      (fun z' : EuclidCoords g.X d => ((fun Y => (V Y : Amb (d+1))), z'))
      (ContinuousLinearMap.inr ℝ (g.Y → Amb (d+1)) (EuclidCoords g.X d)) z :=
    (hasFDerivAt_const _ z).prodMk (hasFDerivAt_id z)
  have hcomp := hs.hasFDerivAt.comp z hline
  have hdir : (fun c : EuclidCoord g.X d =>
      if c.1 = x then (EuclideanSpace.single k (1 : ℝ) : Amb d) c.2 else 0) =
      Pi.single (x, k) 1 := by
    funext c
    rcases c with ⟨y, j⟩
    by_cases hy : y = x <;> by_cases hj : j = k <;> simp [hy, hj]
  rw [Bg.coordDeriv, hslice]
  refine Eq.trans ?_ (congrFun (congrArg DFunLike.coe hcomp.fderiv) (Pi.single (x, k) 1)).symm
  unfold conditionalJet
  rw [iteratedFDeriv_one_apply]
  change fderiv ℝ f p0 (0, _) = fderiv ℝ f p0 (0, Pi.single (x, k) 1)
  exact congrArg _ (Prod.ext rfl hdir)

/-- The frame applied to a coordinate site is the expansion in the frame vectors. -/
theorem frame_site (h : Field D V E) (z : EuclidCoords g.X d) (x : g.X) :
    E x (euclidSite z x) = ∑ a, z (x, a) • frameVec E (x, a) := by
  obtain ⟨e, he⟩ := (h.frame x).2.1
  have hs : euclidSite z x = ∑ a, z (x, a) • (EuclideanSpace.single a (1 : ℝ) : Amb d) := by
    have := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (euclidSite z x)
    simpa [euclidSite] using this.symm
  rw [he, hs, map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [map_smul]
  unfold frameVec
  rw [he]

/-- The gradient of the precision form. -/
theorem coordDeriv_quad (h : Field D V E)
    (hA : ∀ x y, g.A D.φ D.incoming.K x y = g.A D.φ D.incoming.K y x)
    (z : EuclidCoords g.X d) (c : EuclidCoord g.X d) :
    DifferentiableAt ℝ (fun z : EuclidCoords g.X d => D.quad E (euclidSite z)) z ∧
    Bg.coordDeriv c (fun z : EuclidCoords g.X d => D.quad E (euclidSite z)) z =
      ∑ c', compressed D E c c' * z c' := by
  let L : g.X → EuclidCoords g.X d →L[ℝ] Amb (d+1) := fun x =>
    ∑ a, (ContinuousLinearMap.proj (x, a)).smulRight (frameVec E (x, a))
  have hL (x : g.X) (w : EuclidCoords g.X d) : L x w = ∑ a, w (x, a) • frameVec E (x, a) := by
    simp [L]
  set A := g.A D.φ D.incoming.K with hAdef
  have hfun : (fun z : EuclidCoords g.X d => D.quad E (euclidSite z)) =
      fun z => (∑ x, ∑ y, A x y * ⟪L x z, L y z⟫) * (1/2) := by
    funext w
    unfold ConditionalData.quad
    rw [div_eq_mul_one_div]
    simp only [frame_site h, ← hL, hAdef]
  have hder : HasFDerivAt (fun z : EuclidCoords g.X d => D.quad E (euclidSite z))
      ((1/2 : ℝ) • ∑ x, ∑ y, A x y •
        (fderivInnerCLM ℝ (L x z, L y z)).comp ((L x).prod (L y))) z := by
    rw [hfun]
    refine HasFDerivAt.mul_const ?_ _
    refine HasFDerivAt.fun_sum fun x _ => HasFDerivAt.fun_sum fun y _ => ?_
    exact ((L x).hasFDerivAt.inner ℝ (L y).hasFDerivAt).const_mul (A x y)
  refine ⟨hder.differentiableAt, ?_⟩
  have hsingle (x : g.X) : L x (Pi.single c 1) = if x = c.1 then frameVec E c else 0 := by
    rw [hL]
    split
    · next hx =>
      subst hx
      rw [sum_eq_single c.2 (fun a _ ha => ?_) (by simp)]
      · simp
      · have : (c.1, a) ≠ c := fun h => ha (congrArg Prod.snd h)
        simp [this]
    · next hx =>
      refine sum_eq_zero fun a _ => ?_
      have : (x, a) ≠ c := fun h => hx (congrArg Prod.fst h)
      simp [this]
  have hrow : (∑ c', compressed D E c c' * z c') = ∑ y, A c.1 y * ⟪frameVec E c, L y z⟫ := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ => ?_
    rw [hL, inner_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [inner_smul_right]
    change A c.1 y * ⟪frameVec E c, frameVec E (y, a)⟫ * z (y, a) = _
    ring
  rw [Bg.coordDeriv, hder.fderiv, hrow]
  simp only [smul_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, smul_eq_mul, mul_add,
    sum_add_distrib]
  have h1 : (∑ x, ∑ y, A x y * ⟪L x z, L y (Pi.single c 1)⟫) =
      ∑ y, A c.1 y * ⟪frameVec E c, L y z⟫ := by
    refine sum_congr rfl fun x _ => ?_
    rw [sum_eq_single c.1
      (fun y _ hy => by rw [hsingle, ite_eq_right hy, inner_zero_right, mul_zero])
      (by simp), hsingle, ite_eq_left rfl, hA, real_inner_comm]
  have h2 : (∑ x, ∑ y, A x y * ⟪L x (Pi.single c 1), L y z⟫) =
      ∑ y, A c.1 y * ⟪frameVec E c, L y z⟫ := by
    rw [sum_eq_single c.1 (fun x _ hx => sum_eq_zero fun y _ => by
      rw [hsingle, ite_eq_right hx, inner_zero_left, mul_zero]) (by simp)]
    exact sum_congr rfl fun y _ => by rw [hsingle, ite_eq_left rfl]
  rw [h1, h2]
  ring

/-- The gradient of the potential is the Taylor jet plus the compressed precision. -/
theorem grad_W (h : Field D V E)
    (hA : ∀ x y, g.A D.φ D.incoming.K x y = g.A D.φ D.incoming.K y x)
    (hW : Differentiable ℝ (D.W V E)) (z : EuclidCoords g.X d) (c : EuclidCoord g.X d) :
    euclidGrad (D.W V E) z c =
      conditionalJet (conditionalRemainder D V E) V z ![Sum.inl c.1]
        ![(EuclideanSpace.single c.2 1, 0)] + ∑ c', compressed D E c c' * z c' := by
  obtain ⟨hq, hqd⟩ := coordDeriv_quad h hA z c
  have hR : conditionalRemainder D V E V =
      fun z => D.W V E z - D.quad E (euclidSite z) := funext (remainder_self h)
  have hsub : Bg.coordDeriv c (conditionalRemainder D V E V) z =
      Bg.coordDeriv c (D.W V E) z -
        Bg.coordDeriv c (fun z : EuclidCoords g.X d => D.quad E (euclidSite z)) z := by
    unfold Bg.coordDeriv
    rw [hR, fderiv_fun_sub (hW z) hq]
    rfl
  rw [jet_eq_coordDeriv h, hsub, ← hqd]
  exact (sub_add_cancel _ _).symm

end SigmaModel.GradCoordinateMoments
