module

public import SigmaModel.Proofs.Grad.FrameRule.FrameRule
public import SigmaModel.Proofs.Grad.CoordinateMoments.Potential
public import SigmaModel.Proofs.Stiff.Inverse.Gauge
public import SigmaModel.Proofs.Stiff.RegularFamily.Chart
public import SigmaModel.Proofs.Grad.ResponseFormula.Gibbs
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# GradResponseFormula: two frame paths with the same first derivative
The response is defined with the frame velocity of P2:L3082, the regular average with the
transported frames. Along the coarse field `V + t w` the transported frames, rotated at each
site by `exp (t A_x)` with a skew `A_x`, have this velocity. The rotation is a change of the
integration variables, so the derivatives of the potential and of the spins along the rotated
path are `dotPotential` and the frame velocity (P2:L3141–3145).
The private smoothness and norm-derivative steps follow `remainder_smoothAt` in
`Grad/CoordinateMoments/Potential.lean` and `hasDerivAt_hat` in `Grad/FrameRule/FrameRule.lean`,
which are private there.
-/

public section

open Set Filter SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad
open SigmaModel.RegularFamily SigmaModel.CompactMinimumComparison
open SigmaModel.GradCoordinateMoments (Field)
open scoped Topology RealInnerProductSpace

namespace SigmaModel.GradResponseFormula

variable {g : Grid} {d : ℕ}

local notation "Param" => (g.Y → Amb (d+1)) × (g.X → Amb d →L[ℝ] Amb (d+1))

/-- The potential as a function of the ambient coarse field and arbitrary frames. -/
private noncomputable def potF (D : ConditionalData g d) (z : EuclidCoords g.X d) (p : Param) :
    ℝ :=
  normalizedExtension (fun V' => D.W V' (fun x a => p.2 x a) z) p.1

/-- The spins as functions of the ambient coarse field and arbitrary frames. -/
private noncomputable def qF (D : ConditionalData g d) (z : EuclidCoords g.X d) (p : Param)
    (x : g.X) : Amb (d+1) :=
  spinAt (hat (∑ Y, g.P D.φ D.incoming.K x Y • hat (p.1 Y))) (fun a => p.2 x a)
    (cutCoord D.trunc D.tests.τ (euclidSite z x))

/-! ## Smoothness at the base point -/

private theorem smoothAt_base {D : ConditionalData g d} {V : Config g.Y (d+1)}
    {E : Frame d g.X} (h : Field D V E) (L : g.X → Amb d →L[ℝ] Amb (d+1))
    (hL : ∀ x a, E x a = L x a) (z : EuclidCoords g.X d) :
    (∀ x, ContDiffAt ℝ (⊤ : ℕ∞) (fun p => qF D z p x) (fun Y => (V Y : Amb (d+1)), L)) ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (potF D z) (fun Y => (V Y : Amb (d+1)), L) := by
  set p0 : Param := (fun Y => (V Y : Amb (d+1)), L) with hp0
  let u : g.X → Amb d := fun x => cutCoord D.trunc D.tests.τ (euclidSite z x)
  let N : g.Y → Param → Amb (d+1) := fun Y p => hat (p.1 Y)
  let q : g.X → Param → Amb (d+1) := fun x p => qF D z p x
  have hV0 (Y : g.Y) : p0.1 Y ≠ 0 := by
    have : ‖(V Y : Amb (d+1))‖ = 1 := by simp
    change (V Y : Amb (d+1)) ≠ 0
    exact norm_ne_zero_iff.mp (by rw [this]; norm_num)
  have hN0 (Y : g.Y) : N Y p0 = (V Y : Amb (d+1)) := hat_coe (V Y)
  have hP0 (x : g.X) : (∑ Y, g.P D.φ D.incoming.K x Y • N Y p0) =
      g.predict D.φ D.incoming.K V x := by
    simp only [hN0]
    rfl
  have hN (Y : g.Y) : ContDiffAt ℝ (⊤ : ℕ∞) (N Y) p0 :=
    (hat_smooth (hV0 Y)).comp p0 (f := fun p : Param => p.1 Y)
      (((contDiff_apply ℝ (Amb (d+1)) Y).comp contDiff_fst).contDiffAt)
  have hF (x : g.X) (a : Amb d) : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : Param => p.2 x a) p0 :=
    (((contDiff_apply ℝ (Amb d →L[ℝ] Amb (d+1)) x).comp contDiff_snd).clm_apply
      contDiff_const).contDiffAt
  have hq (x : g.X) : ContDiffAt ℝ (⊤ : ℕ∞) (q x) p0 := by
    have hT : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun p => hat (∑ Y, g.P D.φ D.incoming.K x Y • N Y p)) p0 := by
      refine (hat_smooth ?_).comp p0
        (f := fun p => ∑ Y, g.P D.φ D.incoming.K x Y • N Y p)
        (ContDiffAt.sum fun Y _ => (hN Y).const_smul _)
      rw [hP0]
      exact h.predict x
    exact ((contDiffAt_const (c := Real.sqrt (1 - ‖u x‖^2))).smul hT).add (hF x (u x))
  have hqbase (x : g.X) : q x p0 = D.q V E z x := by
    change spinAt (hat (∑ Y, g.P D.φ D.incoming.K x Y • N Y p0)) (fun a => L x a) (u x) = _
    rw [hP0]
    change _ = spinAt (D.pred V x) (E x) (u x)
    rw [show E x = fun a => L x a from funext (hL x)]
    rfl
  refine ⟨hq, ?_⟩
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
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hqbase]
      exact congrArg _ (hat_coe (w x))
    rw [hm]
    exact hwmean Y
  have hquad (a : g.X → Amb d) : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : Param => (∑ x, ∑ y, g.A D.φ D.incoming.K x y * ⟪p.2 x (a x), p.2 y (a y)⟫) / 2)
      p0 :=
    (ContDiffAt.sum fun x _ => ContDiffAt.sum fun y _ =>
      contDiffAt_const.mul ((hF x (a x)).inner ℝ (hF y (a y)))).div_const 2
  have hform : ContDiffAt ℝ (⊤ : ℕ∞) (fun p =>
      normalizedExtension D.incoming.U (fun x => q x p) +
        (∑ Y, ‖N Y p - hat (∑ x, g.Q D.φ Y x • hat (q x p))‖^2 / 2) +
        (∑ x, ∑ y, g.A D.φ D.incoming.K x y *
          ⟪p.2 x (euclidSite z x), p.2 y (euclidSite z y)⟫) / 2 -
        (∑ x, ∑ y, g.A D.φ D.incoming.K x y * ⟪p.2 x (u x), p.2 y (u y)⟫) / 2 +
        (∑ x, Real.log (1 - ‖u x‖^2)) / (2 * D.b)) p0 := by
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p =>
        ∑ Y, ‖N Y p - hat (∑ x, g.Q D.φ Y x • hat (q x p))‖^2 / 2) p0 :=
      ContDiffAt.sum fun Y _ => (((hN Y).sub (hmean Y)).norm_sq ℝ).div_const _
    exact (((hU.add h1).add (hquad (fun x => euclidSite z x))).sub (hquad u)).add
      contDiffAt_const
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
  have hq' (x : g.X) : D.q (fun Y => unitSpin (p.1 Y) (hp1 Y)) (fun x a => p.2 x a) z x ≠ 0 :=
    hp2 x
  unfold potF
  rw [normalizedExtension, dite_eq_left hp1]
  unfold ConditionalData.W
  simp only
  rw [normalizedExtension, dite_eq_left hq',
    show normalizedExtension D.incoming.U (fun x => q x p) =
      D.incoming.U (fun x => unitSpin (q x p) (hp2 x)) by
        rw [normalizedExtension, dite_eq_left hp2]]
  unfold ConditionalData.quad Grid.Wzero Grid.noiseChord Grid.mean
  rfl

/-! ## The two paths -/

private theorem hasDerivAt_hat {n : ℕ} {f : ℝ → Amb n} {f' p : Amb n}
    (hf : HasDerivAt f f' 0) (hp : f 0 = p) (hp0 : p ≠ 0) :
    HasDerivAt (fun t => hat (f t)) (‖p‖⁻¹ • Bg.spinProj (‖p‖⁻¹ • p) f') 0 := by
  have hn : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp0
  have hsq : HasDerivAt (fun t => Real.sqrt (‖f t‖ ^ 2)) (inner ℝ p f' / ‖p‖) 0 := by
    refine (hf.norm_sq.sqrt (by rw [hp]; positivity)).congr_deriv ?_
    rw [hp, Real.sqrt_sq (norm_nonneg _)]
    ring
  have hnorm : HasDerivAt (fun t => ‖f t‖) (inner ℝ p f' / ‖p‖) 0 := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hsq
  have h := (hnorm.inv (by rwa [hp])).smul hf
  refine h.congr_deriv ?_
  simp only [Pi.inv_apply, hp, Bg.spinProj, real_inner_smul_left, smul_sub, smul_smul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp

/-- The shortest rotation of tangent vectors as a linear map. -/
private noncomputable def transportL {n : ℕ} (T T' : Amb n) : Amb n →L[ℝ] Amb n :=
  ContinuousLinearMap.id ℝ (Amb n) -
    (1 + ⟪T, T'⟫)⁻¹ •
      ContinuousLinearMap.smulRightL ℝ (Amb n) (Amb n) (innerSL ℝ T') (T + T')

private theorem transportL_apply {n : ℕ} (T T' v : Amb n) :
    transportL T T' v = transport T T' v := by
  simp only [transportL, transport, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
    ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_smul, div_eq_inv_mul]

private theorem hasDerivAt_transportL {n : ℕ} {T : ℝ → Amb n} {T0 S : Amb n}
    (hT : HasDerivAt T S 0) (h0 : T 0 = T0) (hn : ‖T0‖ = 1) (hS : ⟪T0, S⟫ = 0) :
    ∃ D' : Amb n →L[ℝ] Amb n, HasDerivAt (fun t => transportL T0 (T t)) D' 0 ∧
      ∀ v, ⟪T0, v⟫ = 0 → D' v = -(⟪S, v⟫ • T0) := by
  have h00 : ⟪T0, T0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hc : HasDerivAt (fun t => (1 + ⟪T0, T t⟫)⁻¹) 0 0 := by
    have h1 : HasDerivAt (fun t => 1 + ⟪T0, T t⟫) 0 0 := by
      have := ((hasDerivAt_const (0 : ℝ) T0).inner ℝ hT).const_add 1
      refine this.congr_deriv ?_
      rw [inner_zero_left, add_zero, hS]
    have h2 := h1.inv (by rw [h0, h00]; norm_num)
    exact h2.congr_deriv (by rw [neg_zero, zero_div])
  have hd : DifferentiableAt ℝ (fun t => transportL T0 (T t)) 0 := by
    have hi : DifferentiableAt ℝ (fun t => innerSL ℝ (T t)) 0 :=
      ((innerSL ℝ (E := Amb n)).hasFDerivAt.comp_hasDerivAt 0 hT).differentiableAt
    have hM : DifferentiableAt ℝ
        (fun t => ContinuousLinearMap.smulRightL ℝ (Amb n) (Amb n) (innerSL ℝ (T t)) (T0 + T t))
        0 :=
      ((ContinuousLinearMap.smulRightL ℝ (Amb n) (Amb n)).differentiableAt.comp (0 : ℝ)
        hi).clm_apply (hT.const_add T0).differentiableAt
    exact (differentiableAt_const (ContinuousLinearMap.id ℝ (Amb n))).sub
      (hc.differentiableAt.smul hM)
  refine ⟨_, hd.hasDerivAt, fun v hv => ?_⟩
  have h1 := hd.hasDerivAt.clm_apply (hasDerivAt_const (0 : ℝ) v)
  rw [map_zero, add_zero] at h1
  refine h1.unique ?_
  have heq : (fun t => transportL T0 (T t) v) =
      fun t => v - ((1 + ⟪T0, T t⟫)⁻¹ * ⟪T t, v⟫) • (T0 + T t) := by
    funext t
    rw [transportL_apply, transport, div_eq_inv_mul]
  rw [heq]
  have h2 := hc.mul (hT.inner ℝ (hasDerivAt_const (0 : ℝ) v))
  have h3 := (h2.smul (hT.const_add T0)).const_sub v
  refine h3.congr_deriv ?_
  simp only [Pi.mul_apply, h0, h00, hv, inner_zero_right, mul_zero, zero_smul, zero_add]
  rw [← two_smul ℝ T0, smul_smul]
  congr 2
  ring

/-- The velocity of the prediction, the frame velocity, and the rotation which carries the
velocity of the transported frames to the frame velocity. -/
private theorem velocity_data {D : ConditionalData g d} {V : Config g.Y (d+1)}
    {E : Frame d g.X} (h : Field D V E) {a B : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hleg : g.Legal) (hP : g.PredictionBound D.φ D.incoming.K a B)
    (hpred : ∀ x, 3/4 ≤ ‖g.predict D.φ D.incoming.K V x‖)
    {w : g.Y → Amb (d+1)} (hw : Tangent V w) :
    ∃ (S : g.X → Amb (d+1)) (A : g.X → Amb d →L[ℝ] Amb d),
      (∀ x u v, ⟪A x u, v⟫ = -⟪u, A x v⟫) ∧
      (∀ x, HasDerivAt
        (fun t : ℝ => hat (∑ Y, g.P D.φ D.incoming.K x Y • hat ((V Y : Amb (d+1)) + t • w Y)))
        (S x) 0) ∧
      (∀ x, ⟪D.pred V x, S x⟫ = 0) ∧
      (∀ x, frameVelocity D V w x (D.pred V x) = S x) ∧
      (∀ x u, (gradVariation D V E w).frameDot x u = frameVelocity D V w x (E x u)) ∧
      ∀ x u, frameVelocity D V w x (E x u) =
        -(⟪S x, E x u⟫ • D.pred V x) + E x (A x u) := by
  obtain ⟨C, hC, hfr⟩ := GradFrameRule.proof a B ha hB
  obtain ⟨hvalid, hmore⟩ := hfr (a/2) (half_pos ha) (by linarith) g d D hleg hP V hpred E
    h.frame w hw
  have hV (Y : g.Y) : ‖(V Y : Amb (d+1))‖ = 1 := by simp
  have hne (t : ℝ) (Y : g.Y) : (V Y : Amb (d+1)) + t • w Y ≠ 0 := by
    intro h0
    have h1 : ⟪(V Y : Amb (d+1)), (V Y : Amb (d+1)) + t • w Y⟫ = 1 := by
      rw [inner_add_right, real_inner_smul_right, hw Y, mul_zero, add_zero,
        real_inner_self_eq_norm_sq, hV, one_pow]
    rw [h0, inner_zero_right] at h1
    exact zero_ne_one h1
  have hspin (Y : g.Y) :
      HasDerivAt (fun t : ℝ => hat ((V Y : Amb (d+1)) + t • w Y)) (w Y) 0 := by
    have hf : HasDerivAt (fun t : ℝ => (V Y : Amb (d+1)) + t • w Y) (w Y) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const (w Y)).const_add (V Y : Amb (d+1))
      rwa [one_smul] at this
    have h0 : (V Y : Amb (d+1)) + (0 : ℝ) • w Y = (V Y : Amb (d+1)) := by
      rw [zero_smul, add_zero]
    have h1 : (V Y : Amb (d+1)) ≠ 0 := by
      rw [← norm_ne_zero_iff, hV]
      exact one_ne_zero
    refine (hasDerivAt_hat hf h0 h1).congr_deriv ?_
    rw [hV, inv_one, one_smul, one_smul, Bg.spinProj, hw Y, zero_smul, sub_zero]
  have hp (x : g.X) : g.predict D.φ D.incoming.K V x ≠ 0 := h.predict x
  have hT (x : g.X) : HasDerivAt
      (fun t : ℝ => hat (∑ Y, g.P D.φ D.incoming.K x Y • hat ((V Y : Amb (d+1)) + t • w Y)))
      (dotT D V w x) 0 := by
    have hq : HasDerivAt
        (fun t : ℝ => ∑ Y, g.P D.φ D.incoming.K x Y • hat ((V Y : Amb (d+1)) + t • w Y))
        (∑ Y, g.P D.φ D.incoming.K x Y • w Y) 0 :=
      HasDerivAt.fun_sum fun Y _ => (hspin Y).fun_const_smul _
    have hq0 : (∑ Y, g.P D.φ D.incoming.K x Y • hat ((V Y : Amb (d+1)) + (0 : ℝ) • w Y)) =
        g.predict D.φ D.incoming.K V x := by
      refine Finset.sum_congr rfl fun Y _ => ?_
      rw [zero_smul, add_zero]
      exact congrArg _ (hat_coe (V Y))
    exact hasDerivAt_hat hq hq0 (hp x)
  have hframeDot (x : g.X) (u : Amb d) :
      (gradVariation D V E w).frameDot x u = frameVelocity D V w x (E x u) := by
    obtain ⟨e, he⟩ := (h.frame x).2.1
    have hsum : ∑ j : Fin d, u j • E x (EuclideanSpace.single j 1) = E x u := by
      simp only [he]
      conv_rhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr u]
      simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    rw [← hsum, map_sum]
    simp only [gradVariation, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, map_smul, EuclideanSpace.inner_single_left, map_one, one_mul]
  have hderiv (x : g.X) : deriv (fun t => normalizedExtension (fun V' => D.pred V' x)
      ((gradVariation D V E w).field V t)) 0 = dotT D V w x := by
    have he : (fun t => normalizedExtension (fun V' => D.pred V' x)
        ((gradVariation D V E w).field V t)) = fun t : ℝ =>
          hat (∑ Y, g.P D.φ D.incoming.K x Y • hat ((V Y : Amb (d+1)) + t • w Y)) := by
      funext t
      have ht : ∀ Y, (gradVariation D V E w).field V t Y ≠ 0 := hne t
      rw [normalizedExtension, dite_eq_left ht]
      rfl
    rw [he]
    exact (hT x).deriv
  have hsplit (x : g.X) := ConditionalInverse.moving_frame_split D V E (gradVariation D V E w)
    h.frame hvalid x
  choose A hskew _ hA using hsplit
  refine ⟨dotT D V w, A, fun x u v => hskew x u v, hT, fun x => ?_, fun x => (hmore x).2.1,
    hframeDot, fun x u => ?_⟩
  · have hpr : ⟪D.pred V x, D.pred V x⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, (h.frame x).1, one_pow]
    rw [dotT, real_inner_smul_right, Bg.spinProj, inner_sub_right, real_inner_smul_right, hpr,
      mul_one, sub_self, mul_zero]
  · rw [← hframeDot, hA x u, hderiv, neg_smul]

/-- Along `V + t w`, the transported frames rotated by `exp (t A)` give the potential
derivative `dotPotential` and the spin derivative given by the frame velocity. -/
theorem exists_rotation {D : ConditionalData g d} {V : Config g.Y (d+1)}
    {E : Frame d g.X} (h : Field D V E) {a B : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hleg : g.Legal) (hP : g.PredictionBound D.φ D.incoming.K a B)
    (hpred : ∀ x, 3/4 ≤ ‖g.predict D.φ D.incoming.K V x‖)
    {w : g.Y → Amb (d+1)} (hw : Tangent V w) :
    ∃ (A : g.X → Amb d →L[ℝ] Amb d) (R : ℝ → g.X → Amb d ≃ₗᵢ[ℝ] Amb d),
      (∀ x u v, inner ℝ (A x u) v = -inner ℝ u (A x v)) ∧
      ∀ z : EuclidCoords g.X d,
        let V' := fun t : ℝ => read V (fieldCoord V + t • fun c => w c.1 c.2)
        let ζ := fun t : ℝ => ConditionalInverse.frameCoords (R t) z
        ζ 0 = z ∧ HasDerivAt ζ (rotField A z) 0 ∧
        HasDerivAt (fun t => D.W (V' t) (D.localFrame V E (V' t)) (ζ t))
          (dotPotential D V E w z) 0 ∧
        HasDerivAt (fun t => D.q (V' t) (D.localFrame V E (V' t)) (ζ t))
          (fun x => frameVelocity D V w x (D.q V E z x)) 0 := by
  obtain ⟨S, A, hskew, hT, hST, hOT, hframeDot, hsplit⟩ :=
    velocity_data h ha hB hleg hP hpred hw
  choose e he using fun x => (h.frame x).2.1
  let L : g.X → Amb d →L[ℝ] Amb (d+1) := fun x => (e x).toContinuousLinearMap
  have hL (x : g.X) (u : Amb d) : E x u = L x u := congrFun (he x) u
  let Ω : g.X → Amb (d+1) →L[ℝ] Amb (d+1) := frameVelocity D V w
  -- the site rotations
  have hmem (t : ℝ) (x : g.X) : NormedSpace.exp (t • A x) ∈ unitary (Amb d →L[ℝ] Amb d) := by
    let : NormedAlgebra ℚ (Amb d →L[ℝ] Amb d) := NormedAlgebra.restrictScalars ℚ ℝ _
    refine NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ?_
    rw [skewAdjoint.mem_iff, ContinuousLinearMap.star_eq_adjoint]
    refine ContinuousLinearMap.ext fun u => ext_inner_right ℝ fun v => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [smul_apply, neg_apply, real_inner_smul_right, inner_neg_left,
      real_inner_smul_left, hskew x u v, mul_neg, neg_neg]
  let R : ℝ → g.X → Amb d ≃ₗᵢ[ℝ] Amb d := fun t x =>
    Unitary.linearIsometryEquiv ⟨_, hmem t x⟩
  have hR (t : ℝ) (x : g.X) (u : Amb d) : R t x u = NormedSpace.exp (t • A x) u := rfl
  refine ⟨A, R, hskew, fun z => ?_⟩
  intro V' ζ
  have hζ (t : ℝ) (c : EuclidCoord g.X d) :
      ζ t c = NormedSpace.exp (t • A c.1) (euclidSite z c.1) c.2 := rfl
  have hζ0 : ζ 0 = z := by
    funext c
    rw [hζ, show (0 : ℝ) • A c.1 = 0 by ext u : 1; simp, NormedSpace.exp_zero]
    rfl
  have hexp0 (x : g.X) : NormedSpace.exp ((0 : ℝ) • A x) = 1 := by
    rw [show (0 : ℝ) • A x = 0 by ext u : 1; simp, NormedSpace.exp_zero]
  have hexp (x : g.X) : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A x)) (A x) 0 := by
    have := hasDerivAt_exp_smul_const (𝕂 := ℝ) (A x) (0 : ℝ)
    rwa [hexp0, one_mul] at this
  have hζd : HasDerivAt ζ (rotField A z) 0 := by
    refine hasDerivAt_pi.mpr fun c => ?_
    have h1 := (hexp c.1).clm_apply (hasDerivAt_const (0 : ℝ) (euclidSite z c.1))
    rw [map_zero, add_zero] at h1
    have h2 := (PiLp.proj 2 (fun _ : Fin d => ℝ) c.2).hasFDerivAt.comp_hasDerivAt 0 h1
    exact h2
  -- the two paths
  let p0 : Param := (fun Y => (V Y : Amb (d+1)), L)
  let v : ℝ → g.Y → Amb (d+1) := fun t Y => (V Y : Amb (d+1)) + t • w Y
  have hv : HasDerivAt v w 0 := by
    refine hasDerivAt_pi.mpr fun Y => ?_
    have := ((hasDerivAt_id (0 : ℝ)).smul_const (w Y)).const_add (V Y : Amb (d+1))
    rwa [one_smul] at this
  let pA : ℝ → Param := fun t => (v t, fun x => L x + t • (Ω x).comp (L x))
  let Tp : ℝ → g.X → Amb (d+1) := fun t x =>
    hat (∑ Y, g.P D.φ D.incoming.K x Y • hat (v t Y))
  let M : ℝ → g.X → Amb d →L[ℝ] Amb (d+1) := fun t x =>
    (transportL (D.pred V x) (Tp t x)).comp (L x)
  let pB : ℝ → Param := fun t =>
    (v t, fun x => (M t x).comp (NormedSpace.exp (t • A x)))
  have hTp0 (x : g.X) : Tp 0 x = D.pred V x := by
    change hat (∑ Y, g.P D.φ D.incoming.K x Y • hat (v 0 Y)) = hat (g.predict D.φ D.incoming.K V x)
    refine congrArg hat (Finset.sum_congr rfl fun Y _ => ?_)
    change _ • hat ((V Y : Amb (d+1)) + (0 : ℝ) • w Y) = _
    rw [zero_smul, add_zero]
    exact congrArg _ (hat_coe (V Y))
  have horth (x : g.X) (u : Amb d) : ⟪D.pred V x, L x u⟫ = 0 := by
    rw [← hL]
    exact (h.frame x).2.2 u
  have hM0 (x : g.X) : M 0 x = L x := by
    refine ContinuousLinearMap.ext fun u => ?_
    change transportL (D.pred V x) (Tp 0 x) (L x u) = L x u
    rw [hTp0, transportL_apply, transport, horth, zero_div, zero_smul, sub_zero]
  have hv0 : v 0 = fun Y => (V Y : Amb (d+1)) := by
    funext Y
    change (V Y : Amb (d+1)) + (0 : ℝ) • w Y = _
    rw [zero_smul, add_zero]
  have hpA0 : pA 0 = p0 := by
    refine Prod.ext hv0 (funext fun x => ?_)
    change L x + (0 : ℝ) • (Ω x).comp (L x) = L x
    rw [show (0 : ℝ) • (Ω x).comp (L x) = 0 by ext u : 1; simp, add_zero]
  have hpB0 : pB 0 = p0 := by
    refine Prod.ext hv0 (funext fun x => ?_)
    change (M 0 x).comp (NormedSpace.exp ((0 : ℝ) • A x)) = L x
    rw [hexp0, hM0]
    rfl
  have hpA : HasDerivAt pA (w, fun x => (Ω x).comp (L x)) 0 := by
    refine hv.prodMk (hasDerivAt_pi.mpr fun x => ?_)
    have := ((hasDerivAt_id (0 : ℝ)).smul_const ((Ω x).comp (L x))).const_add (L x)
    rwa [one_smul] at this
  have hpB : HasDerivAt pB (w, fun x => (Ω x).comp (L x)) 0 := by
    refine hv.prodMk (hasDerivAt_pi.mpr fun x => ?_)
    obtain ⟨D', hD', hD'v⟩ := hasDerivAt_transportL (T := fun t => Tp t x)
      (T0 := D.pred V x) (hT x) (hTp0 x) (h.frame x).1 (hST x)
    have h1 := (hD'.clm_comp (hasDerivAt_const (0 : ℝ) (L x))).clm_comp (hexp x)
    refine h1.congr_deriv ?_
    have h0 : (transportL (D.pred V x) (Tp 0 x)).comp (L x) = L x := hM0 x
    rw [h0, hexp0, ContinuousLinearMap.comp_zero, add_zero]
    refine ContinuousLinearMap.ext fun u => ?_
    change D' (L x u) + L x (A x u) = Ω x (L x u)
    rw [hD'v _ (horth x u), ← hL, ← hL]
    exact (hsplit x u).symm
  -- derivatives at the base point
  have hsm := smoothAt_base h L hL
  have hchain {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : Param → G)
      (hf : DifferentiableAt ℝ f p0) (p : ℝ → Param) (hp0 : p 0 = p0)
      (hp : HasDerivAt p (w, fun x => (Ω x).comp (L x)) 0) :
      HasDerivAt (fun t => f (p t)) (fderiv ℝ f p0 (w, fun x => (Ω x).comp (L x))) 0 := by
    have hf' := hf.hasFDerivAt
    rw [← hp0] at hf'
    have := hf'.comp_hasDerivAt 0 hp
    rwa [hp0] at this
  have hne (t : ℝ) : ∀ Y, coordField (fieldCoord V + t • fun c : g.Y × Fin (d+1) =>
      w c.1 c.2) Y ≠ 0 := by
    intro Y h0
    have h1 : ⟪(V Y : Amb (d+1)), (V Y : Amb (d+1)) + t • w Y⟫ = 1 := by
      rw [inner_add_right, real_inner_smul_right, hw Y, mul_zero, add_zero,
        real_inner_self_eq_norm_sq, show ‖(V Y : Amb (d+1))‖ = 1 by simp, one_pow]
    change (V Y : Amb (d+1)) + t • w Y = 0 at h0
    rw [h0, inner_zero_right] at h1
    exact zero_ne_one h1
  have hV' (t : ℝ) (Y : g.Y) : (V' t Y : Amb (d+1)) = hat (v t Y) :=
    read_eq (hne t) Y
  have hpred' (t : ℝ) (x : g.X) : D.pred (V' t) x = Tp t x := by
    change hat (∑ Y, g.P D.φ D.incoming.K x Y • (V' t Y : Amb (d+1))) = _
    simp only [hV']
    rfl
  have hlocal (t : ℝ) : D.localFrame V E (V' t) = fun x u => M t x u := by
    funext x u
    change transport (D.pred V x) (D.pred (V' t) x) (E x u) =
      transportL (D.pred V x) (Tp t x) (L x u)
    rw [transportL_apply, hpred', hL]
  have hrot (t : ℝ) : (fun x u => (pB t).2 x u) =
      fun x u => M t x (R t x u) := rfl
  have hW (t : ℝ) : D.W (V' t) (D.localFrame V E (V' t)) (ζ t) = potF D z (pB t) := by
    have h1 := (ConditionalInverse.potentials_frameCoords D (V' t) (M t) (R t) z 0).1
    rw [hlocal]
    refine h1.symm.trans ?_
    unfold potF
    have hn : ∀ Y, (pB t).1 Y ≠ 0 := hne t
    rw [normalizedExtension, dite_eq_left hn, hrot]
    have : V' t = fun Y => unitSpin ((pB t).1 Y) (hn Y) := by
      funext Y
      exact Subtype.ext (hV' t Y)
    rw [this]
  have hq (t : ℝ) : D.q (V' t) (D.localFrame V E (V' t)) (ζ t) = qF D z (pB t) := by
    funext x
    rw [hlocal]
    have hcut : cutCoord D.trunc D.tests.τ (euclidSite (ζ t) x) =
        R t x (cutCoord D.trunc D.tests.τ (euclidSite z x)) := by
      rw [show euclidSite (ζ t) x = R t x (euclidSite z x) from
        ConditionalInverse.euclidSite_frameCoords (R t) z x, cutCoord, cutCoord,
        (R t x).norm_map, map_smul]
    change spinAt (D.pred (V' t) x) (fun u => M t x u)
      (cutCoord D.trunc D.tests.τ (euclidSite (ζ t) x)) = _
    rw [hcut, hpred']
    unfold spinAt qF
    rw [(R t x).norm_map]
    rfl
  refine ⟨hζ0, hζd, ?_, ?_⟩
  · have hd : DifferentiableAt ℝ (potF D z) p0 := (hsm z).2.differentiableAt (by simp)
    have h1 := hchain (potF D z) hd pA hpA0 hpA
    have h2 := hchain (potF D z) hd pB hpB0 hpB
    have hdot : dotPotential D V E w z = deriv (fun t => potF D z (pA t)) 0 := by
      have hfr (t : ℝ) : (gradVariation D V E w).frames E t = fun x u => (pA t).2 x u := by
        funext x u
        change E x u + t • (gradVariation D V E w).frameDot x u = L x u + t • Ω x (L x u)
        rw [hframeDot, hL]
      change deriv (fun t => normalizedExtension
        (fun V'' => D.W V'' ((gradVariation D V E w).frames E t) z) (v t)) 0 = _
      simp only [hfr]
      rfl
    rw [hdot, h1.deriv]
    simp only [hW]
    exact h2
  · have hd (x : g.X) : DifferentiableAt ℝ (fun p => qF D z p x) p0 :=
      ((hsm z).1 x).differentiableAt (by simp)
    simp only [hq]
    refine hasDerivAt_pi.mpr fun x => ?_
    have h1 := hchain (fun p => qF D z p x) (hd x) pA hpA0 hpA
    have h2 := hchain (fun p => qF D z p x) (hd x) pB hpB0 hpB
    refine h2.congr_deriv (h1.unique ?_)
    let u := cutCoord D.trunc D.tests.τ (euclidSite z x)
    have h3 : HasDerivAt (fun t => Real.sqrt (1 - ‖u‖^2) • Tp t x + (L x u + t • Ω x (L x u)))
        (Real.sqrt (1 - ‖u‖^2) • S x + Ω x (L x u)) 0 := by
      have h4 := ((hasDerivAt_id (0 : ℝ)).smul_const (Ω x (L x u))).const_add (L x u)
      rw [one_smul] at h4
      exact ((hT x).const_smul (Real.sqrt (1 - ‖u‖^2))).add h4
    refine h3.congr_deriv ?_
    change _ = Ω x (spinAt (D.pred V x) (E x) u)
    rw [spinAt, map_add, map_smul, hOT, hL]

end SigmaModel.GradResponseFormula
