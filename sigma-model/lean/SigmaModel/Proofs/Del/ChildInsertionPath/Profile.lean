module

public import SigmaModel.Defs.Del.Insertion
public import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation
public import SigmaModel.Proofs.Geom.Profile.Regular
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Profiles, frames and arcs for DelChildInsertionPath (P2:L3898–3906, L4038–4045)

The unit profile and its scaling, the frame map of a base and a tangent vector, an arc of
phases, shortest rotations and normalised segments on the sphere.
-/

public section

namespace SigmaModel.DelChildInsertionPath

open Compact Del
open scoped Matrix

noncomputable section

/-! ### The profile at unit scale -/

/-- The profile of scale one and cutoff radius `D`. -/
def unitProfile (ψ : ℝ → ℝ) (D : ℝ) : E2 → Amb 3 :=
  insertionProfile ψ D 1 (ContinuousLinearEquiv.refl ℝ E2)

theorem insertionProfile_eq_unit (ψ : ℝ → ℝ) (D : ℝ) {s : ℝ} (hs : 0 < s) (z : E2) :
    insertionProfile ψ (D * s) s (ContinuousLinearEquiv.refl ℝ E2) z =
      unitProfile ψ D (s⁻¹ • z) := by
  have hn : ‖s⁻¹ • z‖ = ‖z‖ / s := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs, inv_mul_eq_div]
  have ha : ‖s⁻¹ • z‖ / D = ‖z‖ / (D * s) := by rw [hn, div_div, mul_comm]
  have hz (i : Fin 2) : (s⁻¹ • z) i = z i / s := by
    rw [PiLp.smul_apply, smul_eq_mul, inv_mul_eq_div]
  unfold unitProfile insertionProfile
  simp only [ContinuousLinearEquiv.refl_apply, one_mul, ha, hz]
  rw [hn]
  set a := ψ (‖z‖ / (D * s)) with hadef
  have hd : (‖z‖ / s) ^ 2 + a ^ 2 = (‖z‖ ^ 2 + (s * a) ^ 2) / s ^ 2 := by
    field_simp
  have e1 (c : ℝ) : 2 * (s * a) * c / (‖z‖ ^ 2 + (s * a) ^ 2) =
      2 * a * (c / s) / ((‖z‖ / s) ^ 2 + a ^ 2) := by
    rw [hd]
    field_simp
  have e2 (c : ℝ) : -2 * (s * a) * c / (‖z‖ ^ 2 + (s * a) ^ 2) =
      -2 * a * (c / s) / ((‖z‖ / s) ^ 2 + a ^ 2) := by
    rw [hd]
    field_simp
  have e3 : (‖z‖ ^ 2 - (s * a) ^ 2) / (‖z‖ ^ 2 + (s * a) ^ 2) =
      ((‖z‖ / s) ^ 2 - a ^ 2) / ((‖z‖ / s) ^ 2 + a ^ 2) := by
    rw [hd]
    field_simp
  rw [e1, e2, e3]

theorem unitProfile_props (ψ : ℝ → ℝ) (hψ : InsertionCutoff ψ) (D : ℝ) (hD : 1 ≤ D) :
    ∃ A : ℝ, 0 < A ∧ (∀ z, ‖unitProfile ψ D z‖ = 1) ∧
      (∀ z, 2 * D ≤ ‖z‖ → unitProfile ψ D z = EuclideanSpace.single 2 1) ∧
      ∀ x y, ‖unitProfile ψ D x - unitProfile ψ D y‖ ≤ A * ‖x - y‖ := by
  set idE := ContinuousLinearEquiv.refl ℝ E2
  have hid : ‖idE.toContinuousLinearMap‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  obtain ⟨A, hA, h⟩ := InsertionProfileRegular.proof ψ hψ 1 le_rfl D hD
  obtain ⟨hsmooth, hprofile⟩ := h idE hid hid
  obtain ⟨hn, hext, hd, _⟩ := hprofile 1 one_pos
  simp only [mul_one] at hn hext hd
  unfold unitProfile
  refine ⟨A, hA, hn, hext, fun x y => ?_⟩
  have hsm : ContDiff ℝ (1 : WithTop ℕ∞) (insertionProfile ψ D 1 idE) := by
    apply contDiffOn_univ.mp
    have := (hsmooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ _)).comp
      (contDiffOn_const.prodMk contDiffOn_id :
        ContDiffOn ℝ (1 : WithTop ℕ∞) (fun z : E2 => ((1 : ℝ), z)) Set.univ)
      (fun _ _ => by simp)
    simpa only [Function.comp_def, id_eq, mul_one] using this
  refine (convex_univ : Convex ℝ (Set.univ : Set E2)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hsm.differentiable (by simp) z) (fun z _ => ?_) (Set.mem_univ y) (Set.mem_univ x)
  have := hd 1 le_rfl (by decide) z
  rw [norm_iteratedFDeriv_one, pow_one, div_one] at this
  exact this

/-! ### The frame map -/

private def cross (v w : Amb 3) : Amb 3 :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp v) (WithLp.ofLp w))

private theorem inner_eq_dot (v w : Amb 3) :
    inner ℝ v w = WithLp.ofLp v ⬝ᵥ WithLp.ofLp w := by
  simp only [PiLp.inner_apply, Real.inner_apply, dotProduct]

private theorem inner_cross_left (v w : Amb 3) : inner ℝ v (cross v w) = 0 := by
  rw [inner_eq_dot]
  exact dot_self_cross _ _

private theorem inner_cross_right (v w : Amb 3) : inner ℝ w (cross v w) = 0 := by
  rw [inner_eq_dot]
  exact dot_cross_self _ _

private theorem cross_norm_sq (v w : Amb 3) :
    ‖cross v w‖ ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 - inner ℝ v w ^ 2 := by
  rw [← real_inner_self_eq_norm_sq v, ← real_inner_self_eq_norm_sq w,
    ← real_inner_self_eq_norm_sq (cross v w)]
  rw [inner_eq_dot, cross, WithLp.ofLp_toLp, cross_dot_cross]
  rw [← inner_eq_dot, ← inner_eq_dot, ← inner_eq_dot, ← inner_eq_dot, real_inner_comm w v,
    pow_two]

private theorem cross_norm_le (v w : Amb 3) : ‖cross v w‖ ≤ ‖v‖ * ‖w‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [cross_norm_sq, mul_pow]
  linarith [sq_nonneg (inner ℝ v w)]

private theorem cross_sub (b b' a a' : Amb 3) :
    cross b a - cross b' a' = cross (b - b') a + cross b' (a - a') := by
  unfold cross
  simp only [WithLp.ofLp_sub, map_sub, LinearMap.sub_apply, WithLp.toLp_sub]
  abel

/-- The linear map sending the reference triple to `a`, the oriented normal and `b`. -/
def frameMap (b a : Amb 3) (sign : Fin 2) (w : Amb 3) : Amb 3 :=
  w 0 • a + ((if sign = 0 then 1 else -1) * w 1) • cross b a + w 2 • b

theorem profileAt_eq_frameMap (ψ : ℝ → ℝ) (radius t : ℝ) (frame : Sph 3 → Sph 3) (b : Sph 3)
    (v : Sph 2) (sign : Fin 2) (z : E2) :
    profileAt ψ radius t frame b v sign z =
      frameMap b (frameVector frame b v) sign
        (insertionProfile ψ radius t (ContinuousLinearEquiv.refl ℝ E2) z) := by
  unfold profileAt frameMap cross
  rfl

theorem frameMap_sub (b a : Amb 3) (sign : Fin 2) (w w' : Amb 3) :
    frameMap b a sign w - frameMap b a sign w' = frameMap b a sign (w - w') := by
  simp only [frameMap, PiLp.sub_apply, mul_sub, sub_smul]
  abel

theorem frameMap_pole (b a : Amb 3) (sign : Fin 2) :
    frameMap b a sign (EuclideanSpace.single 2 1) = b := by
  simp [frameMap]

theorem norm_frameMap {b a : Amb 3} (hb : ‖b‖ = 1) (ha : ‖a‖ = 1) (hba : inner ℝ b a = 0)
    (sign : Fin 2) (w : Amb 3) : ‖frameMap b a sign w‖ = ‖w‖ := by
  set c := cross b a with hc
  have hcn : ‖c‖ ^ 2 = 1 := by
    rw [hc, cross_norm_sq, ha, hb, hba]
    norm_num
  have hab : inner ℝ a b = 0 := (real_inner_comm _ _).trans hba
  have hcb : inner ℝ c b = 0 := (real_inner_comm _ _).trans (inner_cross_left _ _)
  have hac : inner ℝ a c = 0 := inner_cross_right _ _
  set s : ℝ := if sign = 0 then 1 else -1 with hsdef
  have hs : s ^ 2 = 1 := by rw [hsdef]; split <;> norm_num
  have hsq : ‖frameMap b a sign w‖ ^ 2 = ‖w‖ ^ 2 := by
    change ‖w 0 • a + (s * w 1) • c + w 2 • b‖ ^ 2 = ‖w‖ ^ 2
    rw [← real_inner_self_eq_norm_sq, real_inner_add_add_self, real_inner_add_add_self]
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, hac, hab, hcb,
      real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hb, ha, hcn,
      mul_one, mul_zero, add_zero]
    rw [EuclideanSpace.norm_sq_eq w, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [hs, one_mul]
  nlinarith only [hsq, norm_nonneg (frameMap b a sign w), norm_nonneg w]

theorem norm_frameMap_change {b b' a a' : Amb 3} (hb' : ‖b'‖ = 1) (ha : ‖a‖ = 1)
    (sign : Fin 2) {w : Amb 3} (hw : ‖w‖ = 1) :
    ‖frameMap b a sign w - frameMap b' a' sign w‖ ≤ 2 * ‖a - a'‖ + 2 * ‖b - b'‖ := by
  set s : ℝ := if sign = 0 then 1 else -1 with hsdef
  have hs : ‖s‖ = 1 := by rw [hsdef]; split <;> norm_num
  have e : frameMap b a sign w - frameMap b' a' sign w =
      w 0 • (a - a') + (s * w 1) • (cross b a - cross b' a') + w 2 • (b - b') := by
    simp only [frameMap, ← hsdef, smul_sub]
    abel
  have hw' (i : Fin 3) : ‖w i‖ ≤ 1 := (PiLp.norm_apply_le w i).trans_eq hw
  have hc : ‖cross b a - cross b' a'‖ ≤ ‖b - b'‖ + ‖a - a'‖ := by
    rw [cross_sub]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (cross_norm_le _ _).trans_eq ?_
      rw [ha, mul_one]
    · refine (cross_norm_le _ _).trans_eq ?_
      rw [hb', one_mul]
  have bound (c : ℝ) (v : Amb 3) (hc : ‖c‖ ≤ 1) : ‖c • v‖ ≤ ‖v‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) hc
  have h1 : ‖s * w 1‖ ≤ 1 := by
    rw [norm_mul, hs, one_mul]
    exact hw' 1
  rw [e]
  refine (norm_add₃_le).trans ?_
  have t1 := bound _ (a - a') (hw' 0)
  have t2 := (bound _ (cross b a - cross b' a') h1).trans hc
  have t3 := bound _ (b - b') (hw' 2)
  linarith

/-! ### Tangent vectors of the base -/

private def vecLin (frame : Sph 3 → Sph 3) (b : Sph 3) : Amb 2 →ₗ[ℝ] Amb 3 where
  toFun v := v 0 • (frame b : Amb 3) + v 1 • cross (b : Amb 3) (frame b : Amb 3)
  map_add' v w := by
    simp only [PiLp.add_apply, add_smul]
    abel
  map_smul' s v := by
    simp only [PiLp.smul_apply, smul_eq_mul, smul_add, smul_smul, RingHom.id_apply]

private theorem frame_facts {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame) (b : Sph 3) :
    ‖(b : Amb 3)‖ = 1 ∧ ‖(frame b : Amb 3)‖ = 1 ∧
      inner ℝ (b : Amb 3) (frame b : Amb 3) = 0 ∧
      ‖cross (b : Amb 3) (frame b : Amb 3)‖ = 1 := by
  have hb : ‖(b : Amb 3)‖ = 1 := norm_eq_of_mem_sphere b
  have hf' : ‖(frame b : Amb 3)‖ = 1 := norm_eq_of_mem_sphere _
  have hbf : inner ℝ (b : Amb 3) (frame b : Amb 3) = 0 := by
    rw [real_inner_comm]
    exact hf.2 b
  refine ⟨hb, hf', hbf, ?_⟩
  have h : ‖cross (b : Amb 3) (frame b : Amb 3)‖ ^ 2 = 1 := by
    rw [cross_norm_sq, hb, hf', hbf]
    norm_num
  nlinarith only [h, norm_nonneg (cross (b : Amb 3) (frame b : Amb 3))]

private theorem norm_vecLin {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame) (b : Sph 3)
    (v : Amb 2) : ‖vecLin frame b v‖ = ‖v‖ := by
  obtain ⟨_, hf', _, hc⟩ := frame_facts hf b
  have h : ‖vecLin frame b v‖ ^ 2 = ‖v‖ ^ 2 := by
    change ‖v 0 • (frame b : Amb 3) + v 1 • cross (b : Amb 3) (frame b : Amb 3)‖ ^ 2 = ‖v‖ ^ 2
    rw [← real_inner_self_eq_norm_sq, real_inner_add_add_self]
    simp only [real_inner_smul_left, real_inner_smul_right, inner_cross_right, mul_zero,
      add_zero, real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      hf', hc]
    rw [EuclideanSpace.norm_sq_eq v, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  nlinarith only [h, norm_nonneg (vecLin frame b v), norm_nonneg v]

theorem norm_frameVector {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame) (b : Sph 3)
    (v : Sph 2) : ‖frameVector frame b v‖ = 1 :=
  (norm_vecLin hf b v).trans (norm_eq_of_mem_sphere v)

theorem inner_frameVector {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame) (b : Sph 3)
    (v : Sph 2) : inner ℝ (b : Amb 3) (frameVector frame b v) = 0 := by
  obtain ⟨_, _, hbf, _⟩ := frame_facts hf b
  change inner ℝ (b : Amb 3) ((v : Amb 2) 0 • (frame b : Amb 3) +
    (v : Amb 2) 1 • cross (b : Amb 3) (frame b : Amb 3)) = 0
  simp [inner_add_right, real_inner_smul_right, hbf, inner_cross_left]

theorem norm_frameVector_sub {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame) (b : Sph 3)
    (v v' : Sph 2) :
    ‖frameVector frame b v - frameVector frame b v'‖ = ‖(v : Amb 2) - (v' : Amb 2)‖ := by
  change ‖vecLin frame b v - vecLin frame b v'‖ = _
  rw [← map_sub, norm_vecLin hf]

/-- Every unit tangent vector at the base is a phase of the frame. -/
theorem exists_phase {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame) (b : Sph 3) (a : Amb 3)
    (ha : ‖a‖ = 1) (hab : inner ℝ (b : Amb 3) a = 0) :
    ∃ v : Sph 2, frameVector frame b v = a := by
  obtain ⟨hb, hf', hbf, hc⟩ := frame_facts hf b
  set e : Fin 3 → Amb 3 :=
    ![(frame b : Amb 3), cross (b : Amb 3) (frame b : Amb 3), (b : Amb 3)] with he
  have hon : Orthonormal ℝ e := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i <;> simp [he, hc]
    · have h1 : inner ℝ (frame b : Amb 3) (cross (b : Amb 3) (frame b : Amb 3)) = 0 :=
        inner_cross_right _ _
      have h2 : inner ℝ (frame b : Amb 3) (b : Amb 3) = 0 := (real_inner_comm _ _).trans hbf
      have h3 : inner ℝ (cross (b : Amb 3) (frame b : Amb 3)) (b : Amb 3) = 0 :=
        (real_inner_comm _ _).trans (inner_cross_left _ _)
      have h1' := (real_inner_comm _ _).trans h1
      have h2' := (real_inner_comm _ _).trans h2
      have h3' := (real_inner_comm _ _).trans h3
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | simp [he, h1, h2, h3, h1', h2', h3']
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (Amb 3) := by simp
  set B := basisOfOrthonormalOfCardEqFinrank hon hcard with hB
  have hBe : ⇑B = e := coe_basisOfOrthonormalOfCardEqFinrank hon hcard
  set O := B.toOrthonormalBasis (hBe ▸ hon) with hO
  have hOe : ⇑O = e := by rw [hO, Module.Basis.coe_toOrthonormalBasis, hBe]
  have hrep := O.sum_repr' a
  simp only [hOe, Fin.sum_univ_three] at hrep
  have e2 : inner ℝ (e 2) a = 0 := by simpa [he] using hab
  rw [e2, zero_smul, add_zero] at hrep
  set x : Amb 2 := WithLp.toLp 2 ![inner ℝ (e 0) a, inner ℝ (e 1) a] with hx
  have hxa : vecLin frame b x = a := by
    change x 0 • e 0 + x 1 • e 1 = a
    simpa [hx] using hrep
  have hxn : ‖x‖ = 1 := by rw [← norm_vecLin hf b, hxa, ha]
  exact ⟨⟨x, by simpa using hxn⟩, hxa⟩

/-! ### An arc of phases -/

theorem exists_phase_arc (v₀ v₁ : Sph 2) :
    ∃ γ : ℝ → Sph 2, γ 0 = v₀ ∧ γ 1 = v₁ ∧
      ∀ t u, ‖(γ t : Amb 2) - (γ u : Amb 2)‖ ≤ 14 * |t - u| := by
  have angle_of (v : Sph 2) : ∃ θ : ℝ, |θ| ≤ Real.pi ∧ (v : Amb 2) 0 = Real.cos θ ∧
      (v : Amb 2) 1 = Real.sin θ := by
    set z : ℂ := ⟨(v : Amb 2) 0, (v : Amb 2) 1⟩ with hz
    have hn : ‖z‖ = 1 := by
      have h : ‖(v : Amb 2)‖ ^ 2 = 1 := by simp
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
      simp only [Real.norm_eq_abs, sq_abs] at h
      have h' : ‖z‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [hz]
        nlinarith
      nlinarith [norm_nonneg z]
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
    refine ⟨z.arg, Complex.abs_arg_le_pi z, ?_, ?_⟩
    · rw [Complex.cos_arg hz0, hn, div_one]
    · rw [Complex.sin_arg, hn, div_one]
  obtain ⟨θ₀, h0, c0, s0⟩ := angle_of v₀
  obtain ⟨θ₁, h1, c1, s1⟩ := angle_of v₁
  have unit (θ : ℝ) : ‖(WithLp.toLp 2 ![Real.cos θ, Real.sin θ] : Amb 2)‖ = 1 := by
    have h : ‖(WithLp.toLp 2 ![Real.cos θ, Real.sin θ] : Amb 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos θ, Real.sin θ] : Amb 2)]
  set c : ℝ → ℝ := fun t => θ₀ + t * (θ₁ - θ₀) with hc
  refine ⟨fun t => ⟨WithLp.toLp 2 ![Real.cos (c t), Real.sin (c t)], by simpa using unit (c t)⟩,
    ?_, ?_, fun t u => ?_⟩
  · refine Subtype.ext ?_
    ext i
    fin_cases i <;> simp [hc, c0, s0]
  · refine Subtype.ext ?_
    ext i
    fin_cases i <;> simp [hc, c1, s1]
  · have hd : |c t - c u| ≤ 7 * |t - u| := by
      have e : c t - c u = (t - u) * (θ₁ - θ₀) := by simp only [hc]; ring
      rw [e, abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      refine (abs_sub _ _).trans ?_
      linarith [Real.pi_lt_d2]
    have hco := Real.abs_cos_sub_cos_le (c t) (c u)
    have hsi := Real.abs_sin_sub_sin_le (c t) (c u)
    have hn : ‖(WithLp.toLp 2 ![Real.cos (c t), Real.sin (c t)] : Amb 2) -
        WithLp.toLp 2 ![Real.cos (c u), Real.sin (c u)]‖ ≤
        |Real.cos (c t) - Real.cos (c u)| + |Real.sin (c t) - Real.sin (c u)| := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs]
      nlinarith [mul_nonneg (abs_nonneg (Real.cos (c t) - Real.cos (c u)))
        (abs_nonneg (Real.sin (c t) - Real.sin (c u)))]
    linarith

/-! ### Shortest rotations of unit vectors, also at opposite ones -/

theorem shortestRotation_unit {n : ℕ} (a b : Sph n) :
    (∀ v, ‖Bg.shortestRotation (a : Amb n) b v‖ = ‖v‖) ∧
      Bg.shortestRotation (a : Amb n) b a = (b : Amb n) := by
  have ha : ‖(a : Amb n)‖ = 1 := norm_eq_of_mem_sphere a
  have hb : ‖(b : Amb n)‖ = 1 := norm_eq_of_mem_sphere b
  by_cases h : -1 < inner ℝ (a : Amb n) (b : Amb n)
  · have h' := Bg.ShortestRotation.proof n a b h
    exact ⟨h'.1, h'.2.1⟩
  · have hle : -1 ≤ inner ℝ (a : Amb n) (b : Amb n) := by
      have := (abs_le.mp (abs_real_inner_le_norm (a : Amb n) (b : Amb n))).1
      rwa [ha, hb, mul_one] at this
    have he : inner ℝ (a : Amb n) (b : Amb n) = -1 := le_antisymm (not_lt.mp h) hle
    have hab : (b : Amb n) = -(a : Amb n) := by
      have h0 : ‖(a : Amb n) + (b : Amb n)‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, ha, hb, he]
        norm_num
      have := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h0)
      exact (neg_eq_of_add_eq_zero_right this).symm
    have hf (v : Amb n) : Bg.shortestRotation (a : Amb n) b v =
        v - (2 * inner ℝ (a : Amb n) v) • (a : Amb n) := by
      simp only [Bg.shortestRotation, add_apply, sub_apply, ContinuousLinearMap.id_apply,
        smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        hab, add_neg_cancel, inner_zero_left, smul_zero, sub_zero, smul_neg, smul_smul]
      rw [← sub_eq_add_neg]
    refine ⟨fun v => ?_, ?_⟩
    · have hsq : ‖Bg.shortestRotation (a : Amb n) b v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [hf, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, ha,
          Real.norm_eq_abs, sq_abs, real_inner_comm]
        ring
      nlinarith [norm_nonneg (Bg.shortestRotation (a : Amb n) b v), norm_nonneg v]
    · rw [hf, real_inner_self_eq_norm_sq, ha, hab]
      norm_num [two_smul]

/-! ### Angles and normalised segments -/

theorem angle_le_two_norm_sub {n : ℕ} (x y : Amb n) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    InnerProductGeometry.angle x y ≤ 2 * ‖x - y‖ := by
  set θ := InnerProductGeometry.angle x y with hθ
  have h0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg _ _
  have h1 : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
  have hc : Real.cos θ = inner ℝ x y := by
    rw [hθ, InnerProductGeometry.cos_angle, hx, hy, mul_one, div_one]
  have hsq : ‖x - y‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [norm_sub_sq_real, hx, hy, ← hc, mul_pow, Real.sin_sq_eq_half_sub]
    rw [mul_div_cancel₀ θ two_ne_zero]
    ring
  have hs : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have he : ‖x - y‖ = 2 * Real.sin (θ / 2) :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hj := Real.mul_le_sin (x := θ / 2) (by linarith) (by linarith)
  have hp : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
    rw [div_le_div_iff₀ two_pos Real.pi_pos]
    linarith [Real.pi_lt_four]
  have := mul_le_mul_of_nonneg_right hp (show 0 ≤ θ / 2 by linarith)
  linarith

/-- The segment between two vectors. -/
@[expose] def lineAt {n : ℕ} (p q : Amb n) (t : ℝ) : Amb n := (1 - t) • p + t • q

theorem lineAt_sub {n : ℕ} (p q : Amb n) (t u : ℝ) :
    lineAt p q t - lineAt p q u = (t - u) • (q - p) := by
  unfold lineAt
  module

theorem norm_lineAt_le {n : ℕ} {p q : Amb n} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖lineAt p q t‖ ≤ 1 := by
  have h0 := ht.1
  have h1 := ht.2
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, norm_smul, hp, hq, Real.norm_of_nonneg h0,
    Real.norm_of_nonneg (by linarith)]
  ring

theorem norm_lineAt_sq {n : ℕ} {p q : Amb n} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (t : ℝ) :
    ‖lineAt p q t‖ ^ 2 = 1 - t * (1 - t) * ‖p - q‖ ^ 2 := by
  unfold lineAt
  rw [norm_add_sq_real, norm_sub_sq_real p q, norm_smul, norm_smul, hp, hq,
    real_inner_smul_left, real_inner_smul_right, mul_one, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]
  ring

theorem half_le_norm_lineAt {n : ℕ} {p q : Amb n} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : ‖p - q‖ ≤ 1) (t : ℝ) : 1 / 2 ≤ ‖lineAt p q t‖ := by
  have h := norm_lineAt_sq hp hq t
  have h1 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have h2 : ‖p - q‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hpq
  have h3 : t * (1 - t) * ‖p - q‖ ^ 2 ≤ 1 / 4 * 1 :=
    mul_le_mul h1 h2 (sq_nonneg _) (by norm_num)
  nlinarith [norm_nonneg (lineAt p q t)]

theorem norm_hat_sub_self {n : ℕ} {z : Amb n} (hz : z ≠ 0) (h1 : ‖z‖ ≤ 1) :
    ‖hat z - z‖ = 1 - ‖z‖ := by
  have h0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have e : hat z - z = (‖z‖⁻¹ - 1) • z := by
    unfold hat
    module
  have h : 0 ≤ ‖z‖⁻¹ - 1 := by
    have := (one_le_inv₀ h0).mpr h1
    linarith
  rw [e, norm_smul, Real.norm_of_nonneg h, sub_mul, one_mul, inv_mul_cancel₀ h0.ne']

theorem norm_hat {n : ℕ} {z : Amb n} (hz : z ≠ 0) : ‖hat z‖ = 1 := by
  unfold hat
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

theorem hat_of_unit {n : ℕ} {z : Amb n} (hz : ‖z‖ = 1) : hat z = z := by
  unfold hat
  rw [hz, inv_one, one_smul]

theorem norm_hat_lineAt_sub {n : ℕ} {p q : Amb n} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : ‖p - q‖ ≤ 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖hat (lineAt p q t) - lineAt p q t‖ ≤ ‖p - q‖ ^ 2 := by
  have h2 := half_le_norm_lineAt hp hq hpq t
  have h1 := norm_lineAt_le hp hq ht
  have h0 : lineAt p q t ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [norm_hat_sub_self h0 h1]
  have h := norm_lineAt_sq hp hq t
  obtain ⟨a, b⟩ := ht
  have h3 : t * (1 - t) ≤ 1 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖p - q‖)
  nlinarith [norm_nonneg (lineAt p q t)]

/-- The derivative of the normalised segment. -/
theorem hasDerivAt_hat_lineAt {n : ℕ} {p q : Amb n} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : ‖p - q‖ ≤ 1) (t : ℝ) :
    ∃ d : Amb n, HasDerivAt (fun u => hat (lineAt p q u)) d t ∧ ‖d‖ ≤ 4 * ‖p - q‖ := by
  have h2 := half_le_norm_lineAt hp hq hpq t
  set z := lineAt p q t with hz
  set h := q - p with hh
  have hz0 : 0 < ‖z‖ := by linarith
  have hd : HasDerivAt (lineAt p q) h t := by
    have e : lineAt p q = fun u => p + u • h := by
      funext u
      simp only [lineAt, hh]
      module
    rw [e]
    simpa using ((hasDerivAt_id t).smul_const h).const_add p
  have hsq := hd.norm_sq
  rw [← hz] at hsq
  have hn : HasDerivAt (fun u => ‖lineAt p q u‖) (inner ℝ z h / ‖z‖) t := by
    have := hsq.sqrt (by rw [← hz]; positivity)
    simp only [Real.sqrt_sq (norm_nonneg _)] at this
    rw [← hz] at this
    have e : 2 * inner ℝ z h / (2 * ‖z‖) = inner ℝ z h / ‖z‖ := by field_simp
    rwa [e] at this
  have hinv := hn.inv (by rw [← hz]; exact hz0.ne')
  have hall := hinv.smul hd
  rw [← hz] at hall
  refine ⟨_, hall, ?_⟩
  have hhn : ‖h‖ = ‖p - q‖ := by rw [hh, norm_sub_rev]
  have hi : ‖z‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hz0 two_pos]
    linarith
  have t1 : ‖(‖z‖⁻¹) • h‖ ≤ 2 * ‖h‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)
  have t2 : ‖(-(inner ℝ z h / ‖z‖) / ‖z‖ ^ 2) • z‖ ≤ 2 * ‖h‖ := by
    have hin : |inner ℝ z h| ≤ ‖z‖ * ‖h‖ := abs_real_inner_le_norm _ _
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_div, abs_norm,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖z‖ ^ 2)]
    have e : |inner ℝ z h| / ‖z‖ / ‖z‖ ^ 2 * ‖z‖ = |inner ℝ z h| / ‖z‖ ^ 2 := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    refine hin.trans ?_
    have := mul_le_mul_of_nonneg_left (show 1 ≤ 2 * ‖z‖ by linarith)
      (show 0 ≤ ‖z‖ * ‖h‖ by positivity)
    nlinarith
  refine (norm_add_le _ _).trans ?_
  rw [← hhn]
  simp only [Pi.inv_apply] at t1 t2 ⊢
  linarith

theorem norm_hat_lineAt_sub_hat {n : ℕ} {p q : Amb n} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : ‖p - q‖ ≤ 1) {t u : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ‖hat (lineAt p q t) - hat (lineAt p q u)‖ ≤ 4 * ‖p - q‖ * |t - u| := by
  choose d hd hb using hasDerivAt_hat_lineAt hp hq hpq
  have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => hat (lineAt p q s)) (f' := d) (C := 4 * ‖p - q‖)
    (fun s _ => (hd s).hasDerivWithinAt) (fun s _ => hb s) hu ht
  rwa [Real.norm_eq_abs] at this

end

end SigmaModel.DelChildInsertionPath
