module

public import SigmaModel.Proofs.Bg.Forms.HaarAverage.Orbit
public import SigmaModel.Proofs.Bg.Sphere.Group.Haar
public import SigmaModel.Proofs.Bg.Sphere.Group.Uniform
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Small random rotations with slow paths, for `GapTerminalPathLaw` (P2:L6211–6215)

A Haar rotation is joined to the identity, near the identity, by the Cayley path
`(1 - tA)(1 + tA)⁻¹`. At time one the rotation itself is reached, so that the map of spins is
an isometry there. This property is not part of `GapSmallRotation.Stmt`, and the middle arc of
the path law needs it.
-/

public section

open MeasureTheory Matrix

namespace SigmaModel.GapTerminalPathLaw

open Bg.HaarAverage

variable {n : ℕ}

/-- An operator bounded below on a finite dimensional space is invertible. -/
private theorem isUnit_of_bound {T : Amb n →L[ℝ] Amb n} (h : ∀ v, ‖v‖ ≤ ‖T v‖) : IsUnit T := by
  have hinj : Function.Injective T.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h0 : T v = 0 := hv
    have := h v
    rw [h0, norm_zero] at this
    exact norm_le_zero_iff.1 this
  let e := LinearEquiv.ofInjectiveEndo T.toLinearMap hinj
  refine ⟨⟨T, e.symm.toLinearMap.toContinuousLinearMap, ?_, ?_⟩, rfl⟩
  · ext1 v
    exact e.apply_symm_apply v
  · ext1 v
    exact e.symm_apply_apply v

private theorem inverse_apply {T : Amb n →L[ℝ] Amb n} (h : IsUnit T) (v : Amb n) :
    T (Ring.inverse T v) = v := by
  have := Ring.mul_inverse_cancel T h
  exact congrArg (fun S : Amb n →L[ℝ] Amb n => S v) this

private theorem apply_inverse {T : Amb n →L[ℝ] Amb n} (h : IsUnit T) (v : Amb n) :
    Ring.inverse T (T v) = v := by
  have := Ring.inverse_mul_cancel T h
  exact congrArg (fun S : Amb n →L[ℝ] Amb n => S v) this

section Cayley

variable {G : Amb n →L[ℝ] Amb n} {δ : ℝ}

/-- The Cayley transform `(1 - G)(1 + G)⁻¹`. -/
private noncomputable def gen (G : Amb n →L[ℝ] Amb n) : Amb n →L[ℝ] Amb n :=
  (1 - G) * Ring.inverse (1 + G)

/-- The Cayley path `(1 - tA)(1 + tA)⁻¹`. -/
private noncomputable def curve (G : Amb n →L[ℝ] Amb n) (t : ℝ) (q : Amb n) : Amb n :=
  (2 : ℝ) • Ring.inverse (1 + t • gen G) q - q

private theorem norm_sub_apply (hn : ‖G - 1‖ ≤ δ) (w : Amb n) : ‖w - G w‖ ≤ δ * ‖w‖ := by
  rw [norm_sub_rev]
  exact ((G - 1).le_opNorm w).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg w))

private theorem norm_le_add (hn : ‖G - 1‖ ≤ δ) (hδ : δ ≤ 1 / 2)
    (w : Amb n) : ‖w‖ ≤ ‖w + G w‖ := by
  have h1 := norm_sub_apply hn w
  have h2 : ‖(2 : ℝ) • w‖ ≤ ‖w + G w‖ + ‖w - G w‖ := by
    have : (2 : ℝ) • w = (w + G w) + (w - G w) := by rw [two_smul]; abel
    rw [this]
    exact norm_add_le _ _
  rw [norm_smul, Real.norm_two] at h2
  nlinarith [norm_nonneg w]

private theorem isUnit_one_add (hn : ‖G - 1‖ ≤ δ) (hδ : δ ≤ 1 / 2) :
    IsUnit (1 + G) :=
  isUnit_of_bound fun w => norm_le_add hn hδ w

private theorem gen_apply (hn : ‖G - 1‖ ≤ δ) (hδ : δ ≤ 1 / 2)
    (w : Amb n) : gen G (w + G w) = w - G w := by
  change (1 - G) (Ring.inverse (1 + G) ((1 + G) w)) = w - G w
  rw [apply_inverse (isUnit_one_add hn hδ)]
  rfl

private theorem surj (hn : ‖G - 1‖ ≤ δ) (hδ : δ ≤ 1 / 2)
    (v : Amb n) : ∃ w, v = w + G w :=
  ⟨Ring.inverse (1 + G) v, (inverse_apply (isUnit_one_add hn hδ) v).symm⟩

private theorem inner_gen (hG : ∀ v, ‖G v‖ = ‖v‖) (hn : ‖G - 1‖ ≤ δ) (hδ : δ ≤ 1 / 2)
    (v : Amb n) : inner ℝ v (gen G v) = (0 : ℝ) := by
  obtain ⟨w, rfl⟩ := surj hn hδ v
  rw [gen_apply hn hδ, inner_add_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hG, real_inner_comm w (G w)]
  ring

private theorem norm_gen (hn : ‖G - 1‖ ≤ δ) (hδ : δ ≤ 1 / 2)
    (hδ0 : 0 ≤ δ) (v : Amb n) : ‖gen G v‖ ≤ δ * ‖v‖ := by
  obtain ⟨w, rfl⟩ := surj hn hδ v
  rw [gen_apply hn hδ]
  exact (norm_sub_apply hn w).trans (mul_le_mul_of_nonneg_left (norm_le_add hn hδ w) hδ0)

private theorem norm_add_skew (hG : ∀ v, ‖G v‖ = ‖v‖) (hn : ‖G - 1‖ ≤ δ) (hδ : δ ≤ 1 / 2)
    (t : ℝ) (v : Amb n) :
    ‖v + t • gen G v‖ ^ 2 = ‖v‖ ^ 2 + ‖t • gen G v‖ ^ 2 ∧
      ‖v - t • gen G v‖ = ‖v + t • gen G v‖ := by
  have h0 : inner ℝ v (t • gen G v) = (0 : ℝ) := by
    rw [real_inner_smul_right, inner_gen hG hn hδ, mul_zero]
  have h1 : ‖v + t • gen G v‖ ^ 2 = ‖v‖ ^ 2 + ‖t • gen G v‖ ^ 2 := by
    rw [norm_add_sq_real, h0]; ring
  have h2 : ‖v - t • gen G v‖ ^ 2 = ‖v‖ ^ 2 + ‖t • gen G v‖ ^ 2 := by
    rw [norm_sub_sq_real, h0]; ring
  exact ⟨h1, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (h2.trans h1.symm)⟩

private theorem norm_le_skew (hG : ∀ v, ‖G v‖ = ‖v‖) (hn : ‖G - 1‖ ≤ δ) (hδ : δ ≤ 1 / 2)
    (t : ℝ) (v : Amb n) : ‖v‖ ≤ ‖(1 + t • gen G) v‖ := by
  change ‖v‖ ≤ ‖v + t • gen G v‖
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [(norm_add_skew hG hn hδ t v).1]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem isUnit_skew (hG : ∀ v, ‖G v‖ = ‖v‖) (hn : ‖G - 1‖ ≤ δ) (hδ : δ ≤ 1 / 2)
    (t : ℝ) : IsUnit (1 + t • gen G) :=
  isUnit_of_bound (norm_le_skew hG hn hδ t)

private theorem norm_curve (hG : ∀ v, ‖G v‖ = ‖v‖) (hn : ‖G - 1‖ ≤ δ) (hδ : δ ≤ 1 / 2)
    (t : ℝ) (q : Amb n) : ‖curve G t q‖ = ‖q‖ := by
  set u := Ring.inverse (1 + t • gen G) q with hu
  have hq : u + t • gen G u = q := inverse_apply (isUnit_skew hG hn hδ t) q
  have hc : curve G t q = u - t • gen G u := by
    unfold curve
    rw [← hu]
    conv_lhs => arg 2; rw [← hq]
    rw [two_smul]
    abel
  rw [hc, (norm_add_skew hG hn hδ t u).2, hq]

private theorem curve_zero (q : Amb n) : curve G 0 q = q := by
  unfold curve
  rw [zero_smul ℝ (gen G), add_zero, Ring.inverse_one]
  change (2 : ℝ) • q - q = q
  rw [two_smul, add_sub_cancel_right]

private theorem curve_one (hG : ∀ v, ‖G v‖ = ‖v‖) (hn : ‖G - 1‖ ≤ δ) (hδ : δ ≤ 1 / 2)
    (q : Amb n) : curve G 1 q = G q := by
  have h : (1 + (1 : ℝ) • gen G) ((2 : ℝ)⁻¹ • (q + G q)) = q := by
    rw [one_smul, map_smul]
    change (2 : ℝ)⁻¹ • ((q + G q) + gen G (q + G q)) = q
    rw [gen_apply hn hδ, add_add_sub_cancel, ← two_smul ℝ q, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  have h' : Ring.inverse (1 + (1 : ℝ) • gen G) q = (2 : ℝ)⁻¹ • (q + G q) := by
    conv_lhs => arg 2; rw [← h]
    exact apply_inverse (isUnit_skew hG hn hδ 1) _
  unfold curve
  rw [h', smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, add_sub_cancel_left]

private theorem norm_curve_sub (hG : ∀ v, ‖G v‖ = ‖v‖) (hn : ‖G - 1‖ ≤ δ) (hδ : δ ≤ 1 / 2)
    (hδ0 : 0 ≤ δ) (s t : ℝ) (q : Amb n) :
    ‖curve G s q - curve G t q‖ ≤ 2 * δ * ‖q‖ * |s - t| := by
  set u := Ring.inverse (1 + s • gen G) q with hu
  set v := Ring.inverse (1 + t • gen G) q with hv
  have hu' : u + s • gen G u = q := inverse_apply (isUnit_skew hG hn hδ s) q
  have hv' : v + t • gen G v = q := inverse_apply (isUnit_skew hG hn hδ t) q
  have hvq : ‖v‖ ≤ ‖q‖ := by
    have := norm_le_skew hG hn hδ t v
    exact this.trans_eq (congrArg norm hv')
  have hd : (1 + s • gen G) (u - v) = (t - s) • gen G v := by
    have hsv : (1 + s • gen G) v = v + s • gen G v := rfl
    have hsu : (1 + s • gen G) u = u + s • gen G u := rfl
    rw [map_sub, hsu, hsv, hu']
    conv_lhs => arg 1; rw [← hv']
    rw [sub_smul]
    abel
  have huv : ‖u - v‖ ≤ |s - t| * (δ * ‖q‖) := by
    refine (norm_le_skew hG hn hδ s (u - v)).trans ?_
    rw [hd, norm_smul, Real.norm_eq_abs, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left
      ((norm_gen hn hδ hδ0 v).trans (mul_le_mul_of_nonneg_left hvq hδ0)) (abs_nonneg _)
  have hc : curve G s q - curve G t q = (2 : ℝ) • (u - v) := by
    unfold curve
    rw [← hu, ← hv, smul_sub]
    abel
  rw [hc, norm_smul, Real.norm_two]
  calc 2 * ‖u - v‖ ≤ 2 * (|s - t| * (δ * ‖q‖)) := by linarith
    _ = _ := by ring

end Cayley

/-- The operator of a rotation. -/
private noncomputable def rotOp (g : Rotation n) : Amb n →L[ℝ] Amb n :=
  Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) g.1

private theorem rotOp_apply (g : Rotation n) (q : Sph n) :
    rotOp g (q : Amb n) = (rotate g q : Amb n) := by
  rw [rotate_val, rotOp, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  rfl

private theorem norm_rotOp (g : Rotation n) (v : Amb n) : ‖rotOp g v‖ = ‖v‖ := by
  have hu : g.1 ∈ unitary (Matrix (Fin n) (Fin n) ℝ) :=
    (Matrix.mem_specialUnitaryGroup_iff.1 g.2).1
  exact Unitary.norm_map
    ⟨rotOp g, Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) hu⟩ v

private theorem continuous_rotOp : Continuous (rotOp (n := n)) := by
  have h : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ =>
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M) :=
    LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap
  exact h.comp continuous_subtype_val

private theorem measurable_inverse :
    Measurable (Ring.inverse : (Amb n →L[ℝ] Amb n) → (Amb n →L[ℝ] Amb n)) := by
  classical
  have h : (Ring.inverse : (Amb n →L[ℝ] Amb n) → _) =
      Set.piecewise {T | IsUnit T} Ring.inverse (fun _ => 0) := by
    funext T
    by_cases hT : IsUnit T
    · rw [Set.piecewise_eq_of_mem _ _ _ (show T ∈ {T | IsUnit T} from hT)]
    · rw [Set.piecewise_eq_of_notMem _ _ _ (show T ∉ {T | IsUnit T} from hT),
        Ring.inverse_non_unit T hT]
  rw [h]
  refine ContinuousOn.measurable_piecewise (fun T hT => ?_) continuousOn_const
    Units.isOpen.measurableSet
  obtain ⟨u, rfl⟩ := hT
  exact (NormedRing.inverse_continuousAt u).continuousWithinAt

private theorem measurable_curve {α : Type*} [MeasurableSpace α] {G : α → Amb n →L[ℝ] Amb n}
    {t : α → ℝ} {q : α → Amb n} (hG : Measurable G) (ht : Measurable t) (hq : Measurable q) :
    Measurable (fun a => curve (G a) (t a) (q a)) := by
  have hmul : Continuous (fun z : (Amb n →L[ℝ] Amb n) × (Amb n →L[ℝ] Amb n) =>
      z.1.comp z.2) := continuous_fst.clm_comp continuous_snd
  have hinv : Measurable (fun a => Ring.inverse (1 + G a)) :=
    measurable_inverse.comp (hG.const_add 1)
  have hgen : Measurable (fun a => gen (G a)) :=
    hmul.measurable2 (hG.const_sub 1) hinv
  have hi : Measurable (fun a => Ring.inverse (1 + t a • gen (G a))) :=
    measurable_inverse.comp ((ht.smul hgen).const_add 1)
  have happ : Measurable (fun a => Ring.inverse (1 + t a • gen (G a)) (q a)) :=
    (continuous_fst.clm_apply continuous_snd :
      Continuous (fun z : (Amb n →L[ℝ] Amb n) × Amb n => z.1 z.2)).measurable2 hi hq
  exact (happ.const_smul (2 : ℝ)).sub hq

/-- Small random rotations of one spin: uniform orbits at time one, a slow path from the
identity on a set of positive probability, and at time one an isometry of the sphere.
P2:L6211–6215. -/
theorem exists_small_rotation (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    ∃ (O : Type) (_ : MeasurableSpace O) (η : Measure O) (_ : IsProbabilityMeasure η)
      (act : ℝ × (O × Sph n) → Sph n) (B : Set O),
      Measurable act ∧ MeasurableSet B ∧ η B ≠ 0 ∧
      (∀ o q, act (0, (o, q)) = q) ∧
      (∀ q, η.map (fun o => act (1, (o, q))) = sphUnif n) ∧
      (∀ o q q', dist (act (1, (o, q))) (act (1, (o, q'))) = dist q q') ∧
      ∀ o ∈ B, (∀ t ∈ Set.Icc (0 : ℝ) 1,
          MeasurePreserving (fun q => act (t, (o, q))) (sphUnif n) (sphUnif n)) ∧
        ∀ q, LipschitzOnWith ε.toNNReal (fun t => act (t, (o, q))) (Set.Icc 0 1) := by
  classical
  let : MeasurableSpace (Rotation n) := borel (Rotation n)
  have : BorelSpace (Rotation n) := ⟨rfl⟩
  obtain ⟨μ, hprob, hhaar, hright, -⟩ := Bg.RotationGroup.proof n
  set δ := min (ε / 2) (1 / 2) with hδdef
  have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ : δ ≤ 1 / 2 := min_le_right _ _
  have h2δ : 2 * δ ≤ ε := by
    have : δ ≤ ε / 2 := min_le_left _ _
    linarith
  set B : Set (Rotation n) := {g | ‖rotOp g - 1‖ < δ} with hBdef
  have hBo : IsOpen B :=
    isOpen_lt (continuous_rotOp.sub continuous_const).norm continuous_const
  have h1B : (1 : Rotation n) ∈ B := by
    have h : rotOp (1 : Rotation n) = 1 := map_one (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
    rw [hBdef, Set.mem_ofPred_eq, h, sub_self, norm_zero]
    exact hδ0
  let V : ℝ × (Rotation n × Sph n) → Amb n := fun p =>
    if p.2.1 ∈ B then curve (rotOp p.2.1) p.1 p.2.2
    else if p.1 = 0 then p.2.2 else rotOp p.2.1 p.2.2
  have hV : ∀ p, V p ∈ Metric.sphere (0 : Amb n) 1 := by
    intro p
    rw [mem_sphere_zero_iff_norm]
    change ‖if p.2.1 ∈ B then _ else _‖ = 1
    split_ifs with h h0
    · rw [norm_curve (norm_rotOp p.2.1) (le_of_lt h) hδ, norm_eq_of_mem_sphere]
    · rw [norm_eq_of_mem_sphere]
    · rw [norm_rotOp, norm_eq_of_mem_sphere]
  have hVm : Measurable V := by
    have hG : Measurable (fun p : ℝ × (Rotation n × Sph n) => rotOp p.2.1) :=
      continuous_rotOp.measurable.comp (measurable_fst.comp measurable_snd)
    have hq : Measurable (fun p : ℝ × (Rotation n × Sph n) => (p.2.2 : Amb n)) :=
      continuous_subtype_val.measurable.comp (measurable_snd.comp measurable_snd)
    refine Measurable.ite ?_ (measurable_curve hG measurable_fst hq) (Measurable.ite ?_ hq ?_)
    · exact (measurable_fst.comp measurable_snd) hBo.measurableSet
    · exact measurable_fst (measurableSet_singleton 0)
    · have happ : Continuous (fun z : (Amb n →L[ℝ] Amb n) × Amb n => z.1 z.2) :=
        continuous_fst.clm_apply continuous_snd
      exact happ.measurable.comp (hG.prodMk hq)
  let act : ℝ × (Rotation n × Sph n) → Sph n := fun p => ⟨V p, hV p⟩
  have hone : ∀ (g : Rotation n) (q : Sph n), act (1, (g, q)) = rotate g q := by
    intro g q
    refine Subtype.ext ?_
    change (if g ∈ B then curve (rotOp g) 1 q else if (1 : ℝ) = 0 then (q : Amb n)
      else rotOp g q) = _
    split_ifs with h h0
    · rw [curve_one (norm_rotOp g) (le_of_lt h) hδ, rotOp_apply]
    · exact absurd h0 one_ne_zero
    · rw [rotOp_apply]
  refine ⟨Rotation n, inferInstance, μ, hprob, act, B, hVm.subtype_mk, hBo.measurableSet,
    hBo.measure_ne_zero μ ⟨1, h1B⟩, ?_, ?_, ?_, ?_⟩
  · intro g q
    refine Subtype.ext ?_
    change (if g ∈ B then curve (rotOp g) 0 q else if (0 : ℝ) = 0 then (q : Amb n)
      else rotOp g q) = _
    split_ifs with h h0
    · exact curve_zero _
    · rfl
    · exact absurd rfl h0
  · intro q
    simp only [hone]
    exact (orbit_measurePreserving hn μ q).map_eq
  · intro g q q'
    rw [hone, hone, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, ← rotOp_apply,
      ← rotOp_apply, ← map_sub, norm_rotOp]
  · intro g hg
    have hn' : ‖rotOp g - 1‖ ≤ δ := le_of_lt hg
    have hval : ∀ (t : ℝ) (q : Sph n), (act (t, (g, q)) : Amb n) = curve (rotOp g) t q :=
      fun t q => ite_eq_left hg
    refine ⟨fun t _ => ?_, fun q => ?_⟩
    · let L : Amb n →ₗ[ℝ] Amb n :=
        (2 : ℝ) • (Ring.inverse (1 + t • gen (rotOp g))).toLinearMap - LinearMap.id
      have hL : ∀ v, ‖L v‖ = ‖v‖ := fun v => norm_curve (norm_rotOp g) hn' hδ t v
      let f : Amb n →ₗᵢ[ℝ] Amb n := ⟨L, hL⟩
      have h : (fun q => act (t, (g, q))) = rotSpin (f.toLinearIsometryEquiv rfl) := by
        funext q
        exact Subtype.ext (hval t q)
      rw [h]
      exact ⟨by
        refine Measurable.subtype_mk ?_
        exact (f.continuous.comp continuous_subtype_val).measurable,
        Bg.SphereUniform.proof n _ |>.map_eq⟩
    · refine LipschitzOnWith.of_dist_le_mul fun s _ t _ => ?_
      rw [Subtype.dist_eq, dist_eq_norm, hval, hval, Real.coe_toNNReal _ hε.le, Real.dist_eq]
      refine (norm_curve_sub (norm_rotOp g) hn' hδ hδ0.le s t _).trans ?_
      rw [norm_eq_of_mem_sphere q, mul_one]
      exact mul_le_mul_of_nonneg_right h2δ (abs_nonneg _)

end SigmaModel.GapTerminalPathLaw
