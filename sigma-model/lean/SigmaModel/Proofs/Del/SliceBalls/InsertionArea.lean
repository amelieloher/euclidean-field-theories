module

public import SigmaModel.Proofs.Del.SliceBalls.BallArea
public import SigmaModel.Proofs.Del.SliceBalls.ProfileGeometry
import SigmaModel.Proofs.Del.SliceBalls.AnchoredProduct
import SigmaModel.Proofs.Bg.Sphere.Polar.Caps
import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation

/-! Product area and phase mass for the jump in `DelSliceBalls`, P2:L3939–3942. -/

public section

namespace SigmaModel.DelSliceBalls

open Compact Del MeasureTheory Metric Set Bg
open scoped ENNReal

noncomputable section

variable {R : ℕ} [NeZero R]

theorem measurable_frameVector {frame : Sph 3 → Sph 3} (hf : Measurable frame) :
    Measurable (fun z : Sph 3 × Sph 2 => frameVector frame z.1 z.2) := by
  have hb : Measurable (fun z : Sph 3 × Sph 2 => (z.1 : Amb 3)) :=
    measurable_subtype_coe.comp measurable_fst
  have ha : Measurable (fun z : Sph 3 × Sph 2 => (frame z.1 : Amb 3)) :=
    measurable_subtype_coe.comp (hf.comp measurable_fst)
  have hc := continuous_cross.measurable.comp (hb.prodMk ha)
  have hv (j : Fin 2) : Measurable fun z : Sph 3 × Sph 2 => z.2.val j :=
    (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) j).comp
      (continuous_subtype_val : Continuous (Subtype.val : Sph 2 → Amb 2))).measurable).comp
        measurable_snd
  exact ((hv 0).smul ha).add ((hv 1).smul hc)

omit [NeZero R] in
theorem measurable_insert {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) {D s : ℝ}
    (hD : 1 ≤ D) (hs : 0 < s) {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame)
    (p base : Site R R) (sign : Fin 2) :
    Measurable fun z : Spins R 3 × Sph 2 => insertionMap ψ (D*s) s frame p base z.2 sign z.1 := by
  apply Measurable.of_eval
  intro x
  apply Measurable.subtype_mk
  have hb : Measurable (fun z : Spins R 3 × Sph 2 => z.1 base) :=
    (measurable_pi_apply base).comp measurable_fst
  have hq : Measurable (fun z : Spins R 3 × Sph 2 => (z.1 x : Amb 3)) :=
    measurable_subtype_coe.comp ((measurable_pi_apply x).comp measurable_fst)
  have hb' : Measurable (fun z : Spins R 3 × Sph 2 => (z.1 base : Amb 3)) :=
    measurable_subtype_coe.comp hb
  have ha := (measurable_frameVector hf.1).comp (hb.prodMk measurable_snd)
  have hc := continuous_cross.measurable.comp (hb'.prodMk ha)
  let w := insertionProfile ψ (D*s) s (ContinuousLinearEquiv.refl ℝ E2) (faceOffset p x)
  have hw : Measurable (fun z : Spins R 3 × Sph 2 =>
      profileAt ψ (D*s) s frame (z.1 base) z.2 sign (faceOffset p x)) := by
    change Measurable (fun z : Spins R 3 × Sph 2 =>
      w 0 • frameVector frame (z.1 base) z.2 +
        ((if sign = 0 then (1 : ℝ) else -1) * w 1) •
          cross (z.1 base) (frameVector frame (z.1 base) z.2) + w 2 • (z.1 base : Amb 3))
    exact ((ha.const_smul (w 0)).add (hc.const_smul
      ((if sign = 0 then (1 : ℝ) else -1) * w 1))).add (hb'.const_smul (w 2))
  change Measurable (fun z : Spins R 3 × Sph 2 =>
    (insertionMap ψ (D*s) s frame p base z.2 sign z.1 x : Amb 3))
  simp only [insertionMap_value hψ hD hs hf, Bg.Shortest.rotation_apply]
  have hsum := hb'.add hw
  have innerM {f g : Spins R 3 × Sph 2 → Amb 3} (hf' : Measurable f) (hg' : Measurable g) :
      Measurable (fun z => inner ℝ (f z) (g z)) := continuous_inner.measurable.comp (hf'.prodMk hg')
  exact (hq.sub ((((innerM hb' hw).const_add 1).inv.mul (innerM hsum hq)).smul hsum)).add
    (((innerM hb' hq).const_mul (2 : ℝ)).smul hw)

omit [NeZero R] in
private theorem measurable_insert_fixed {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) {D s : ℝ}
    (hD : 1 ≤ D) (hs : 0 < s) {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame)
    (p base : Site R R) (v : Sph 2) (sign : Fin 2) :
    Measurable (insertionMap ψ (D*s) s frame p base v sign) := by
  have hm : Measurable (fun q : Spins R 3 => (q, v)) :=
    measurable_id.prodMk measurable_const
  have ht := (measurable_insert hψ hD hs hf p base sign).comp hm
  exact ht

private theorem baseSite_mem_testSquare {D s : ℝ} (hD : 1 ≤ D) (hs : 1 ≤ s)
    (hR : 100000 * (D*s+1) < R) (p : Site R R) : baseSite D s p ∈ testSquare D s p := by
  have hDs : 1 ≤ D*s := one_le_mul_of_one_le_of_one_le hD hs
  set m : ℕ := Nat.ceil (7 * D * s / 2) with hm
  have hmu : (m : ℝ) ≤ 7 * D * s / 2 + 1 := (Nat.ceil_lt_add_one (by nlinarith)).le
  have h2m : m ≤ R / 2 := by
    rw [Nat.le_div_iff_mul_le two_pos]
    have h : ((m * 2 : ℕ) : ℝ) ≤ R := by push_cast; nlinarith
    exact_mod_cast h
  have he₀ : (baseSite D s p).1 - p.1 = (m : ZMod R) := by simp [baseSite, hm]
  have he₁ : (baseSite D s p).2 - p.2 = 0 := by simp [baseSite]
  have h₁ : 20 * D * s ≤ (Nat.ceil (20 * D * s) : ℝ) := Nat.le_ceil _
  simp only [testSquare, Finset.mem_filter, Finset.mem_univ, true_and]
  intro i
  rw [faceOffset, he₀, he₁, ZMod.valMinAbs_natCast_of_le_half h2m, ZMod.valMinAbs_zero]
  fin_cases i
  · change |(m : ℝ) + 1/2| ≤ _
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  · change |(faceSite (m, 0)) 1| ≤ _
    have he : faceSite (m, 0) 1 = 1 / 2 := by norm_num [faceSite]
    rw [he, abs_of_nonneg (by positivity)]
    nlinarith

private theorem insert_map_prod {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) {D s : ℝ}
    (hD : 1 ≤ D) (hs : 1 ≤ s) (hR : 100000 * (D*s+1) < R)
    {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame) (p : Site R R) (v : Sph 2) (sign : Fin 2) :
    (productUnif (Site R R) 3).map (insertionMap ψ (D*s) s frame p
      (baseSite D s p) v sign) = productUnif (Site R R) 3 := by
  have hs₀ : 0 < s := by linarith
  let base := baseSite D s p
  let T := insertionMap ψ (D*s) s frame p base v sign
  let g (b : Sph 3) (x : Site R R) := (insertion_rotation hψ hD hs₀ hf p x b v sign).choose
  have hT : Measurable T :=
    measurable_insert_fixed hψ hD hs₀ hf p base v sign
  have hpres : ∀ b x, x ≠ base →
      MeasurePreserving (rotSpin (g b x)) (sphUnif 3) (sphUnif 3) :=
    fun b x _ => SphereUniform.proof 3 (g b x)
  have hfix (q : Spins R 3) : T q base = q base :=
    insertion_far hψ hD hs hf p base base v sign q (baseSite_far hD hs hR p)
  have hcoord (q : Spins R 3) (x : Site R R) :
      T q x = rotSpin (g (q base) x) (q x) := by
    apply Subtype.ext
    change (T q x : Amb 3) = g (q base) x (q x : Amb 3)
    rw [show (T q x : Amb 3) = shortestRotation (q base : Amb 3)
      (profileAt ψ (D*s) s frame (q base) v sign (faceOffset p x)) (q x : Amb 3)
      from insertionMap_value hψ hD hs₀ hf p base x v sign q]
    exact ((insertion_rotation hψ hD hs₀ hf p x (q base) v sign).choose_spec (q x)).symm
  have := isProbabilityMeasure_sphUnif (n := 3) (by decide)
  have hp : MeasurePreserving T (Measure.pi fun _ => sphUnif 3)
      (Measure.pi fun _ => sphUnif 3) := measurePreserving_anchored_pi (sphUnif 3) base T hT hfix
    (fun b x => rotSpin (g b x)) hpres (fun q x _ => hcoord q x)
  exact hp.map_eq

/-- The insertion at a fixed phase preserves area on the fibre. -/
theorem insert_map_area {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) {D s : ℝ}
    (hD : 1 ≤ D) (hs : 1 ≤ s) (hR : 100000 * (D*s+1) < R)
    {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame) (p : Site R R) (v : Sph 2) (sign : Fin 2)
    {P : Finset (Site R R)} (hP : testSquare D s p ⊆ P) (e : Spins R 3) :
    (area P e).map (insertionMap ψ (D*s) s frame p (baseSite D s p) v sign) = area P e := by
  have hs₀ : 0 < s := by linarith
  let base := baseSite D s p
  let T := insertionMap ψ (D*s) s frame p base v sign
  have hT : Measurable T :=
    measurable_insert_fixed hψ hD hs₀ hf p base v sign
  have harea : area P e = (productUnif (Site R R) 3).map (Del.glue P e) := by
    rw [area, ← map_read_patch P, Measure.map_map (attach_continuous P e).measurable
      (Measurable.of_eval fun x => measurable_pi_apply x.val)]
    rfl
  have hglue : Measurable (Del.glue P e) := by
    change Measurable (attach P e ∘ fun (q : Spins R 3) (x : P) => q x)
    exact (attach_continuous P e).measurable.comp (Measurable.of_eval fun x =>
      measurable_pi_apply x.val)
  have he : T ∘ Del.glue P e = Del.glue P e ∘ T := by
    funext q x
    have hx₀ : base ∈ P := hP (baseSite_mem_testSquare hD hs hR p)
    by_cases hx : x ∈ P
    · simp only [Function.comp_apply, Del.glue, Finset.piecewise_eq_of_mem _ _ _ hx, T]
      unfold insertionMap
      simp only [Finset.piecewise_eq_of_mem _ _ _ hx, Finset.piecewise_eq_of_mem _ _ _ hx₀]
    · rw [Function.comp_apply, Function.comp_apply]
      unfold T
      rw [insertion_far hψ hD hs hf _ _ _ _ _
        (Del.glue P e q) (far_of_not_mem_testSquare hD hs (fun h => hx (hP h)))]
      simp [Del.glue, Finset.piecewise_eq_of_notMem _ _ _ hx]
  rw [harea, Measure.map_map hT hglue, he, ← Measure.map_map hglue hT,
    insert_map_prod hψ hD hs hR hf p v sign]

/-- A phase interval of uniformly positive mass remains available when the base moves. -/
theorem phase_mass {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ ∀ (frame : Sph 3 → Sph 3), Del.IsFrame frame →
      ∀ (b b₀ : Sph 3) (u : Sph 2), dist b b₀ < η / 2 →
        c ≤ sphUnif 2 {v | ‖frameVector frame b v - frameVector frame b₀ u‖ < η} := by
  obtain ⟨c, _, hc, _, hcap, _⟩ := SpherePolar.cap_bounds 2 (by decide)
  refine ⟨ENNReal.ofReal (c * (η / 2) ^ (2 - 1 : ℕ)),
    (ENNReal.ofReal_pos.mpr (by positivity)).ne', ENNReal.ofReal_ne_top,
    fun frame hf b b₀ u hb => ?_⟩
  have hinner : -1 < inner ℝ (b₀ : Amb 3) (b : Amb 3) := by
    have h := Bg.Shortest.chord_sq b₀ b
    rw [dist_comm b₀ b] at h
    nlinarith [dist_nonneg (x := b) (y := b₀)]
  let A := shortestRotation (b₀ : Amb 3) (b : Amb 3)
  obtain ⟨hn, hbmap, _, hnorm, _⟩ := ShortestRotation.proof 3 b₀ b hinner
  let a := frameVector frame b₀ u
  have ha : ‖a‖ = 1 := (frameVector_mem hf b₀ u).1
  let a' : Sph 3 := ⟨A a, mem_sphere_zero_iff_norm.mpr ((hn a).trans ha)⟩
  have htan : inner ℝ (a' : Amb 3) (b : Amb 3) = 0 := by
    have hh := (LinearMap.norm_map_iff_inner_map_map A).mp hn a (b₀ : Amb 3)
    change inner ℝ (A a) (b : Amb 3) = 0
    exact (hbmap ▸ hh).trans (frameVector_mem hf b₀ u).2
  obtain ⟨v₀, hv₀⟩ := frameVector_surjective hf b a' htan
  have hclose : ‖(a' : Amb 3) - a‖ ≤ dist b₀ b := by
    change ‖(A - ContinuousLinearMap.id ℝ (Amb 3)) a‖ ≤ _
    exact ((A - ContinuousLinearMap.id ℝ (Amb 3)).le_opNorm a).trans_eq (by rw [ha, mul_one, hnorm])
  refine (hcap v₀ (η / 2) (by positivity) (by linarith)).trans (measure_mono ?_)
  intro v hv
  have he := frameVector_distance hf b v v₀
  rw [hv₀] at he
  change ‖frameVector frame b v - a‖ < η
  have h := norm_sub_le_norm_sub_add_norm_sub (frameVector frame b v) (a' : Amb 3) a
  rw [he] at h
  rw [dist_comm b₀ b] at hclose
  exact h.trans_lt (by linarith [show dist v v₀ < η / 2 from hv])

/-- With the phase averaged independently, the output of the insertion still has fibre area. -/
theorem insert_map_phase_area {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) {D s : ℝ}
    (hD : 1 ≤ D) (hs : 1 ≤ s) (hR : 100000 * (D*s+1) < R)
    {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame) (p : Site R R) (sign : Fin 2)
    {P : Finset (Site R R)} (hP : testSquare D s p ⊆ P) (e : Spins R 3) :
    let T := fun z : Spins R 3 × Sph 2 => insertionMap ψ (D*s) s frame p
      (baseSite D s p) z.2 sign z.1
    ((area P e).prod (sphUnif 2)).map T = area P e := by
  dsimp only
  have hs₀ : 0 < s := by linarith
  let T := fun z : Spins R 3 × Sph 2 => insertionMap ψ (D*s) s frame p
    (baseSite D s p) z.2 sign z.1
  have hT : Measurable T := measurable_insert hψ hD hs₀ hf p _ _
  have := isProbabilityMeasure_sphUnif (n := 2) (by decide)
  have := area_probability P e
  change ((area P e).prod (sphUnif 2)).map T = _
  ext S hS
  rw [Measure.map_apply hT hS, Measure.prod_apply_symm (hT hS)]
  have he (v : Sph 2) : area P e ((fun a => (a, v)) ⁻¹' (T ⁻¹' S)) = area P e S := by
    have hm := measurable_insert_fixed hψ hD hs₀ hf p (baseSite D s p) v sign
    change area P e ((fun a => T (a,v)) ⁻¹' S) = _
    rw [← Measure.map_apply hm hS, insert_map_area hψ hD hs hR hf p v sign hP e]
  simp_rw [he, lintegral_const, measure_univ, mul_one]

end

end SigmaModel.DelSliceBalls


