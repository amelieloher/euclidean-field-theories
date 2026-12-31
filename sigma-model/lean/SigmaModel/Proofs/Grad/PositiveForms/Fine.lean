module

public import SigmaModel.Proofs.Grad.PositiveForms.Geometry
public import SigmaModel.Proofs.Grad.PositiveForms.Moments

/-!
# Fine positive forms for GradVelocityPositiveForms
P2:L3417–3435. Retain the difference of the predicted rotations and
bound the other terms by products of fourth moments.
-/

public section

open MeasureTheory

namespace SigmaModel.GradVelocityPositiveForms

open Bg

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {n : ℕ}

theorem velocity_from_rotation {q v : Ω → Amb n} (e : Sph n) (u : Amb n)
    (H : Amb n →L[ℝ] Amb n) (hq : ∀ z, ‖q z‖ = 1)
    (hqmeas : AEStronglyMeasurable q μ) (hu : inner ℝ (e : Amb n) u = 0) {Q R A : ℝ}
    (hQ : MomentBound μ 4 (fun z => q z - (e : Amb n)) Q)
    (hR : MomentBound μ 4 (fun z => v z - H (q z)) R)
    (hH : ‖H - spinGenerator e u‖ ≤ A) :
    MomentBound μ 4 (fun z => v z - u) (R + (A + 2 * ‖u‖ * Q)) := by
  let h := spinGenerator (e : Amb n) u
  have hh : h (e : Amb n) = u := by
    rw [show h = spinGenerator e u from rfl, LocFreeMoment.spinGenerator_apply,
      real_inner_comm (e : Amb n) u, hu]
    simp
  have hr : MomentBound μ 4 (fun z => (H - h) (q z)) A := by
    have hm := (MomentBound.const (μ := μ) 4 (by norm_num) (1 : ℝ)).scaled
      ((H - h).continuous.comp_aestronglyMeasurable hqmeas) ((norm_nonneg _).trans hH)
      (fun z => by
        exact ((H - h).le_opNorm (q z)).trans (by simpa only [hq z, norm_one, mul_one] using hH))
    simpa only [norm_one, mul_one] using hm
  have hs := (hQ.apply_map h).mono
    (mul_le_mul_of_nonneg_right (by
      simpa [h, Tools.spin_norm] using LocFreeMoment.spinGenerator_norm (e : Amb n) u) hQ.nonneg)
  refine (hR.add (hr.add hs (by norm_num)) (by norm_num)).congr (ae_of_all μ fun z => ?_)
  simp only [map_sub, FunLike.coe_sub, Pi.sub_apply, hh]
  abel

omit [IsProbabilityMeasure μ] in
private theorem project_moment {f : Ω → Amb n} {A : ℝ} (e : Sph n)
    (hf : MomentBound μ 2 f A) : MomentBound μ 2 (fun z => projection e (f z)) A := by
  have hh : ‖projection (e : Amb n)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun s => (projection_le e s).trans_eq
      (one_mul _).symm)
  exact (hf.apply_map (projection (e : Amb n))).mono
    (mul_le_of_le_one_left hf.nonneg hh)

omit [IsProbabilityMeasure μ] in
private theorem projected_common_rotation {q : Ω → Amb n} (e : Sph n) (u : Amb n)
    (hu : inner ℝ (e : Amb n) u = 0) (hq : ∀ z, ‖q z‖ = 1) {Q : ℝ}
    (hQ : MomentBound μ 4 (fun z => q z - (e : Amb n)) Q) :
    MomentBound μ 2 (fun z => projection e (spinGenerator e u (q z - (e : Amb n))))
      (‖u‖ / 2 * (Q * Q)) := by
  let f : Ω → Amb n := fun z => q z - (e : Amb n)
  let T : Amb n →L[ℝ] Amb n := (projection (e : Amb n)).comp (spinGenerator (e : Amb n) u)
  have hf : AEStronglyMeasurable f μ := hQ.mem.aestronglyMeasurable
  have hm : AEStronglyMeasurable (T ∘ f) μ := T.continuous.comp_aestronglyMeasurable hf
  change MomentBound μ 2 (T ∘ f) _
  apply ((hQ.product hQ).mul_const (show 0 ≤ ‖u‖ / 2 by positivity)).dominated hm
  intro z
  let qs : Sph n := ⟨q z, mem_sphere_zero_iff_norm.mpr (hq z)⟩
  change ‖projection e (spinGenerator e u (q z - (e : Amb n)))‖ ≤ _
  rw [projected_generator e hu, norm_smul, Real.norm_eq_abs]
  have hh := abs_inner_chord e qs
  change |inner ℝ (e : Amb n) (q z - (e : Amb n))| = ‖q z - (e : Amb n)‖ ^ 2 / 2 at hh
  rw [hh, Real.norm_of_nonneg (by positivity)]
  exact le_of_eq (by ring)

private theorem projected_error {q v : Ω → Amb n} (e : Sph n) (u : Amb n)
    (H : Amb n →L[ℝ] Amb n) (hq : ∀ z, ‖q z‖ = 1)
    (hu : inner ℝ (e : Amb n) u = 0) {Q R A : ℝ}
    (hQ : MomentBound μ 4 (fun z => q z - (e : Amb n)) Q)
    (hR : MomentBound μ 4 (fun z => v z - H (q z)) R)
    (hH : ‖H - spinGenerator e u‖ ≤ A) :
    MomentBound μ 2 (fun z => projection e (v z) - projection e (H e))
      (R + (A * Q + (‖u‖ / 2) * (Q * Q))) := by
  let h := spinGenerator (e : Amb n) u
  have hr : MomentBound μ 2 (fun z => projection e (v z - H (q z))) R :=
    project_moment e (hR.lower (by norm_num))
  have h₁ := ((hQ.lower (show (2 : NNReal) ≤ 4 by norm_num)).apply_map (H - h)).mono
    (mul_le_mul_of_nonneg_right hH hQ.nonneg)
  have h₁' : MomentBound μ 2 (fun z => projection e ((H - h) (q z - (e : Amb n))))
      (A * Q) := project_moment e h₁
  have h₂' := projected_common_rotation e u hu hq hQ
  change MomentBound μ 2 (fun z => projection e (h (q z - (e : Amb n)))) _ at h₂'
  have hp : (1 : NNReal) ≤ 2 := by norm_num
  have hh := hr.add (h₁'.add h₂' hp) hp
  refine hh.congr (ae_of_all μ fun z => ?_)
  simp only [map_sub, FunLike.coe_sub, Pi.sub_apply]
  abel

omit [IsProbabilityMeasure μ] in
private theorem projection_change_moment {q f : Ω → Amb n} (e : Sph n)
    (hq : ∀ z, ‖q z‖ = 1) (hqmeas : AEStronglyMeasurable q μ)
    {Q W : ℝ} (hQ : MomentBound μ 4 (fun z => q z - (e : Amb n)) Q)
    (hf : MomentBound μ 4 f W) :
    MomentBound μ 2 (fun z => projection (q z) (f z) - projection e (f z))
      (2 * (Q * W)) := by
  let P : Amb n × Amb n → Amb n := fun p => spinProj p.1 p.2 - spinProj (e : Amb n) p.2
  have hcont : Continuous P := by
    dsimp [P, spinProj]
    fun_prop
  let g : Ω → Amb n × Amb n := fun z => (q z, f z)
  have hfm : AEStronglyMeasurable f μ := hf.mem.aestronglyMeasurable
  have hm : AEStronglyMeasurable g μ := hqmeas.prodMk hfm
  simp only [projection_apply]
  change MomentBound μ 2 (P ∘ g) _
  apply ((hQ.product hf).mul_const (by norm_num : 0 ≤ (2 : ℝ))).dominated
    (hcont.comp_aestronglyMeasurable hm)
  intro z
  have hh := projection_sub_bound (⟨q z, mem_sphere_zero_iff_norm.mpr (hq z)⟩ : Sph n) e (f z)
  change ‖projection (q z) (f z) - projection e (f z)‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity)]
  exact hh.trans_eq (by ring)

theorem projected_lift_difference {q q' v v' : Ω → Amb n}
    (e : Sph n) (u : Amb n) (H H' : Amb n →L[ℝ] Amb n)
    (hq : ∀ z, ‖q z‖ = 1) (hq' : ∀ z, ‖q' z‖ = 1)
    (hqmeas : AEStronglyMeasurable q μ) (hu : inner ℝ (e : Amb n) u = 0) {Q R A W lead : ℝ}
    (hQ : MomentBound μ 4 (fun z => q z - (e : Amb n)) Q)
    (hQ' : MomentBound μ 4 (fun z => q' z - (e : Amb n)) Q)
    (hR : MomentBound μ 4 (fun z => v z - H (q z)) R)
    (hR' : MomentBound μ 4 (fun z => v' z - H' (q' z)) R)
    (hH : ‖H - spinGenerator e u‖ ≤ A) (hH' : ‖H' - spinGenerator e u‖ ≤ A)
    (hW : MomentBound μ 4 (fun z => v z - u) W)
    (hW' : MomentBound μ 4 (fun z => v' z - u) W)
    (hlead : ‖projection e ((H' - H) e)‖ ≤ lead) :
    MomentBound μ 2 (fun z => projection (q z) (v' z - v z))
      (lead + 2 * R + 2 * A * Q + ‖u‖ * Q ^ 2 + 4 * Q * W) := by
  let J := R + (A * Q + ‖u‖ / 2 * (Q * Q))
  have hj : MomentBound μ 2 (fun z => projection e (v z) - projection e (H e)) J :=
    projected_error e u H hq hu hQ hR hH
  have hj' : MomentBound μ 2 (fun z => projection e (v' z) - projection e (H' e)) J :=
    projected_error e u H' hq' hu hQ' hR' hH'
  have hv : MomentBound μ 4 (fun z => v' z - v z) (W + W) :=
    (hW'.sub hW (by norm_num)).congr (ae_of_all μ fun z => by abel)
  have hc := projection_change_moment e hq hqmeas hQ hv
  let L : Amb n := projection (e : Amb n) ((H' - H) (e : Amb n))
  have hconst : MomentBound μ 2 (fun _ : Ω => L) ‖L‖ :=
    MomentBound.const 2 (by norm_num) L
  have hlead' : MomentBound μ 2 (fun _ : Ω => L) lead := hconst.mono hlead
  have hb := ((hlead'.add (hj'.sub hj (by norm_num)) (by norm_num)).add hc (by norm_num))
  refine (hb.mono (by dsimp [J]; ring_nf; rfl)).congr (ae_of_all μ fun z => ?_)
  simp only [L, map_sub, FunLike.coe_sub, Pi.sub_apply]
  abel

end SigmaModel.GradVelocityPositiveForms
