module

public import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation
public import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# ShortestRotationCoupling (L3830)

The nonantipodal formula and a half-turn chosen using the first two coordinate axes
give a measurable rotation on all spin pairs. Two axes are available by L198.
-/

public section

namespace SigmaModel.Bg

noncomputable section

open Shortest

private theorem measurable_inner_pair {α : Type*} [MeasurableSpace α] {n : ℕ}
    {f g : α → Amb n} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun p => inner ℝ (f p) (g p)) :=
  continuous_inner.measurable.comp (hf.prodMk hg)

private theorem measurable_reflection_apply {α : Type*} [MeasurableSpace α] {n : ℕ}
    {f g : α → Amb n} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun p => reflection (f p) (g p)) := by
  simp only [reflection_apply]
  exact hg.sub
    (((measurable_const.div (measurable_inner_pair hf hf)).mul
      (measurable_inner_pair hf hg)).smul hf)

private theorem measurable_rotation_apply {α : Type*} [MeasurableSpace α] {n : ℕ}
    {f g : α → Amb n} (hf : Measurable f) (hg : Measurable g) (v : Amb n) :
    Measurable (fun p => shortestRotation (f p) (g p) v) := by
  simp only [rotation_apply]
  have hs := hf.add hg
  have ht : Measurable (fun p => (1 + inner ℝ (f p) (g p))⁻¹) :=
    (measurable_const.add (measurable_inner_pair hf hg)).inv
  exact (measurable_const.sub
    ((ht.mul (measurable_inner_pair hs measurable_const)).smul hs)).add
    ((measurable_const.mul (measurable_inner_pair hf measurable_const)).smul hg)

private def transverse {n : ℕ} (hn : 2 ≤ n) (a : Amb n) : Amb n :=
  let e : Amb n := EuclideanSpace.single ⟨0, by omega⟩ 1
  let f : Amb n := EuclideanSpace.single ⟨1, by omega⟩ 1
  if spinProj a e = 0 then spinProj a f else spinProj a e

private theorem measurable_transverse {n : ℕ} (hn : 2 ≤ n) :
    Measurable (transverse hn) := by
  have hm (v : Amb n) : Measurable (fun a : Amb n => spinProj a v) :=
    measurable_const.sub ((measurable_inner_pair measurable_id measurable_const).smul
      measurable_id)
  unfold transverse
  exact Measurable.ite (measurableSet_eq_fun (hm _) measurable_const) (hm _) (hm _)

private theorem inner_spinProj {n : ℕ} (a : Sph n) (v : Amb n) :
    inner ℝ (spinProj (a : Amb n) v) (a : Amb n) = 0 := by
  simp [spinProj, inner_sub_left, real_inner_smul_left, real_inner_comm v (a : Amb n)]

private theorem transverse_orthogonal {n : ℕ} (hn : 2 ≤ n) (a : Sph n) :
    inner ℝ (transverse hn a) (a : Amb n) = 0 := by
  dsimp only [transverse]
  split <;> apply inner_spinProj

private theorem transverse_ne_zero {n : ℕ} (hn : 2 ≤ n) (a : Sph n) :
    transverse hn a ≠ 0 := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let e : Amb n := EuclideanSpace.single i 1
  let f : Amb n := EuclideanSpace.single j 1
  have hi : j ≠ i := by intro h; have := congrArg Fin.val h; simp [i, j] at this
  have he : ‖e‖ = 1 := by simp [e]
  have hf : ‖f‖ = 1 := by simp [f]
  have hef : inner ℝ e f = 0 := by
    rw [real_inner_comm]
    simp [e, f, EuclideanSpace.inner_single_left, hi.symm]
  change (if spinProj (a : Amb n) e = 0 then spinProj (a : Amb n) f
    else spinProj (a : Amb n) e) ≠ 0
  split
  · rename_i hz
    have heq : e = inner ℝ (a : Amb n) e • (a : Amb n) := sub_eq_zero.mp hz
    have hne : inner ℝ (a : Amb n) e ≠ 0 := by
      intro h
      rw [h, zero_smul] at heq
      simp [heq] at he
    rw [heq, real_inner_smul_left] at hef
    have haf : inner ℝ (a : Amb n) f = 0 := (mul_eq_zero.mp hef).resolve_left hne
    simpa [spinProj, haf] using (norm_ne_zero_iff.mp (by rw [hf]; norm_num) : f ≠ 0)
  · assumption

private theorem antipodal {n : ℕ} (a b : Sph n)
    (h : ¬ -1 < inner ℝ (a : Amb n) (b : Amb n)) : (b : Amb n) = -(a : Amb n) := by
  have hn := norm_add_sq_real (a : Amb n) (b : Amb n)
  rw [norm_spin, norm_spin] at hn
  have hs : ‖(a : Amb n) + (b : Amb n)‖ = 0 := by
    have hle := le_of_not_gt h
    nlinarith only [hn, hle, norm_nonneg ((a : Amb n) + (b : Amb n))]
  exact eq_neg_of_add_eq_zero_right (norm_eq_zero.mp hs)

private theorem antipodal_sends {n : ℕ} (hn : 2 ≤ n) (a : Sph n) :
    reflectionProduct (a : Amb n) (transverse hn a) a = -(a : Amb n) := by
  rw [reflectionProduct_apply, reflection_self, reflection_apply, inner_neg_right,
    transverse_orthogonal]
  simp

private def couplingMap {n : ℕ} (hn : 2 ≤ n) (p : Sph n × Sph n) : Amb n →L[ℝ] Amb n :=
  if -1 < inner ℝ (p.1 : Amb n) (p.2 : Amb n) then shortestRotation p.1 p.2
  else reflectionProduct (p.1 : Amb n) (transverse hn p.1)

private theorem coupling_measurable {n : ℕ} (hn : 2 ≤ n) (v : Amb n) :
    Measurable (fun p => couplingMap hn p v) := by
  have ha : Measurable (fun p : Sph n × Sph n => (p.1 : Amb n)) :=
    continuous_subtype_val.comp continuous_fst |>.measurable
  have hb : Measurable (fun p : Sph n × Sph n => (p.2 : Amb n)) :=
    continuous_subtype_val.comp continuous_snd |>.measurable
  simp only [couplingMap, apply_ite (fun A : Amb n →L[ℝ] Amb n => A v),
    reflectionProduct_apply]
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_inner_pair ha hb))
    (measurable_rotation_apply ha hb v)
    (measurable_reflection_apply ((measurable_transverse hn).comp ha)
      (measurable_reflection_apply ha measurable_const))

theorem ShortestRotationCoupling.proof : ShortestRotationCoupling.Stmt := by
  intro n hn
  refine ⟨fun p => spinMatrix (couplingMap hn p), fun i j => ?_, fun a b => ?_⟩
  · exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
      (coupling_measurable hn (EuclideanSpace.single j 1))
  · dsimp only
    rw [spinMatrix_toContinuousLinearMap]
    by_cases h : -1 < inner ℝ (a : Amb n) (b : Amb n)
    · obtain ⟨hi, hs, hd, hb, -⟩ := ShortestRotation.proof n a b h
      rw [couplingMap, ite_eq_left h]
      exact ⟨hi, hd, hs, hb, fun _ => rfl⟩
    · simp only [couplingMap, ite_eq_right h]
      have hab := antipodal a b h
      let R := reflectionProduct (a : Amb n) (transverse hn a)
      have hi (v : Amb n) : ‖R v‖ = ‖v‖ := reflectionProduct_norm _ _ v
      have hs : R a = (b : Amb n) := (antipodal_sends hn a).trans hab.symm
      have hc : dist a b = 2 := by
        rw [Subtype.dist_eq, dist_eq_norm, hab, sub_neg_eq_add, ← two_smul ℝ, norm_smul, norm_spin]
        norm_num
      refine ⟨hi, two_reflections_det (spin_ne_zero a) (transverse_ne_zero hn a),
        hs, ?_, fun hh => (h hh).elim⟩
      apply le_antisymm
      · rw [hc]
        apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
        intro v
        rw [sub_apply, ContinuousLinearMap.id_apply, two_mul]
        exact (norm_sub_le (R v) v).trans (by rw [hi])
      · have hv := (R - ContinuousLinearMap.id ℝ (Amb n)).le_opNorm (a : Amb n)
        simpa [sub_apply, hs, norm_spin, dist_comm a b, Subtype.dist_eq,
          dist_eq_norm] using hv

end

end SigmaModel.Bg
