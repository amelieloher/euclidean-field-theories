module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Phi44.Proofs.P1.Linear.Evaluation
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Time slices of joint Schwartz functions

A joint Schwartz function restricts to a Schwartz function in space at
each time. The difference quotients converge in all Schwartz seminorms.
-/

open Filter Topology Function Set
open scoped SchwartzMap ContDiff LineDeriv

namespace Phi44.Proofs.Linear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem sliceMap_growth (t : ℝ) :
    (fun x : E => (t, x)).HasTemperateGrowth := by
  have h := (ContinuousLinearMap.inr ℝ ℝ E).hasTemperateGrowth
  simpa only [Pi.add_def, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, zero_add, add_zero]
    using (Function.HasTemperateGrowth.const (t, (0 : E))).add h

/-- Restrict a joint Schwartz function to a fixed time. -/
@[expose] public noncomputable def schwartzSlice (g : 𝓢(ℝ × E, F)) (t : ℝ) : 𝓢(E, F) :=
  SchwartzMap.compCLM ℝ (g := fun x : E => (t, x)) (by exact sliceMap_growth t)
    ⟨1, 1, fun x => by
      have hh : ‖x‖ ≤ ‖(t, x)‖ := norm_snd_le (t, x)
      simpa only [one_mul, pow_one] using hh.trans (le_add_of_nonneg_left zero_le_one)⟩ g

@[simp] public theorem schwartzSlice_apply (g : 𝓢(ℝ × E, F)) (t : ℝ) (x : E) :
    schwartzSlice g t x = g (t, x) := rfl

private noncomputable def restrictJet (n : ℕ) :
    ((ℝ × E) [×n]→L[ℝ] F) →L[ℝ] (E [×n]→L[ℝ] F) :=
  ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => ContinuousLinearMap.inr ℝ ℝ E)

private theorem norm_restrictJet_le (n : ℕ) :
    ‖(restrictJet (E := E) (F := F) n)‖ ≤ 1 :=
  (ContinuousMultilinearMap.norm_compContinuousLinearMapL_le
    (G := F) (fun _ : Fin n => ContinuousLinearMap.inr ℝ ℝ E)).trans
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun _ _ => ContinuousLinearMap.norm_inr_le_one ℝ ℝ E))

private theorem iteratedFDeriv_slice (g : 𝓢(ℝ × E, F)) (t : ℝ) (x : E) (n : ℕ) :
    iteratedFDeriv ℝ n (schwartzSlice g t : E → F) x =
      restrictJet n (iteratedFDeriv ℝ n g (t, x)) := by
  let L := ContinuousLinearMap.inr ℝ ℝ E
  let G := fun z : ℝ × E => g (z + (t, 0))
  have hg : ContDiff ℝ ∞ G := (g.smooth _).comp (contDiff_id.add contDiff_const)
  have he : (schwartzSlice g t : E → F) = G ∘ L := by
    funext y
    simp [G, L]
  rw [he, L.iteratedFDeriv_comp_right hg x (by simp)]
  unfold restrictJet
  rw [show iteratedFDeriv ℝ n G (L x) = iteratedFDeriv ℝ n g (t, x) by
    rw [iteratedFDeriv_comp_add_right]; simp [L]]
  rfl

private noncomputable def timeJet (n : ℕ) :
    ((ℝ × E) [×(n + 1)]→L[ℝ] F) →L[ℝ] ((ℝ × E) [×n]→L[ℝ] F) :=
  (ContinuousLinearMap.apply ℝ _ ((1, 0) : ℝ × E)) ∘L
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => ℝ × E) F).toLinearIsometry.toContinuousLinearMap

private theorem norm_timeJet_le (n : ℕ) :
    ‖timeJet (E := E) (F := F) n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro z
  rw [one_mul]
  change ‖continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => ℝ × E) F z
      ((1, 0) : ℝ × E)‖ ≤ ‖z‖
  refine (ContinuousLinearMap.le_opNorm _ _).trans_eq ?_
  rw [LinearIsometryEquiv.norm_map]
  simp [Prod.norm_def]

private theorem hasDerivAt_jointJet (g : 𝓢(ℝ × E, F)) (x : E) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ n g (s, x))
      (timeJet n (iteratedFDeriv ℝ (n + 1) g (t, x))) t := by
  have hdiff : Differentiable ℝ (iteratedFDeriv ℝ n (g : ℝ × E → F)) :=
    (g.smooth ⊤).differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))
  have ht : HasDerivAt (fun s : ℝ => (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  refine ((hdiff (t, x)).hasFDerivAt.comp_hasDerivAt t ht).congr_deriv ?_
  rw [fderiv_iteratedFDeriv]
  rfl

private theorem op_bound_one {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (A : V →L[ℝ] W) (hA : ‖A‖ ≤ 1) (v : V) :
    ‖A v‖ ≤ ‖v‖ :=
  (A.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v) hA)

private theorem weighted_restrict_timeJet_le (g : 𝓢(ℝ × E, F)) (t : ℝ) (x : E) (k n : ℕ)
    (w : (ℝ × E) [×(n + 2)]→L[ℝ] F) (hw : w = iteratedFDeriv ℝ (n + 2) g (t, x)) :
    ‖‖x‖ ^ k • restrictJet (E := E) (F := F) n
      (timeJet (E := E) (F := F) n (timeJet (E := E) (F := F) (n + 1) w))‖ ≤
      SchwartzMap.seminorm ℝ k (n + 2) g := by
  let v := timeJet (E := E) (F := F) (n + 1) w
  let u := timeJet (E := E) (F := F) n v
  let z := restrictJet (E := E) (F := F) n u
  change ‖‖x‖ ^ k • z‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  have hw' : ‖v‖ ≤ ‖w‖ := op_bound_one (timeJet (E := E) (F := F) (n + 1)) (norm_timeJet_le (n + 1)) w
  have hv : ‖u‖ ≤ ‖v‖ := op_bound_one (timeJet (E := E) (F := F) n) (norm_timeJet_le n) v
  have hu : ‖z‖ ≤ ‖u‖ := op_bound_one (restrictJet (E := E) (F := F) n) (norm_restrictJet_le n) u
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (t, x)) k)
    (hu.trans (hv.trans hw')) (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)).trans ?_
  rw [hw]
  exact g.le_seminorm ℝ k (n + 2) (t, x)

private theorem slope_error_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J J' J'' : ℝ → V} (hJ : ∀ t, HasDerivAt J (J' t) t)
    (hJ' : ∀ t, HasDerivAt J' (J'' t) t) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ t, ‖J'' t‖ ≤ C) {s t : ℝ} (hst : s ≠ t) :
    ‖slope J t s - J' t‖ ≤ C * ‖s - t‖ := by
  let R (r : ℝ) := J r - (r - t) • J' t
  have hR (r : ℝ) : HasDerivAt R (J' r - J' t) r := by
    simpa only [R, Pi.sub_def, id_eq, one_smul] using (hJ r).sub (((hasDerivAt_id r).sub_const t).smul_const (J' t))
  have hR' (r : ℝ) (hr : r ∈ uIcc t s) : ‖J' r - J' t‖ ≤ C * ‖s - t‖ := by
    refine ((convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ => (hJ' r).hasDerivWithinAt) (fun r _ => hbound r)
      (mem_univ t) (mem_univ r)).trans ?_
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using abs_sub_left_of_mem_uIcc hr) hC
  have hr := (convex_uIcc t s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (hR r).hasDerivWithinAt) hR' (left_mem_uIcc) (right_mem_uIcc)
  have he : slope J t s - J' t = (s - t)⁻¹ • (R s - R t) := by
    simp only [slope_def_module, R, sub_self, zero_smul, sub_zero, smul_sub, smul_smul,
      inv_mul_cancel₀ (sub_ne_zero.mpr hst), one_smul]
    abel
  rw [he, norm_smul, norm_inv, ← div_eq_inv_mul]
  exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hst))).mpr hr

private theorem seminorm_slope_sub_le (g : 𝓢(ℝ × E, F)) (k n : ℕ) {s r t : ℝ}
    (hs : s ≠ t) (hr : r ≠ t) :
    SchwartzMap.seminorm ℝ k n (slope (schwartzSlice g) t s - slope (schwartzSlice g) t r) ≤
      SchwartzMap.seminorm ℝ k (n + 2) g * (‖s - t‖ + ‖r - t‖) := by
  let C := SchwartzMap.seminorm ℝ k (n + 2) g
  apply SchwartzMap.seminorm_le_bound ℝ _ _ _ (mul_nonneg (apply_nonneg _ _) (by positivity))
  intro x
  let L : ((ℝ × E) [×n]→L[ℝ] F) →L[ℝ] (E [×n]→L[ℝ] F) := ‖x‖ ^ k • restrictJet n
  let J (u : ℝ) := L (iteratedFDeriv ℝ n g (u, x))
  let J' (u : ℝ) := L (timeJet n (iteratedFDeriv ℝ (n + 1) g (u, x)))
  let J'' (u : ℝ) := L (timeJet n (timeJet (n + 1) (iteratedFDeriv ℝ (n + 2) g (u, x))))
  have hJ (u : ℝ) : HasDerivAt J (J' u) u :=
    L.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_jointJet g x n u)
  have hJ' (u : ℝ) : HasDerivAt J' (J'' u) u :=
    (L ∘L timeJet n).hasFDerivAt.comp_hasDerivAt u (hasDerivAt_jointJet g x (n + 1) u)
  have hbound (u : ℝ) : ‖J'' u‖ ≤ C := weighted_restrict_timeJet_le g u x k n _ rfl
  have hT (u : ℝ) : J u = ‖x‖ ^ k • iteratedFDeriv ℝ n (schwartzSlice g u : E → F) x := by
    rw [iteratedFDeriv_slice]
    rfl
  have hA := slope_error_le hJ hJ' (apply_nonneg _ _) hbound hs
  have hB := slope_error_le hJ hJ' (apply_nonneg _ _) hbound hr
  have h := norm_sub_le (slope J t s - J' t) (slope J t r - J' t)
  rw [sub_sub_sub_cancel_right] at h
  have hh := h.trans (add_le_add hA hB)
  rw [← mul_add] at hh
  have hj (u : ℝ) : iteratedFDeriv ℝ n (slope (schwartzSlice g) t u : E → F) x =
      (u - t)⁻¹ • (iteratedFDeriv ℝ n (schwartzSlice g u : E → F) x -
        iteratedFDeriv ℝ n (schwartzSlice g t : E → F) x) := by
    let j (v : ℝ) := schwartzSlice g v
    change iteratedFDeriv ℝ n ((u - t)⁻¹ • ((j u : E → F) - (j t : E → F))) x = _
    rw [iteratedFDeriv_const_smul_apply, iteratedFDeriv_sub_apply]
    all_goals first | exact ((schwartzSlice g _).smooth n).contDiffAt |
      exact (((schwartzSlice g u - schwartzSlice g t).smooth n).contDiffAt)
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (((slope (schwartzSlice g) t s) : E → F) -
    ((slope (schwartzSlice g) t r) : E → F)) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply, hj, hj]
  · have he : slope J t s - slope J t r =
        ‖x‖ ^ k • ((s - t)⁻¹ • (iteratedFDeriv ℝ n (schwartzSlice g s : E → F) x -
          iteratedFDeriv ℝ n (schwartzSlice g t : E → F) x) -
          (r - t)⁻¹ • (iteratedFDeriv ℝ n (schwartzSlice g r : E → F) x -
          iteratedFDeriv ℝ n (schwartzSlice g t : E → F) x)) := by
      simp only [slope_def_module, hT]
      module
    rw [he, norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] at hh
    exact hh
  · exact ((slope (schwartzSlice g) t s).smooth n).contDiffAt
  · exact ((slope (schwartzSlice g) t r).smooth n).contDiffAt

private theorem tendsto_sliceSlope [CompleteSpace F] (g : 𝓢(ℝ × E, F)) (t : ℝ) :
    Tendsto (slope (schwartzSlice g) t) (𝓝[≠] t)
      (𝓝 (schwartzSlice (∂_{((1, 0) : ℝ × E)} g) t)) := by
  let _ : CompleteSpace 𝓢(E, F) := ou_schwartz_complete
  have hc : Cauchy (map (slope (schwartzSlice g) t) (𝓝[≠] t)) := by
    rw [IsUniformAddGroup.cauchy_map_iff_tendsto]
    refine ⟨inferInstance, ((schwartz_withSeminorms ℝ E F).tendsto_nhds _ _).mpr ?_⟩
    rintro ⟨k, n⟩ ε hε
    change ∀ᶠ q : ℝ × ℝ in _, SchwartzMap.seminorm ℝ k n
      (slope (schwartzSlice g) t q.1 - slope (schwartzSlice g) t q.2 - 0) < ε
    simp only [sub_zero]
    have hlim : Tendsto (fun q : ℝ × ℝ => SchwartzMap.seminorm ℝ k (n + 2) g *
        (‖q.1 - t‖ + ‖q.2 - t‖)) ((𝓝[≠] t) ×ˢ (𝓝[≠] t)) (𝓝 0) := by
      have hC : Continuous (fun u : ℝ => ‖u - t‖) := (continuous_id.sub continuous_const).norm
      have h₀ : Tendsto (fun u : ℝ => ‖u - t‖) (𝓝[≠] t) (𝓝 0) := by
        simpa only [sub_self, norm_zero] using
          (hC.continuousAt (x := t)).tendsto.mono_left nhdsWithin_le_nhds
      simpa only [Function.comp_def, add_zero, mul_zero] using
        ((h₀.comp tendsto_fst).add (h₀.comp tendsto_snd)).const_mul
          (SchwartzMap.seminorm ℝ k (n + 2) g)
    have hne : ∀ᶠ u in 𝓝[≠] t, u ≠ t := self_mem_nhdsWithin
    filter_upwards [hlim.eventually (gt_mem_nhds hε), hne.prod_mk hne] with q hq hmem
    exact (seminorm_slope_sub_le g k n hmem.1 hmem.2).trans_lt hq
  obtain ⟨v, hv⟩ := (cauchy_map_iff_exists_tendsto).mp hc
  suffices v = schwartzSlice (∂_{((1, 0) : ℝ × E)} g) t from this ▸ hv
  apply SchwartzMap.ext
  intro x
  let ev : 𝓢(E, F) →L[ℝ] F :=
    (BoundedContinuousFunction.evalCLM ℝ x) ∘L SchwartzMap.toBoundedContinuousFunctionCLM ℝ E F
  have he := (ev.continuous.continuousAt (x := v)).tendsto.comp hv
  have ht : HasDerivAt (fun u : ℝ => (u, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hd := ((g.differentiableAt (x := (t, x))).hasFDerivAt.comp_hasDerivAt t ht).tendsto_slope
  apply tendsto_nhds_unique _ hd
  refine he.congr fun s => ?_
  simp only [Function.comp_def, slope_def_module, map_smul, map_sub, ev]
  rfl

/-- Slicing a joint Schwartz function depends continuously on the fixed time. -/
public theorem continuous_schwartzSlice [CompleteSpace F] (g : 𝓢(ℝ × E, F)) :
    Continuous (schwartzSlice g) := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [continuousAt_iff_punctured_nhds]
  have hC : Continuous (fun u : ℝ => u - t) := continuous_id.sub continuous_const
  have h₀ : Tendsto (fun u : ℝ => u - t) (𝓝[≠] t) (𝓝 0) := by
    simpa only [sub_self] using (hC.continuousAt (x := t)).tendsto.mono_left nhdsWithin_le_nhds
  have h := (h₀.smul (tendsto_sliceSlope g t)).add_const (schwartzSlice g t)
  simp only [zero_smul, zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := t) (s := {t}ᶜ)] with s hs
  have hs' : s ≠ t := hs
  simp only [slope_def_module, smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr hs'),
    one_smul, sub_add_cancel]

/-- Every continuous linear evaluation of a slice has the expected time derivative. -/
public theorem hasDerivAt_schwartzSlice [CompleteSpace F]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : 𝓢(ℝ × E, F)) (L : 𝓢(E, F) →L[ℝ] V) (t : ℝ) :
    HasDerivAt (fun u => L (schwartzSlice g u))
      (L (schwartzSlice (∂_{((1, 0) : ℝ × E)} g) t)) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (L.continuous.continuousAt.tendsto.comp (tendsto_sliceSlope g t)).congr (fun s => ?_)
  simp only [Function.comp_def, slope_def_module, map_smul, map_sub]

end Phi44.Proofs.Linear
