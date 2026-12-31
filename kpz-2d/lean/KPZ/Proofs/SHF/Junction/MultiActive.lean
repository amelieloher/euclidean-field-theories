module

public import KPZ.Defs.Sec08
public import KPZ.Defs.SHF.Junction
import KPZ.Proofs.SHF.Junction.MultiSplit
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Split
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-!
# Corollary 3.5 of the SHF paper: the active sets of the removals

`paper-shf/sections/03-junction.tex:233–238`. For times `τ₀ < … < τ_{k+1}` and `ς > 0`, the
active set after the first `j` removals is
`I_j = [τ₀, τ_{k+1}] ∖ ⋃_{1 ≤ i ≤ j} [τ_i, τ_i + ς]` (`multiActive`), with
`I_{j+1} = I_j ∖ [τ_{j+1}, τ_{j+1} + ς]` (`multiActive_succ`). On the interval `[τ_i, τ_{i+1}]`,
`I_0` is the whole interval, while `I_k` is, up to a null set, the interval itself for `i = 0` and
`[τ_i + ς, τ_{i+1}]` for `i ≥ 1`. In the latter case the kernel factorises
(`multi_kernel_split`): `K^{[u,t]}_{s,t}(x,y) = ∫ p_{u-s}(z-x) K^{[u,t]}_{u,t}(z,y) dz`, at every
sample point.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF

variable {k : ℕ}

/-- The active set `[τ₀, τ_{k+1}] ∖ ⋃_{1 ≤ i ≤ j} [τ_i, τ_i + ς]` after `j` removals. -/
@[expose] public noncomputable def multiActive (τ : Fin (k + 2) → ℝ) (ς : ℝ) (j : ℕ) : Set ℝ :=
  Icc (τ 0) (τ (Fin.last (k + 1))) \
    ⋃ (i : Fin (k + 2)) (_ : 1 ≤ i.val ∧ i.val ≤ j), Icc (τ i) (τ i + ς)

public theorem multiActive_measurableSet (τ : Fin (k + 2) → ℝ) (ς : ℝ) (j : ℕ) :
    MeasurableSet (multiActive τ ς j) :=
  measurableSet_Icc.diff
    (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Icc)

public theorem multiActive_subset (τ : Fin (k + 2) → ℝ) (ς : ℝ) (j : ℕ) :
    multiActive τ ς j ⊆ Icc (τ 0) (τ (Fin.last (k + 1))) :=
  sdiff_subset

public theorem multiActive_isBounded (τ : Fin (k + 2) → ℝ) (ς : ℝ) (j : ℕ) :
    Bornology.IsBounded (multiActive τ ς j) :=
  (Metric.isBounded_Icc _ _).subset (multiActive_subset τ ς j)

/-- One more removal. -/
public theorem multiActive_succ (τ : Fin (k + 2) → ℝ) (ς : ℝ) {j : ℕ} (hj : j + 1 < k + 2) :
    multiActive τ ς (j + 1) =
      multiActive τ ς j \ Icc (τ ⟨j + 1, hj⟩) (τ ⟨j + 1, hj⟩ + ς) := by
  ext r
  simp only [multiActive, Set.mem_sdiff, mem_iUnion, exists_prop, not_exists, not_and]
  constructor
  · rintro ⟨hr, h⟩
    exact ⟨⟨hr, fun i hi => h i ⟨hi.1, by omega⟩⟩, h ⟨j + 1, hj⟩ ⟨by simp, le_rfl⟩⟩
  · rintro ⟨⟨hr, h⟩, h'⟩
    refine ⟨hr, fun i hi => ?_⟩
    rcases Nat.lt_or_ge i.val (j + 1) with hlt | hge
    · exact h i ⟨hi.1, by omega⟩
    · have hi' : i = ⟨j + 1, hj⟩ := Fin.ext (by simp only; omega)
      rw [hi']
      exact h'

/-- Before any removal the active set covers every interval. -/
public theorem multiActive_zero_inter {τ : Fin (k + 2) → ℝ} (hτ : Monotone τ) (ς : ℝ)
    (i : Fin (k + 1)) :
    multiActive τ ς 0 ∩ Icc (τ i.castSucc) (τ i.succ) =
      Icc (τ i.castSucc) (τ i.succ) ∩ Icc (τ i.castSucc) (τ i.succ) := by
  rw [inter_self]
  refine inter_eq_right.2 fun r hr => ⟨⟨(hτ (Fin.zero_le _)).trans hr.1,
    hr.2.trans (hτ (Fin.le_last _))⟩, ?_⟩
  simp only [mem_iUnion, exists_prop, not_exists, not_and]
  intro i hi
  omega

/-- A set squeezed between two almost equal sets. -/
private theorem multi_ae_eq_of_subset {S A B : Set ℝ} (hAS : A ⊆ S) (hSB : S ⊆ B)
    (hAB : A =ᵐ[volume] B) : S =ᵐ[volume] B := by
  rw [ae_eq_set] at hAB ⊢
  exact ⟨by rw [sdiff_eq_empty.2 hSB, measure_empty],
    measure_mono_null (sdiff_subset_sdiff_right hAS) hAB.2⟩

/-- After all removals, the first interval is still active up to a null set. -/
public theorem multiActive_last_inter_first {τ : Fin (k + 2) → ℝ} (hτ : StrictMono τ) (ς : ℝ)
    (i : Fin (k + 1)) (hi : i.val = 0) :
    multiActive τ ς k ∩ Icc (τ i.castSucc) (τ i.succ) =ᵐ[volume]
      Icc (τ i.castSucc) (τ i.succ) ∩ Icc (τ i.castSucc) (τ i.succ) := by
  rw [inter_self]
  refine multi_ae_eq_of_subset (A := Ioo (τ i.castSucc) (τ i.succ)) (fun r hr => ?_)
    inter_subset_right Ioo_ae_eq_Icc
  refine ⟨⟨⟨(hτ.monotone (Fin.zero_le _)).trans hr.1.le,
    hr.2.le.trans (hτ.monotone (Fin.le_last _))⟩, ?_⟩, Ioo_subset_Icc_self hr⟩
  simp only [mem_iUnion, exists_prop, not_exists, not_and, mem_Icc, not_le]
  intro i' hi' h
  exact absurd h (not_le.2
    (hr.2.trans_le (hτ.monotone (Fin.le_def.2 (by simp only [Fin.val_succ]; omega)))))

/-- After all removals, on `[τ_i, τ_{i+1}]` with `i ≥ 1` the active set is `[τ_i + ς, τ_{i+1}]`
up to a null set. -/
public theorem multiActive_last_inter_pos {τ : Fin (k + 2) → ℝ} (hτ : StrictMono τ) {ς : ℝ}
    (hς : 0 < ς) (i : Fin (k + 1)) (hi : i.val ≠ 0) :
    multiActive τ ς k ∩ Icc (τ i.castSucc) (τ i.succ) =ᵐ[volume]
      Icc (τ i.castSucc + ς) (τ i.succ) ∩ Icc (τ i.castSucc) (τ i.succ) := by
  rw [inter_eq_left.2 (Icc_subset_Icc (by linarith) le_rfl)]
  refine multi_ae_eq_of_subset (A := Ioo (τ i.castSucc + ς) (τ i.succ)) (fun r hr => ?_)
    (fun r hr => ?_) Ioo_ae_eq_Icc
  · refine ⟨⟨⟨(hτ.monotone (Fin.zero_le _)).trans (by linarith [hr.1]),
      hr.2.le.trans (hτ.monotone (Fin.le_last _))⟩, ?_⟩, ⟨by linarith [hr.1], hr.2.le⟩⟩
    simp only [mem_iUnion, exists_prop, not_exists, not_and, mem_Icc, not_le]
    intro i' hi' h
    rcases Nat.lt_or_ge i.val i'.val with hlt | hge
    · exact absurd h (not_le.2
        (hr.2.trans_le (hτ.monotone (Fin.le_def.2 (by simp only [Fin.val_succ]; omega)))))
    · have : τ i' ≤ τ i.castSucc :=
        hτ.monotone (Fin.le_def.2 (by simp only [Fin.val_castSucc]; omega))
      linarith [hr.1]
  · obtain ⟨⟨_, hr'⟩, hr₁, hr₂⟩ := hr
    simp only [mem_iUnion, exists_prop, not_exists, not_and, mem_Icc, not_le] at hr'
    exact ⟨(hr' i.castSucc ⟨by simp only [Fin.val_castSucc]; omega,
      by simp only [Fin.val_castSucc]; omega⟩ hr₁).le, hr₂⟩

variable {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ} (η : Mollifier)
  {d v : ℝ}

omit [MeasurableSpace Ω] in
/-- The kernel depends on the active set only through its trace on `[s, t]`. -/
public theorem multi_kernel_congr {I I' : Set ℝ} {s t : ℝ} (h : I ∩ Icc s t = I' ∩ Icc s t)
    (x y : Plane) (ω : Ω) :
    transitionKernel η d v ξ I s t x y ω = transitionKernel η d v ξ I' s t x y ω := by
  simp only [transitionKernel, h]

omit [MeasurableSpace Ω] in
/-- The kernel depends on the active set only through its trace on `[s, t]` up to null sets. -/
public theorem multi_kernel_congr_ae (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) {I I' : Set ℝ}
    (hI : MeasurableSet I) (hI' : MeasurableSet I') {s t : ℝ}
    (h : I ∩ Icc s t =ᵐ[volume] I' ∩ Icc s t) (x y : Plane) (ω : Ω) :
    transitionKernel η d v ξ I s t x y ω = transitionKernel η d v ξ I' s t x y ω := by
  have hw (X : Path) : weight η d v ξ (I ∩ Icc s t) X ω = weight η d v ξ (I' ∩ Icc s t) X ω :=
    Foundations.Additivity.weight_eq_of_ae η hd hv hl (hI.inter measurableSet_Icc)
      (hI'.inter measurableSet_Icc) ((measure_mono inter_subset_right).trans_lt
        measure_Icc_lt_top) ((measure_mono inter_subset_right).trans_lt measure_Icc_lt_top) h X ω
  simp only [transitionKernel, hw]

/-- **The split at `u`** with no weight on `[s, u]`, at every sample point:
`K^{[u,t]}_{s,t}(x,y) = ∫ p_{u-s}(z-x) K^{[u,t]}_{u,t}(z,y) dz`. -/
public theorem multi_kernel_split (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hm : Measurable (Function.uncurry ξ)) {s u t : ℝ} (hsu : s < u) (hut : u < t)
    (x y : Plane) (ω : Ω) :
    transitionKernel η d v ξ (Icc u t) s t x y ω =
      ∫⁻ z, ENNReal.ofReal (heatKernel (u - s) (z - x)) *
        transitionKernel η d v ξ (Icc u t) u t z y ω := by
  have h₁ : Icc u t ∩ Icc s t = Icc u t := inter_eq_left.2 (Icc_subset_Icc hsu.le le_rfl)
  have hG : Measurable fun X : Path => ENNReal.ofReal (weight η d v ξ (Icc u t) X ω) :=
    ENNReal.measurable_ofReal.comp (Foundations.Measurability.measurable_weight_path η hd hv hl
      hm measurableSet_Icc (Metric.isBounded_Icc u t) ω)
  have hsplit := Foundations.bridgeSplit s u t hsu hut x y (fun _ => 1)
    (fun X => ENNReal.ofReal (weight η d v ξ (Icc u t) X ω)) measurable_const hG
  have hclamp (X : Path) : weight η d v ξ (Icc u t) (Path.clamp u t X) ω =
      weight η d v ξ (Icc u t) X ω :=
    Foundations.Additivity.weight_clamp η subset_rfl X ω
  simp only [one_mul, lintegral_const, measure_univ, hclamp] at hsplit
  have hp : 0 < heatKernel (t - s) (y - x) :=
    Foundations.HeightHeat.kernel_pos (sub_pos.2 (hsu.trans hut)) _
  rw [transitionKernel, h₁, hsplit, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  have hp₁ := (Foundations.HeightHeat.kernel_pos (sub_pos.2 hsu) (z - x)).le
  rw [transitionKernel, inter_self, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hp.le,
    mul_div_cancel₀ _ hp.ne', ENNReal.ofReal_mul hp₁]

/-- The split factor as a Bochner integral, where the kernel is finite. -/
public theorem multi_factor_toReal (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hm : Measurable (Function.uncurry ξ)) {s u t : ℝ} (hsu : s < u) (hut : u < t)
    (x y : Plane) (ω : Ω) (hK : transitionKernel η d v ξ (Icc u t) s t x y ω ≠ ⊤) :
    ∫ z, heatKernel (u - s) (z - x) * (transitionKernel η d v ξ (Icc u t) u t z y ω).toReal =
      (transitionKernel η d v ξ (Icc u t) s t x y ω).toReal := by
  rw [multi_kernel_split η hd hv hl hm hsu hut x y ω] at hK ⊢
  have hK' : Measurable fun z => transitionKernel η d v ξ (Icc u t) u t z y ω :=
    ((multi_measurable_transitionKernel η hd hv hl hm measurableSet_Icc u t).comp
      ((measurable_id.prodMk measurable_const).prodMk measurable_const) : _)
  have hmeas : Measurable fun z => ENNReal.ofReal (heatKernel (u - s) (z - x)) *
      transitionKernel η d v ξ (Icc u t) u t z y ω := by
    refine (ENNReal.measurable_ofReal.comp ?_).mul hK'
    unfold heatKernel
    fun_prop
  rw [← integral_toReal hmeas.aemeasurable (ae_lt_top hmeas hK)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Foundations.HeightHeat.kernel_pos (sub_pos.2 hsu) (z - x)).le]

end KPZ.SHF
