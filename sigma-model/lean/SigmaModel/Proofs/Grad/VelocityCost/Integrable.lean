module

public import SigmaModel.Defs.Grad.Lift
public import SigmaModel.Proofs.Compact.LocalCentres.Decay
public import SigmaModel.Proofs.Stiff.LocalMinimum.Coordinates
public import SigmaModel.Proofs.Tools.SphereBasics.Geometry
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Integrability of the metric of the lifted velocity
For `GradVelocityCost.Stmt` (P2:L3308–3316): the lifted velocity of any square integrable
response is square integrable, and the two parts of the metric are integrable.
-/

public section

open MeasureTheory

namespace SigmaModel.GradVelocityCost

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad

/-- The retracted spin map has a bounded differential on the whole coordinate space. -/
theorem exists_fderiv_spinAt_le {d : ℕ} (χ : PassProfile (1/32) (1/16)) {τ : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (T : Amb (d+1)) (e : Amb d →ₗᵢ[ℝ] Amb (d+1)) :
    Differentiable ℝ (fun y => spinAt T e (cutCoord χ τ y)) ∧
      ∃ K : ℝ, ∀ y, ‖fderiv ℝ (fun y => spinAt T e (cutCoord χ τ y)) y‖ ≤ K := by
  set h := fun y : Amb d => spinAt T e (cutCoord χ τ y) with hh
  have hc : ContDiff ℝ (↑(⊤ : ℕ∞)) (cutCoord (d := d) χ τ) :=
    ConditionalLocalMinimum.cutCoord_smooth χ hτ
  have hne (y : Amb d) : 1 - ‖cutCoord χ τ y‖ ^ 2 ≠ 0 := by
    have h1 : ‖cutCoord χ τ y‖ ≤ τ / 16 := ConditionalLocalMinimum.cutCoord_bound χ hτ y
    have h2 : ‖cutCoord χ τ y‖ ^ 2 ≤ (1 / 16) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
    have h3 : (1 / 16 : ℝ) ^ 2 < 1 := by norm_num
    exact (sub_pos.mpr (h2.trans_lt h3)).ne'
  have hs : ContDiff ℝ (↑(⊤ : ℕ∞)) h := by
    refine (((contDiff_const.sub (hc.norm_sq ℝ)).sqrt hne).smul contDiff_const).add ?_
    exact e.toContinuousLinearMap.contDiff.comp hc
  have hsupp : HasCompactSupport (fun y => h y - T) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Amb d) (τ / 16)) fun y hy => ?_
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
    have h0 : cutCoord χ τ y = 0 := by
      rw [cutCoord, χ.zero _ ((le_div_iff₀ hτ).mpr (by linarith)), zero_smul]
    simp [hh, spinAt, h0]
  have hd : Differentiable ℝ h := hs.differentiable (by simp)
  obtain ⟨K, hK⟩ := (hsupp.fderiv ℝ).exists_bound_of_continuous
    ((hs.sub contDiff_const).continuous_fderiv (by simp))
  refine ⟨hd, K, fun y => ?_⟩
  have := hK y
  rwa [fderiv_sub_const] at this

/-- The pair form on ambient arrays. -/
@[expose] noncomputable def pairA {R n : ℕ} [NeZero R] (W : Matrix (Site R R) (Site R R) ℝ)
    (p v : Site R R → Amb n) : ℝ :=
  (∑ x, ∑ y, W x y * area (v x) (p y - p x)) / 2

/-- The edge form on ambient arrays. -/
@[expose] noncomputable def edgeA {R n : ℕ} [NeZero R] (p v : Site R R → Amb n) : ℝ :=
  ∑ x, ∑ y, if siteDist x y = 1 then ‖Bg.spinProj (p x) (v y - v x)‖ ^ 2 else 0

/-- The chord form on ambient arrays. -/
@[expose] noncomputable def chordA {R n : ℕ} [NeZero R] (p v : Site R R → Amb n) : ℝ :=
  ∑ x, edgeVariation p x ^ Compact.p * ‖v x‖ ^ 2

section Continuity

variable {R n : ℕ} [NeZero R]

theorem continuous_pairA (W : Matrix (Site R R) (Site R R) ℝ) :
    Continuous fun z : (Site R R → Amb n) × (Site R R → Amb n) => pairA W z.1 z.2 := by
  unfold pairA area
  fun_prop

theorem continuous_edgeA :
    Continuous fun z : (Site R R → Amb n) × (Site R R → Amb n) => edgeA z.1 z.2 := by
  unfold edgeA Bg.spinProj
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => ?_
  split_ifs
  · fun_prop
  · exact continuous_const

theorem continuous_chordA :
    Continuous fun z : (Site R R → Amb n) × (Site R R → Amb n) => chordA z.1 z.2 := by
  refine continuous_finsetSum _ fun x _ => Continuous.mul ?_ (by fun_prop)
  refine Continuous.rpow_const ?_ fun _ => .inr (by norm_num [Compact.p])
  refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun y _ => ?_)
  split_ifs
  · fun_prop
  · exact continuous_const

end Continuity

section Bounds

variable {R n : ℕ} [NeZero R] (q : Config (Site R R) n) (v : Site R R → Amb n)

omit [NeZero R] in
private theorem spin_sub_le (x y : Site R R) : ‖(q y : Amb n) - q x‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [Tools.spin_norm, Tools.spin_norm]
  norm_num

private theorem sq_le_countSq (x : Site R R) : ‖v x‖ ^ 2 ≤ countSq v :=
  Finset.single_le_sum (f := fun x => ‖v x‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)

theorem abs_pairA_le (W : Matrix (Site R R) (Site R R) ℝ) :
    |pairA W (Bg.ambientConfig q) v| ≤ 2 * (∑ x, ∑ y, |W x y|) * countSq v := by
  have h (x y : Site R R) :
      |W x y * area (v x) ((q y : Amb n) - q x)| ≤ |W x y| * (4 * countSq v) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have ha : 0 ≤ area (v x) ((q y : Amb n) - q x) := by
      have h := pow_le_pow_left₀ (abs_nonneg _)
        (abs_real_inner_le_norm (v x) ((q y : Amb n) - q x)) 2
      rw [sq_abs, mul_pow] at h
      unfold area
      linarith
    rw [abs_of_nonneg ha]
    have h1 : area (v x) ((q y : Amb n) - q x) ≤ ‖v x‖ ^ 2 * ‖(q y : Amb n) - q x‖ ^ 2 := by
      unfold area
      linarith [sq_nonneg (inner ℝ (v x) ((q y : Amb n) - q x))]
    have h2 : ‖(q y : Amb n) - q x‖ ^ 2 ≤ 4 :=
      (pow_le_pow_left₀ (norm_nonneg _) (spin_sub_le q x y) 2).trans_eq (by norm_num)
    refine h1.trans ?_
    rw [mul_comm 4]
    exact mul_le_mul (sq_le_countSq v x) h2 (sq_nonneg _)
      ((sq_nonneg _).trans (sq_le_countSq v x))
  have hs : |∑ x, ∑ y, W x y * area (v x) ((q y : Amb n) - q x)| ≤
      (∑ x, ∑ y, |W x y|) * (4 * countSq v) := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => h x y)
  change |(∑ x, ∑ y, W x y * area (v x) ((q y : Amb n) - q x)) / 2| ≤ _
  rw [abs_div, abs_two]
  linarith

theorem abs_edgeA_le :
    |edgeA (Bg.ambientConfig q) v| ≤
      (∑ _x : Site R R, ∑ _y : Site R R, (4 : ℝ)) * countSq v := by
  have h (x y : Site R R) :
      (if siteDist x y = 1 then ‖Bg.spinProj (q x : Amb n) (v y - v x)‖ ^ 2 else 0) ≤
        4 * countSq v := by
    have h0 : 0 ≤ countSq v := (sq_nonneg _).trans (sq_le_countSq v x)
    split_ifs
    · have h1 : ‖Bg.spinProj (q x : Amb n) (v y - v x)‖ ^ 2 ≤ (‖v y‖ + ‖v x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          ((Tools.spinProj_norm_le _ _).trans (norm_sub_le _ _)) 2
      nlinarith [sq_le_countSq v x, sq_le_countSq v y, sq_nonneg (‖v y‖ - ‖v x‖)]
    · linarith
  have h0 : 0 ≤ edgeA (Bg.ambientConfig q) v :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by split_ifs <;> positivity
  rw [abs_of_nonneg h0, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun y _ => h x y

theorem abs_chordA_le :
    |chordA (Bg.ambientConfig q) v| ≤
      Real.sqrt (∑ _y : Site R R, (4 : ℝ)) ^ Compact.p * countSq v := by
  have hp : (0 : ℝ) ≤ Compact.p := by norm_num [Compact.p]
  have hev (x : Site R R) : edgeVariation (Bg.ambientConfig q) x ≤
      Real.sqrt (∑ _y : Site R R, (4 : ℝ)) := by
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun y _ => ?_)
    split_ifs
    · exact (pow_le_pow_left₀ (norm_nonneg _) (spin_sub_le q x y) 2).trans_eq (by norm_num)
    · norm_num
  have h0 (x : Site R R) : 0 ≤ edgeVariation (Bg.ambientConfig q) x := Real.sqrt_nonneg _
  have hnn : 0 ≤ chordA (Bg.ambientConfig q) v := Finset.sum_nonneg fun x _ =>
    mul_nonneg (Real.rpow_nonneg (h0 x) _) (sq_nonneg _)
  rw [abs_of_nonneg hnn, countSq, Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (h0 x) (hev x) hp) (sq_nonneg _)

end Bounds

variable {g : Grid} {d : ℕ}

/-- The two parts of the metric of the lifted velocity of a square integrable response are
integrable. -/
theorem integrable_parts (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
    (w : g.Y → Amb (d+1)) (u : EuclidCoords g.X d → EuclidCoords g.X d)
    (μ : Measure (EuclidCoords g.X d)) [IsFiniteMeasure μ] (hum : Measurable u)
    (hu : ∀ c, MemLp (fun z => u z c) 2 μ)
    (hτ : 0 < D.tests.τ) (hτ1 : D.tests.τ ≤ 1) (hE : Stiff.IsFrame (D.pred V) E)
    (hq : ∀ z x, ‖D.q V E z x‖ = 1)
    (W : Matrix g.X g.X ℝ) (Kvel : ℝ) :
    Integrable (fun z => (∑ x, rowMass W x * ‖Grad.liftVelocity D V E w u z x‖ ^ 2) +
      normalizedExtension (fun q => pairForm W q (Grad.liftVelocity D V E w u z))
        (D.q V E z)) μ ∧
    Integrable (fun z => normalizedExtension (fun q =>
      Kvel * edgeForm q (Grad.liftVelocity D V E w u z) +
        chordForm q (Grad.liftVelocity D V E w u z)) (D.q V E z)) μ := by
  have hu' : MemLp u 2 μ := MeasureTheory.memLp_pi_iff.mpr hu
  -- one site of the velocity
  have site (x : g.X) : Measurable (fun z => D.q V E z x) ∧
      Measurable (fun z => Grad.liftVelocity D V E w u z x) ∧
      MemLp (fun z => Grad.liftVelocity D V E w u z x) 2 μ := by
    obtain ⟨e, he⟩ := (hE x).2.1
    obtain ⟨hdiff, K, hK⟩ := exists_fderiv_spinAt_le D.trunc hτ hτ1 (D.pred V x) e
    set h := fun y : Amb d => spinAt (D.pred V x) e (cutCoord D.trunc D.tests.τ y) with hh
    let π : EuclidCoords g.X d →L[ℝ] Amb d :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (x, a))
    have hqx : (fun z => D.q V E z x) = h ∘ π := by
      funext z
      change spinAt (D.pred V x) (E x) (cutCoord D.trunc D.tests.τ (euclidSite z x)) = _
      rw [he]
      rfl
    have hqd : Differentiable ℝ (fun z => D.q V E z x) := hqx ▸ hdiff.comp π.differentiable
    have hqm : Measurable (fun z => D.q V E z x) := hqd.continuous.measurable
    have hf (z : EuclidCoords g.X d) :
        ‖fderiv ℝ (fun z => D.q V E z x) z (u z)‖ ≤ (K * ‖π‖) * ‖u z‖ := by
      have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
      refine (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [hqx, fderiv_comp z (hdiff _) π.differentiableAt, ContinuousLinearMap.fderiv]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _))
    have hm1 : Measurable (fun z => frameVelocity D V w x (D.q V E z x)) :=
      (frameVelocity D V w x).continuous.measurable.comp hqm
    have hm2 : Measurable (fun z => fderiv ℝ (fun z => D.q V E z x) z (u z)) := by
      have happ : Continuous (fun a : (EuclidCoords g.X d →L[ℝ] Amb (d+1)) ×
          EuclidCoords g.X d => a.1 a.2) := isBoundedBilinearMap_apply.continuous
      exact happ.measurable.comp ((measurable_fderiv ℝ _).prodMk hum)
    have h1 : MemLp (fun z => frameVelocity D V w x (D.q V E z x)) 2 μ := by
      refine MemLp.of_bound hm1.aestronglyMeasurable ‖frameVelocity D V w x‖ (ae_of_all _ ?_)
      intro z
      refine (ContinuousLinearMap.le_opNorm _ _).trans_eq ?_
      rw [hq z x, mul_one]
    have h2 : MemLp (fun z => fderiv ℝ (fun z => D.q V E z x) z (u z)) 2 μ :=
      hu'.of_le_mul hm2.aestronglyMeasurable (ae_of_all _ hf)
    exact ⟨hqm, hm1.add hm2, h1.add h2⟩
  set v := Grad.liftVelocity D V E w u with hv
  have hvm : Measurable v := Measurable.of_eval fun x => (site x).2.1
  have hpm : Measurable (D.q V E) := Measurable.of_eval fun x => (site x).1
  have hS : Integrable (fun z => countSq (v z)) μ :=
    integrable_finsetSum _ fun x _ => (site x).2.2.integrable_norm_pow two_ne_zero
  let Q (z : EuclidCoords g.X d) : Config g.X (d+1) :=
    fun x => ⟨D.q V E z x, mem_sphere_zero_iff_norm.mpr (hq z x)⟩
  have hQ (z : EuclidCoords g.X d) : D.q V E z = Bg.ambientConfig (Q z) := rfl
  have hext (F : Config g.X (d+1) → ℝ) (z : EuclidCoords g.X d) :
      normalizedExtension F (D.q V E z) = F (Q z) :=
    CompactLocalCentres.normalizedExtension_coe F (Q z)
  have hpair (z : EuclidCoords g.X d) :
      normalizedExtension (fun q => pairForm W q (v z)) (D.q V E z) =
        pairA W (D.q V E z) (v z) := (hext _ z).trans rfl
  have hec (z : EuclidCoords g.X d) :
      normalizedExtension (fun q => Kvel * edgeForm q (v z) + chordForm q (v z)) (D.q V E z) =
        Kvel * edgeA (D.q V E z) (v z) + chordA (D.q V E z) (v z) := (hext _ z).trans rfl
  simp only [hpair, hec]
  have hcomp (F : (g.X → Amb (d+1)) × (g.X → Amb (d+1)) → ℝ) (hF : Continuous F) :
      Measurable (fun z => F (D.q V E z, v z)) := hF.measurable.comp (hpm.prodMk hvm)
  constructor
  · refine (hS.const_mul ((∑ x, |rowMass W x|) + 2 * ∑ x, ∑ y, |W x y|)).mono' ?_
      (ae_of_all _ fun z => ?_)
    · refine (Measurable.add ?_ (hcomp _ (continuous_pairA W))).aestronglyMeasurable
      exact Finset.measurable_sum _ fun x _ =>
        ((site x).2.1.norm.pow_const 2).const_mul _
    · rw [Real.norm_eq_abs, add_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v z x‖)]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
          (f := fun x => ‖v z x‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)) (abs_nonneg _)
      · exact abs_pairA_le (Q z) (v z) W
  · refine (hS.const_mul (|Kvel| * (∑ _x : g.X, ∑ _y : g.X, (4 : ℝ)) +
        Real.sqrt (∑ _y : g.X, (4 : ℝ)) ^ Compact.p)).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (((hcomp _ continuous_edgeA).const_mul _).add
        (hcomp _ continuous_chordA)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, add_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_ (abs_chordA_le (Q z) (v z)))
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_edgeA_le (Q z) (v z)) (abs_nonneg _)

end SigmaModel.GradVelocityCost
