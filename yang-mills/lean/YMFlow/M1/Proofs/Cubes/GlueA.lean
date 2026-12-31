module

public import YMFlow.M1.Proofs.Cubes.GlueC
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc13

/-!
# Cubes: the choice of the reference field on the faces, and `𝒵₀ > 0`

Averaging over `W` the integral of `1_{𝒢₀} e^{-S_{Y₀}} ∏_{f ∈ Fc} 1{|V_f W_f⁻¹| ≤ r}` gives
`𝒵₀ Haar{|v| ≤ r}^{|Fc|}`; for a `W` above the average pick `V⁰` in the support; then
`|V_f V⁰_f⁻¹| ≤ 2r` on the support, so `∫ 1_𝒞 e^{-S_{Y₀}} ≥ 𝒵₀ Haar{|v| ≤ r}^{|Fc|}` for the class `𝒞`
of `V⁰` with `ρ = 2r`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M1.Cubes

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- `1_{𝒢₀} e^{-S_{Y₀}}`. -/
def afun (F : Flow K) (m : ℕ) (hm : F.Def m) (R : ℕ) (V : Field (Torus (F.side m)) (SU N)) : ℝ≥0∞ :=
  (F.G0 m hm R).indicator (fun V => ENNReal.ofReal (Real.exp (-F.SY0 m hm R V))) V

theorem measurable_afun {F : Flow K} {m : ℕ} {hm : F.Def m} (hS : Continuous (F.S m hm)) (R : ℕ) :
    Measurable (afun F m hm R) := by
  unfold afun
  refine Measurable.indicator ?_ (Lib.Misc.isClosed_G0 F m hm R).measurableSet
  exact ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.comp (Lib.Misc.continuous_SY0 hS R).neg).measurable

theorem ofReal_Z0 {F : Flow K} {m : ℕ} {hm : F.Def m} (hS : Continuous (F.S m hm)) (R : ℕ) :
    ENNReal.ofReal (F.Z0 m hm R) = ∫⁻ V, afun F m hm R V ∂haarField (F.side m) := by
  have hg : Continuous fun V : Field (Torus (F.side m)) (SU N) => Real.exp (-F.SY0 m hm R V) :=
    Real.continuous_exp.comp (Lib.Misc.continuous_SY0 hS R).neg
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hint : Integrable (fun V => Real.exp (-F.SY0 m hm R V))
      ((haarField (N := N) (F.side m)).restrict (F.G0 m hm R)) :=
    Integrable.of_bound hg.measurable.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => hC x trivial)
  unfold Flow.Z0 afun
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le),
    lintegral_indicator (Lib.Misc.isClosed_G0 F m hm R).measurableSet]

theorem dist_symm (hinv : ∀ V : SU N, absSU V⁻¹ = absSU V) (a b : SU N) :
    absSU (a * b⁻¹) = absSU (b * a⁻¹) := by
  rw [← hinv (a * b⁻¹), mul_inv_rev, inv_inv]

theorem dist_trans (hprod : ∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W) (a b c : SU N) :
    absSU (a * c⁻¹) ≤ absSU (a * b⁻¹) + absSU (b * c⁻¹) := by
  have e : a * c⁻¹ = (a * b⁻¹) * (b * c⁻¹) := by group
  rw [e]; exact hprod _ _

/-- The average over `W` of the face indicators. -/
theorem lintegral_faces (hinv : ∀ V : SU N, absSU V⁻¹ = absSU V)
    (hright : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) {L : ℕ+} (R : ℕ)
    (V : Field (Torus L) (SU N)) (r : ℝ) :
    ∫⁻ W, ∏ f ∈ faceSet R, Set.indicator {x : SU N | absSU x ≤ r} (fun _ => (1 : ℝ≥0∞))
      (V f * (W f)⁻¹) ∂haarField L = haarSU N {v | absSU v ≤ r} ^ (faceSet (L := L) R).card := by
  classical
  set c : Link (Torus L) → Field (Torus L) (SU N) → ℝ≥0∞ := fun f W =>
    if f ∈ faceSet R then Set.indicator {x : SU N | absSU (x * (V f)⁻¹) ≤ r}
      (fun _ => (1 : ℝ≥0∞)) (W f) else 1 with hc
  have hpt : ∀ W : Field (Torus L) (SU N), ∏ f ∈ faceSet R, Set.indicator {x : SU N | absSU x ≤ r}
      (fun _ => (1 : ℝ≥0∞)) (V f * (W f)⁻¹) = ∏ f, c f W := by
    intro W
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun f => f ∈ faceSet R)]
    have h1 : ∏ f ∈ Finset.univ.filter (fun f => f ∉ faceSet R), c f W = 1 :=
      Finset.prod_eq_one fun f hf => by simp [hc, (Finset.mem_filter.1 hf).2]
    rw [h1, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.prod_congr rfl fun f hf => ?_
    simp only [hc, if_pos hf]
    have : absSU (V f * (W f)⁻¹) = absSU (W f * (V f)⁻¹) := dist_symm hinv _ _
    by_cases h : absSU (W f * (V f)⁻¹) ≤ r
    · rw [Set.indicator_of_mem (s := {x : SU N | absSU x ≤ r}) (show V f * (W f)⁻¹ ∈ _ from
        (by simp only [Set.mem_setOf_eq]; rw [this]; exact h)),
        Set.indicator_of_mem (s := {x : SU N | absSU (x * (V f)⁻¹) ≤ r}) (show W f ∈ _ from h)]
    · rw [Set.indicator_of_notMem (s := {x : SU N | absSU x ≤ r}) (show V f * (W f)⁻¹ ∉ _ from
        (by simp only [Set.mem_setOf_eq]; rw [this]; exact h)),
        Set.indicator_of_notMem (s := {x : SU N | absSU (x * (V f)⁻¹) ≤ r}) (show W f ∉ _ from h)]
  simp only [hpt]
  have hm : ∀ f, Measurable[Lib.Misc.sigLinks ({f} : Set (Link (Torus L)))] (c f) := by
    intro f
    by_cases hf : f ∈ faceSet R
    · have e1 : c f = fun W => Set.indicator {x : SU N | absSU (x * (V f)⁻¹) ≤ r}
          (fun _ => (1 : ℝ≥0∞)) (W f) := by funext W; simp only [hc, if_pos hf]
      rw [e1]
      exact (measurable_const.indicator (measurableSet_le (measurable_dist (V f))
        measurable_const)).comp (Lib.Misc.measurable_coord_sig (Set.mem_singleton f))
    · have e1 : c f = fun _ => 1 := by funext W; simp only [hc, if_neg hf]
      rw [e1]; exact measurable_const
  rw [Lib.Misc.lintegral_prod_blocks (fun f => ({f} : Set (Link (Torus L))))
    (fun a b hab => Set.disjoint_singleton.2 hab) c hm]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun f => f ∈ faceSet R)]
  have h1 : ∏ f ∈ Finset.univ.filter (fun f => f ∉ faceSet R), ∫⁻ W, c f W ∂haarField L = 1 :=
    Finset.prod_eq_one fun f hf => by
      simp [hc, (Finset.mem_filter.1 hf).2]
  rw [h1, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hcf : ∀ f ∈ faceSet R, ∫⁻ W, c f W ∂haarField L = haarSU N {v | absSU v ≤ r} := by
    intro f hf
    simp only [hc, if_pos hf]
    exact lintegral_ball hright f (V f) r
  rw [Finset.prod_congr rfl hcf, Finset.prod_const]

/-- `∏_{f ∈ Fc} 1{|V_f W_f⁻¹| ≤ r}`. -/
def faceInd {L : ℕ+} (R : ℕ) (r : ℝ) (W V : Field (Torus L) (SU N)) : ℝ≥0∞ :=
  ∏ f ∈ faceSet R, Set.indicator {x : SU N | absSU x ≤ r} (fun _ => (1 : ℝ≥0∞)) (V f * (W f)⁻¹)

theorem measurable_faceInd {L : ℕ+} (R : ℕ) (r : ℝ) :
    Measurable fun p : Field (Torus L) (SU N) × Field (Torus L) (SU N) => faceInd R r p.1 p.2 := by
  unfold faceInd
  refine Finset.measurable_prod _ fun f _ => ?_
  refine (measurable_const.indicator (measurableSet_le Lib.Misc.continuous_absSU.measurable
    measurable_const)).comp ?_
  exact (((continuous_apply f).comp continuous_snd).mul
    (((continuous_apply f).comp continuous_fst).inv)).measurable

theorem measurable_faceInd_left {L : ℕ+} (R : ℕ) (r : ℝ) (V : Field (Torus L) (SU N)) :
    Measurable fun W : Field (Torus L) (SU N) => faceInd R r W V := by
  unfold faceInd
  refine Finset.measurable_prod _ fun f _ => ?_
  refine (measurable_const.indicator (measurableSet_le Lib.Misc.continuous_absSU.measurable
    measurable_const)).comp ?_
  exact (continuous_const.mul ((continuous_apply f).inv)).measurable

theorem lintegral_afun_faceInd (hinv : ∀ V : SU N, absSU V⁻¹ = absSU V)
    (hright : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N)
    (F : Flow K) (m : ℕ) (hm : F.Def m) (hS : Continuous (F.S m hm)) (R : ℕ) (r : ℝ) :
    ∫⁻ W, ∫⁻ V, afun F m hm R V * faceInd R r W V ∂haarField (F.side m) ∂haarField (F.side m) =
      ENNReal.ofReal (F.Z0 m hm R) *
        haarSU N {v | absSU v ≤ r} ^ (faceSet (L := F.side m) R).card := by
  have hj : Measurable fun p : Field (Torus (F.side m)) (SU N) × Field (Torus (F.side m)) (SU N) =>
      afun F m hm R p.2 * faceInd R r p.1 p.2 :=
    ((measurable_afun hS R).comp measurable_snd).mul (measurable_faceInd R r)
  rw [lintegral_lintegral_swap hj.aemeasurable]
  have : ∀ V, ∫⁻ W, afun F m hm R V * faceInd R r W V ∂haarField (F.side m) =
      afun F m hm R V * haarSU N {v | absSU v ≤ r} ^ (faceSet (L := F.side m) R).card := by
    intro V
    rw [lintegral_const_mul _ (measurable_faceInd_left R r V)]
    congr 1
    exact lintegral_faces hinv hright R V r
  simp only [this]
  rw [lintegral_mul_const _ (measurable_afun hS R), ofReal_Z0 hS R]

/-- The choice of `V⁰`. -/
theorem exists_ref (hprod : ∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W)
    (hinv : ∀ V : SU N, absSU V⁻¹ = absSU V)
    (hright : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N)
    (F : Flow K) (m : ℕ) (hm : F.Def m) (hS : Continuous (F.S m hm)) (R : ℕ) {r : ℝ}
    (hpos : 0 < ENNReal.ofReal (F.Z0 m hm R) *
      haarSU N {v | absSU v ≤ r} ^ (faceSet (L := F.side m) R).card) :
    ∃ V0 ∈ F.G0 m hm R, ENNReal.ofReal (F.Z0 m hm R) *
      haarSU N {v | absSU v ≤ r} ^ (faceSet (L := F.side m) R).card ≤
        ∫⁻ V, gfun F m hm R V0 (2 * r) V ∂haarField (F.side m) := by
  set Φ : Field (Torus (F.side m)) (SU N) → ℝ≥0∞ :=
    fun W => ∫⁻ V, afun F m hm R V * faceInd R r W V ∂haarField (F.side m) with hΦ
  have hav := lintegral_afun_faceInd hinv hright F m hm hS R r
  have hfin : ∫⁻ W, Φ W ∂haarField (F.side m) ≠ ∞ := by
    rw [hav]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (measure_ne_top _ _))
  obtain ⟨W, hW⟩ := exists_lintegral_le hfin
  rw [hav] at hW
  have hΦpos : Φ W ≠ 0 := (lt_of_lt_of_le hpos hW).ne'
  obtain ⟨V0, hV0⟩ : ∃ V0, afun F m hm R V0 * faceInd R r W V0 ≠ 0 := by
    by_contra h
    push Not at h
    apply hΦpos
    simp only [hΦ, h, lintegral_zero]
  have hV0G : V0 ∈ F.G0 m hm R := by
    by_contra h
    apply hV0
    simp only [afun, Set.indicator_of_notMem h, zero_mul]
  have hV0f : ∀ f ∈ faceSet R, absSU (V0 f * (W f)⁻¹) ≤ r := by
    intro f hf
    by_contra h
    apply hV0
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero hf ?_)
    exact Set.indicator_of_notMem (s := {x : SU N | absSU x ≤ r}) h _
  refine ⟨V0, hV0G, hW.trans (lintegral_mono fun V => ?_)⟩
  by_cases hz : afun F m hm R V * faceInd R r W V = 0
  · rw [hz]; exact bot_le
  have hVG : V ∈ F.G0 m hm R := by
    by_contra h
    apply hz
    simp only [afun, Set.indicator_of_notMem h, zero_mul]
  have hVf : ∀ f ∈ faceSet R, absSU (V f * (W f)⁻¹) ≤ r := by
    intro f hf
    by_contra h
    apply hz
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero hf ?_)
    exact Set.indicator_of_notMem (s := {x : SU N | absSU x ≤ r}) h _
  have hcls : V ∈ faceCls F m hm R V0 (2 * r) := by
    refine ⟨hVG, fun f hf => ?_⟩
    have h1 := dist_trans hprod (V f) (W f) (V0 f)
    rw [dist_symm hinv (W f) (V0 f)] at h1
    linarith [hVf f hf, hV0f f hf]
  have hind1 : faceInd R r W V ≤ 1 := Finset.prod_le_one' fun f _ => Set.indicator_le_self' (by simp) _
  calc afun F m hm R V * faceInd R r W V ≤ afun F m hm R V * 1 := mul_le_mul_right hind1 _
    _ = gfun F m hm R V0 (2 * r) V := by
        rw [mul_one]
        simp only [afun, gfun, Set.indicator_of_mem hVG, Set.indicator_of_mem hcls]

end YMFlow.M1.Cubes
