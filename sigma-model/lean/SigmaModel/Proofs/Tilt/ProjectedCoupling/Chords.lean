module

public import SigmaModel.Statements.Cal.Bonds
public import SigmaModel.Statements.Bg.Laws.TotalVariation
public import SigmaModel.Proofs.Tilt.ProjectedCoupling.Lp
import SigmaModel.Proofs.Tilt.PathGain.Variation
import SigmaModel.Proofs.Tools.SphereBasics.Geometry

/-!
# Parent-child chords under a restarted law, and their transfer by total variation

Support for `TiltProjectedCoupling` (P2:L5640): the bond bounds of `CalBonds` as moments of the
parent-child chords, and the change of a bounded window test from a law to one close to it in
total variation.
-/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff
open scoped ENNReal NNReal

namespace SigmaModel.TiltProjectedCoupling

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {E : Cal.Reference D true}

private theorem measurable_spin (m : Fin (s.J+1)) (y : s.LevelSite true m) :
    Measurable fun z : Cal.Run s true => (z.v m y : Amb s.n) :=
  measurable_subtype_coe.comp ((measurable_pi_apply y).comp
    ((measurable_pi_apply m).comp measurable_fst.snd))

/-- The bond norm of spins is at most two. -/
theorem bondLp_le_two (w : Fin (s.J+1)) (μ : Measure (Cal.Run s true))
    [IsProbabilityMeasure μ] (q : ℝ≥0) : Cal.bondLp true w hs μ q ≤ 2 := by
  have := s.levelNeZero hs true w
  refine Real.iSup_le (fun e => ?_) zero_le_two
  refine ENNReal.toReal_le_of_le_ofReal zero_le_two ?_
  have hm : Measurable fun z : Cal.Run s true => chord (z.v w) e := by
    unfold chord
    exact ((measurable_spin w _).sub (measurable_spin w _)).norm
  refine (eLpNorm_le_of_ae_bound hm.aestronglyMeasurable (C := 2)
    (ae_of_all _ fun z => ?_)).trans ?_
  · rw [chord, Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (le_of_eq (by
      rw [Tools.spin_norm, Tools.spin_norm, one_add_one_eq_two]))
  · rw [measure_univ, ENNReal.one_rpow, one_mul]

/-- The parent-child chords of a restarted law, from the two conclusions of `CalBonds`. -/
theorem restart_chord (w : Fin (s.J+1)) (μ : Measure (Cal.Run s true))
    [IsProbabilityMeasure μ] (q : ℝ) (C : ℝ) (hC : 0 < C) (l : Fin s.J)
    (hbond : Cal.bondLp true l.succ hs μ q.toNNReal ≤ C*spinNoise (D.b l.succ.val) +
      (1/2 : ℝ)^(w.val - l.succ.val) * Cal.bondLp true w hs μ q.toNNReal)
    (hchord : let g := s.grid hs true l
      Cal.fieldLpLe μ q.toNNReal (fun z (x : g.X) =>
        (z.v l.castSucc x : Amb s.n) - (z.v l.succ (g.index x) : Amb s.n))
        (C*(spinNoise (D.b (l.val+1 : ℕ)) + Cal.bondLp true l.succ hs μ q.toNNReal)))
    (T gl g S : ℝ) (hT : (1/2 : ℝ)^(w.val - l.succ.val) ≤ T * gl) (hT0 : 0 ≤ T)
    (hgl : spinNoise (D.b l.succ.val) = gl) (hgl0 : 0 ≤ gl) (hS : gl ≤ S * g)
    (x : (s.grid hs true l).X) :
    Lpb μ q (fun z => ‖(z.v l.castSucc x : Amb s.n) -
        (z.v l.succ ((s.grid hs true l).index x) : Amb s.n)‖)
      (C*(1 + C + 2*T)*S * g) := by
  have h2 := bondLp_le_two (hs := hs) w μ q.toNNReal
  have h20 : 0 ≤ Cal.bondLp true w hs μ q.toNNReal := by
    have := s.levelNeZero hs true w
    exact Real.iSup_nonneg fun e => ENNReal.toReal_nonneg
  have hbl : Cal.bondLp true l.succ hs μ q.toNNReal ≤ (C + 2*T) * gl := by
    refine hbond.trans ?_
    rw [hgl]
    have h1 := mul_le_mul hT h2 h20 (mul_nonneg hT0 hgl0)
    nlinarith
  have hx := hchord x
  have hbound : C*(spinNoise (D.b (l.val+1 : ℕ)) + Cal.bondLp true l.succ hs μ q.toNNReal) ≤
      C*(1 + C + 2*T)*S * g := by
    have e : spinNoise (D.b (l.val+1 : ℕ)) = gl := by rw [← hgl, Fin.val_succ]
    rw [e]
    have h3 : 0 ≤ C*(1 + C + 2*T) := mul_nonneg hC.le (by linarith)
    calc C*(gl + Cal.bondLp true l.succ hs μ q.toNNReal) ≤ C*(gl + (C + 2*T) * gl) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hbl) hC.le
      _ = C*(1 + C + 2*T) * gl := by ring
      _ ≤ C*(1 + C + 2*T) * (S*g) := mul_le_mul_of_nonneg_left hS h3
      _ = _ := by ring
  have hm : Measurable fun z : Cal.Run s true => (z.v l.castSucc x : Amb s.n) -
      (z.v l.succ ((s.grid hs true l).index x) : Amb s.n) :=
    (measurable_spin l.castSucc x).sub (measurable_spin l.succ _)
  refine ⟨hm.norm, fun _ => norm_nonneg _, ?_⟩
  · rw [eLpNorm_norm _ hm.aestronglyMeasurable]
    refine (ENNReal.le_ofReal_iff_toReal_le hx.1.ne ?_).mpr (hx.2.trans hbound)
    have h0 : 0 ≤ Cal.bondLp true l.succ hs μ q.toNNReal := by
      have := s.levelNeZero hs true l.succ
      exact Real.iSup_nonneg fun e => ENNReal.toReal_nonneg
    exact le_trans (mul_nonneg hC.le (add_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) h0))
      hbound

theorem tv_ne_top {X : Type*} [MeasurableSpace X] (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] : Bg.tv μ ν ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top μ Set.univ, measure_ne_top ν Set.univ⟩) ?_
  refine iSup₂_le fun A _ => add_le_add ?_ ?_
  · exact tsub_le_self.trans (measure_mono (Set.subset_univ _))
  · exact tsub_le_self.trans (measure_mono (Set.subset_univ _))

/-- Bounded window tests averaged over the anchors: their means under `U` are within twice the
total variation error of their means under `T0`, through `T`. -/
theorem sum_lintegral_le_of_tv {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    {W : ι → Type*} [∀ x, MeasurableSpace (W x)] (R : ∀ x, Ω → W x)
    (hR : ∀ x, Measurable (R x)) (Φ : ∀ x, W x → ℝ≥0∞) (hΦ : ∀ x, Measurable (Φ x))
    (B : ℝ≥0∞) (hB : ∀ x w, Φ x w ≤ B) (U T T0 : Measure Ω) [IsProbabilityMeasure U]
    [IsProbabilityMeasure T] [IsProbabilityMeasure T0] (A : ℝ≥0∞)
    (hA : ∀ x, ∫⁻ z, Φ x (R x z) ∂T0 ≤ A) (ε : ℝ)
    (hU : (∑ x, (Bg.tv (T.map (R x)) (U.map (R x))).toReal) / (Fintype.card ι : ℝ) ≤ ε)
    (h0 : (∑ x, (Bg.tv (T.map (R x)) (T0.map (R x))).toReal) / (Fintype.card ι : ℝ) ≤ ε) :
    ∑ x, ∫⁻ z, Φ x (R x z) ∂U ≤ (Fintype.card ι : ℝ≥0∞) * (A + 2 * (B * ENNReal.ofReal ε)) := by
  have hprob : ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (x : ι),
      IsProbabilityMeasure (μ.map (R x)) := fun μ _ x =>
    (Measure.isProbabilityMeasure_map_iff (hR x).aemeasurable).mpr inferInstance
  have hsum : ∀ (μ : Measure Ω) [IsProbabilityMeasure μ],
      (∑ x, (Bg.tv (T.map (R x)) (μ.map (R x))).toReal) / (Fintype.card ι : ℝ) ≤ ε →
      ∑ x, Bg.tv (T.map (R x)) (μ.map (R x)) ≤
        (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal ε := by
    intro μ _ h
    have hc : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have hfin : ∀ x, Bg.tv (T.map (R x)) (μ.map (R x)) ≠ ∞ := fun x => by
      have := hprob T x
      have := hprob μ x
      exact tv_ne_top _ _
    rw [div_le_iff₀ hc, mul_comm] at h
    have h' := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] at h'
    simpa only [ENNReal.ofReal_toReal (hfin _)] using h'
  have h1 : ∀ x, ∫⁻ z, Φ x (R x z) ∂U ≤ A + B * Bg.tv (T.map (R x)) (U.map (R x)) +
      B * Bg.tv (T.map (R x)) (T0.map (R x)) := by
    intro x
    have := hprob U x
    have := hprob T x
    have := hprob T0 x
    have a := TiltPathGain.lintegral_le_add_mul_tv (U.map (R x)) (T.map (R x)) (Φ x) B (hB x)
    have b := TiltPathGain.lintegral_le_add_mul_tv (T.map (R x)) (T0.map (R x)) (Φ x) B (hB x)
    have sym : Bg.tv (U.map (R x)) (T.map (R x)) = Bg.tv (T.map (R x)) (U.map (R x)) := by
      simp only [Bg.tv, add_comm]
    rw [sym] at a
    simp only [lintegral_map (hΦ x) (hR x)] at a b
    refine a.trans ?_
    refine (add_le_add (b.trans (add_le_add (hA x) le_rfl)) le_rfl).trans (le_of_eq ?_)
    ring
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl (hsum U hU)))
    (mul_le_mul' le_rfl (hsum T0 h0))).trans (le_of_eq ?_)
  ring

end SigmaModel.TiltProjectedCoupling
