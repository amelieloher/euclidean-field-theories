module

public import SigmaModel.Proofs.Tilt.PathGain.Growth
public import SigmaModel.Proofs.Tilt.PathGain.Windows
public import SigmaModel.Proofs.Tilt.PathGain.Variation
public import SigmaModel.Proofs.Bg.Laws.Variation.TotalVariation

/-! # Transfer of the TiltPathGain moment through joint windows (P2:L5721–5726) -/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltPathGain

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules}
  {E : Cal.Reference D true}

private theorem measurable_window_moment (ik : Fin (s.J+1)) (N : ℕ)
    (x : s.LevelSite true (Fin.last s.J)) (I : Finset (Fin s.J))
    (hlev : ∀ l ∈ I, ik ≤ l.castSucc) (y : ∀ l, s.LevelSite true l)
    (hread : ∀ (l : I) (z : s.LevelSite true l.val.castSucc),
      (s.grid hs true l.val).index z = y l.val.succ →
      z ∈ (anchorWindows hs ik N x).1 ⟨l.val.castSucc, hlev l.val l.property⟩)
    (q : ℝ) (M : ℝ≥0∞) :
    ∃ F : ((j : {j : Fin (s.J+1) // ik ≤ j}) →
        Config ((anchorWindows hs ik N x).1 j) s.n) ×
          Config (anchorWindows hs ik N x).2 s.n → ℝ≥0∞,
      Measurable F ∧ (∀ w, F w ≤ M) ∧ ∀ z,
        F ((anchorWindows hs ik N x).read E z) =
          min (ENNReal.ofReal (pathGain (hs := hs) r.φ I y z)^q) M := by
  classical
  let term (l : I) (v : Config ((anchorWindows hs ik N x).1
        ⟨l.val.castSucc, hlev l.val l.property⟩) s.n) : ℝ :=
    let g := s.grid hs true l.val
    ‖∑ z : g.X, if hz : g.index z = y l.val.succ then
        g.Q r.φ (y l.val.succ) z • (v ⟨z, hread l z hz⟩ : Amb s.n) else 0‖⁻¹
  have hterm (l : I) : Measurable (term l) := by
    unfold term
    apply Measurable.inv
    apply Measurable.norm
    refine Finset.measurable_fun_sum _ fun z _ => ?_
    split_ifs
    · fun_prop
    · exact measurable_const
  refine ⟨fun w => min ((ENNReal.ofReal (∏ l : I,
    term l (w.1 ⟨l.val.castSucc, hlev l.val l.property⟩)))^q) M, ?_,
      fun _ => min_le_right _ _, ?_⟩
  · refine Measurable.min ((Measurable.ennreal_ofReal ?_).pow_const q) measurable_const
    exact Finset.measurable_fun_prod _ fun l _ => (hterm l).comp
      ((measurable_pi_apply (⟨l.val.castSucc, hlev l.val l.property⟩ : {j // ik ≤ j})).comp
        measurable_fst)
  · intro z
    have he : (∏ l : I, term l (((anchorWindows hs ik N x).read E z).1
        ⟨l.val.castSucc, hlev l.val l.property⟩)) = pathGain (hs := hs) r.φ I y z := by
      unfold pathGain
      rw [← Finset.prod_coe_sort (f := fun l => runGain (hs := hs) r.φ l (y l.succ) z)]
      apply Finset.prod_congr rfl
      intro l _
      unfold term runGain gain Grid.mean
      dsimp only
      apply congrArg (fun v : Amb s.n => ‖v‖⁻¹)
      apply Finset.sum_congr rfl
      intro a _
      split_ifs with ha
      · rfl
      · simp [Grid.Q, Grid.raw, ha]
    simp only [he]

/-- A path moment is a bounded test of the joint window, on any law dominated by the reference. -/
theorem moment_le_of_joint_tv (hE : E.Valid r) {ik : Fin (s.J+1)} {N : ℕ}
    (x : s.LevelSite true (Fin.last s.J)) (I : Finset (Fin s.J))
    (hlev : ∀ l ∈ I, ik ≤ l.castSucc) (y : ∀ l, s.LevelSite true l)
    (hoff : ∀ l ∈ I, ∃ a ∈ offsetBox N, y l.succ = placed s.L (s.J-l.succ.val) x a)
    (q : ℝ) (hq : 0 ≤ q) (n : ℕ) (hn : I.card ≤ n)
    (S T : Measure (Cal.Run s true)) [IsProbabilityMeasure S] [IsProbabilityMeasure T]
    (hS : S ≪ E.P) (hT : T ≪ E.P) :
    let R := (anchorWindows hs ik N x).read E
    (∫⁻ z, ENNReal.ofReal (pathGain (hs := hs) r.φ I y z)^q ∂S) ≤
      (∫⁻ z, ENNReal.ofReal (pathGain (hs := hs) r.φ I y z)^q ∂T) +
        ENNReal.ofReal ((2 ^ n : ℝ)^q) * Bg.tv (S.map R) (T.map R) := by
  let R := (anchorWindows hs ik N x).read E
  let M : ℝ≥0∞ := ENNReal.ofReal ((2 ^ n : ℝ)^q)
  have hR : Measurable R := measurable_read_anchorWindows E ik N x
  have hread (l : I) (z : s.LevelSite true l.val.castSucc)
      (hz : (s.grid hs true l.val).index z = y l.val.succ) :
      z ∈ (anchorWindows hs ik N x).1 ⟨l.val.castSucc, hlev l.val l.property⟩ := by
    obtain ⟨a, ha, hy⟩ := hoff l l.property
    exact block_mem_anchorWindows ik N x l (hlev l l.property)
      (hE.1.2.2.2.2.2.2.2.2.1 true l).1 ha z (hz.trans hy)
  obtain ⟨F, hF, hM, hFR⟩ := measurable_window_moment (r := r) (E := E) ik N x I hlev y hread q M
  have hfactor (ρ : Measure (Cal.Run s true)) (hρ : ρ ≪ E.P) :
      (∫⁻ w, F w ∂ρ.map R) = ∫⁻ z, ENNReal.ofReal (pathGain (hs := hs) r.φ I y z)^q ∂ρ := by
    rw [lintegral_map hF hR]
    apply lintegral_congr_ae
    filter_upwards [pathGain_bound hE ρ hρ I y] with z hz
    rw [hFR]
    apply min_eq_left
    have hpow : (2 ^ I.card : ℝ) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    unfold M
    rw [← ENNReal.ofReal_rpow_of_nonneg (x := (2 : ℝ)^n) (by positivity) hq]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hz.trans hpow)) hq
  have := (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2
    (inferInstance : IsProbabilityMeasure S)
  have := (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2
    (inferInstance : IsProbabilityMeasure T)
  simpa only [hfactor S hS, hfactor T hT] using
    lintegral_le_add_mul_tv (S.map R) (T.map R) F M hM

/-- Average two finite total-variation errors for a uniformly bounded test. -/
theorem average_window_transfer {m : ℕ} (hm : 0 < m) (A V W : Fin m → ℝ≥0∞)
    (hVfin : ∀ a, V a ≠ ∞) (hWfin : ∀ a, W a ≠ ∞) {B M ε δ : ℝ}
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hδ : M * (ε + ε) ≤ δ)
    (hV : (∑ a, (V a).toReal) / m ≤ ε) (hW : (∑ a, (W a).toReal) / m ≤ ε)
    (hA : ∀ a, A a ≤ ENNReal.ofReal B + ENNReal.ofReal M * (V a + W a)) :
    (∑ a, A a) / (m : ℝ≥0∞) ≤ ENNReal.ofReal (B + δ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hsum : (∑ a, (B + M * ((V a).toReal + (W a).toReal))) ≤ (B+δ) * m := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Fintype.card_fin, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hv := (div_le_iff₀ hm').mp hV
    have hw := (div_le_iff₀ hm').mp hW
    have he := mul_le_mul_of_nonneg_left (add_le_add hv hw) hM
    nlinarith [mul_le_mul_of_nonneg_right hδ hm'.le]
  refine (ENNReal.div_le_iff (by exact_mod_cast hm.ne') (by simp)).mpr ?_
  calc
    ∑ a, A a ≤ ∑ a, ENNReal.ofReal (B + M * ((V a).toReal + (W a).toReal)) := by
      refine Finset.sum_le_sum fun a _ => (hA a).trans_eq ?_
      rw [ENNReal.ofReal_add hB (by positivity), ENNReal.ofReal_mul hM,
        ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (hVfin a), ENNReal.ofReal_toReal (hWfin a)]
    _ = ENNReal.ofReal (∑ a, (B + M * ((V a).toReal + (W a).toReal))) :=
      (ENNReal.ofReal_sum_of_nonneg fun a _ => by positivity).symm
    _ ≤ ENNReal.ofReal ((B+δ) * m) := ENNReal.ofReal_le_ofReal hsum
    _ = _ := by
      rw [mul_comm, ENNReal.ofReal_mul hm'.le, ENNReal.ofReal_natCast, mul_comm]

end SigmaModel.TiltPathGain
