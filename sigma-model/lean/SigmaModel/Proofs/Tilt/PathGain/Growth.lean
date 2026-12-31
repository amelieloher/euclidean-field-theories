module

public import SigmaModel.Statements.Tilt.PathTerm
public import SigmaModel.Statements.Tilt.GrowthAssembly
public import SigmaModel.Proofs.Cal.ForwardStage.ReferenceJoint

/-! # The gain of a restarted path for TiltPathGain (P2:L5434–5446, L5721–5724) -/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltPathGain

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules}
  {E : Cal.Reference D true}

theorem step_bounds {lo hi : Fin (s.J+1)} {l : Fin s.J} (hl : l ∈ stepsIn s lo hi) :
    lo.val ≤ l.val ∧ l.val < hi.val := by
  obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.mp hl).2
  exact ⟨h₁, by simpa [Fin.le_def] using h₂⟩

theorem steps_card (lo hi : Fin (s.J+1)) :
    (stepsIn s lo hi).card = hi.val - lo.val := by
  rw [← Nat.card_Ico]
  refine Finset.card_bij (fun l _ => l.val) (fun l hl => Finset.mem_Ico.mpr (step_bounds hl))
    (fun _ _ _ _ h => Fin.ext h) ?_
  intro n hn
  obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hn
  have hj := hi.isLt
  refine ⟨⟨n, by omega⟩, ?_, rfl⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁, h₂⟩

theorem measurable_pathGain (φ : ℝ → ℝ) (I : Finset (Fin s.J))
    (y : ∀ j, s.LevelSite true j) : Measurable (pathGain (hs := hs) φ I y) := by
  unfold pathGain runGain
  exact Finset.measurable_fun_prod _ fun l _ =>
    (measurable_gain _ _ _).comp (CalForwardStage.measurable_v l.castSucc)

theorem restart_reference (hE : E.Valid r) (i : Fin (s.J+1)) :
    E.restart i (E.P.map (Cal.Run.v i)) = E.P := by
  have := hE.2.2.2.1.1
  have := hE.2.2.2.1.2.2.2.2.2.2.1 i
  have hea := congrArg Measure.snd (hE.2.2.2.2.2.1.2.2.1 i)
  rw [Measure.snd_compProd] at hea
  unfold Cal.Reference.restart
  rw [← hea]
  exact (Measure.map_map measurable_snd
    ((CalForwardStage.measurable_v i).prodMk measurable_id)).trans Measure.map_id

theorem pathGain_bound (hE : E.Valid r) (S : Measure (Cal.Run s true)) (hS : S ≪ E.P)
    (I : Finset (Fin s.J)) (y : ∀ j, s.LevelSite true j) :
    ∀ᵐ z ∂S, pathGain (hs := hs) r.φ I y z ≤ 2^I.card := by
  classical
  have hsupport : ∀ l : Fin s.J, ∀ᵐ z ∂S,
      z.v l.castSucc ∈ Cal.levelSupport D r.t true l.castSucc := by
    intro l
    apply hS.ae_le
    exact (ae_map_iff (CalForwardStage.measurable_v l.castSucc).aemeasurable
      isClosed_closure.measurableSet).mp (CalForwardStage.ae_levelSupport hE l.castSucc)
  filter_upwards [ae_all_iff.mpr hsupport] with z hz
  unfold pathGain runGain
  calc
    _ ≤ ∏ l ∈ I, (fun _ : Fin s.J => (2 : ℝ)) l :=
      Finset.prod_le_prod₀ (fun l _ => GrowthAsm.gain_nonneg _ _ _ _)
        (fun l _ => GrowthAsm.gain_le_two r hE.1 l _ (hz l) _)
    _ = _ := Finset.prod_const _

theorem gain_moment_eq_of_prefix {lo hi : Fin (s.J+1)} {I : Finset (Fin s.J)}
    (hI : I ⊆ stepsIn s lo hi) (y : ∀ j, s.LevelSite true j) (q : ℝ) (φ : ℝ → ℝ)
    {S T : Measure (Cal.Run s true)}
    (h : S.map (Cal.Run.prefix hi) = T.map (Cal.Run.prefix hi)) :
    (∫⁻ z, ENNReal.ofReal (pathGain (hs := hs) φ I y z)^q ∂S) =
      ∫⁻ z, ENNReal.ofReal (pathGain (hs := hs) φ I y z)^q ∂T := by
  classical
  have hl (l : I) : l.val.castSucc ≤ hi := by
    have := (step_bounds (hI l.property)).2
    exact this.le
  let F : Cal.Prefix s true hi → ℝ≥0∞ := fun w =>
    ENNReal.ofReal (∏ l : I,
      gain (s.grid hs true l.val) φ (w.2 ⟨l.val.castSucc, hl l⟩) (y l.val.succ))^q
  have hF : Measurable F := by
    apply Measurable.pow_const
    apply Measurable.ennreal_ofReal
    exact Finset.measurable_fun_prod _ fun l _ => (measurable_gain _ _ _).comp
      ((measurable_pi_apply (⟨l.val.castSucc, hl l⟩ : {j // j ≤ hi})).comp measurable_snd)
  have hp : Measurable (Cal.Run.prefix (s := s) (ref := true) hi) := by
    unfold Cal.Run.prefix
    fun_prop
  have he (z : Cal.Run s true) :
      F (z.prefix hi) = ENNReal.ofReal (pathGain (hs := hs) φ I y z)^q := by
    change ENNReal.ofReal (∏ l : I, runGain (hs := hs) φ l.val (y l.val.succ) z)^q = _
    unfold pathGain
    rw [Finset.prod_coe_sort (f := fun l => runGain (hs := hs) φ l (y l.succ) z)]
  simpa only [lintegral_map hF hp, he] using congrArg (fun μ => ∫⁻ w, F w ∂μ) h

theorem remove_root {A : ℝ≥0∞} {C b q : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hq : 1 ≤ q) (m : ℕ)
    (h : A ^ (1 / q) ≤ ENNReal.ofReal (C ^ m * b ^ (5/4 : ℝ))) :
    A ≤ ENNReal.ofReal ((C ^ q) ^ m * b ^ (5/4*q)) := by
  have hq' : 0 < q := zero_lt_one.trans_le hq
  have he := ENNReal.rpow_le_rpow h hq'.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hq'.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hq'.le, Real.mul_rpow (by positivity)
      (by positivity), ← Real.rpow_mul hb, ← Real.rpow_natCast_mul hC,
    mul_comm (m : ℝ) q, Real.rpow_mul_natCast hC] at he
  exact he

end SigmaModel.TiltPathGain
