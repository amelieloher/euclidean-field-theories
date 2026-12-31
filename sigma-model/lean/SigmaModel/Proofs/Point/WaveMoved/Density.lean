module

public import SigmaModel.Proofs.Point.WaveMoved.Rotation
public import SigmaModel.Proofs.Point.WaveMoved.Frame
public import SigmaModel.Proofs.Bg.Laws.Kernel.Markov

/-! The Radon–Nikodym derivative of a one-site turn of a Gibbs law (L7429). -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.WaveMoved

open Bg

variable {n t w : ℕ}

local notation "Ω" => Config (Site t w) n

/-- The change of the Gibbs exponent under a turn, written using the four incident bonds. -/
@[expose] noncomputable def logRatio (β : ℝ) (y : Site t w) (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (q : Ω) : ℝ :=
  β * ∑ k : Fin 2 × Bool, inner ℝ (q (neighbour y k) : Amb n)
    (g.symm (q y) - (q y : Amb n))

theorem continuous_logRatio (β : ℝ) (y : Site t w) (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
    Continuous (logRatio β y g : Ω → ℝ) := by
  unfold logRatio
  fun_prop

theorem logRatio_bound (β : ℝ) (hβ : 0 ≤ β) (y : Site t w)
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Ω) :
    |logRatio β y g q| ≤ 4 * β * ‖g.symm (q y : Amb n) - (q y : Amb n)‖ := by
  rw [logRatio, abs_mul, abs_of_nonneg hβ]
  have h : ∀ k : Fin 2 × Bool, |inner ℝ (q (neighbour y k) : Amb n)
      (g.symm (q y) - (q y : Amb n))| ≤ ‖g.symm (q y : Amb n) - (q y : Amb n)‖ := by
    intro k
    simpa [LocScore.spinNorm] using abs_real_inner_le_norm
      (q (neighbour y k) : Amb n) (g.symm (q y) - (q y : Amb n))
  calc
    _ ≤ β * ∑ k : Fin 2 × Bool, |inner ℝ (q (neighbour y k) : Amb n)
      (g.symm (q y) - (q y : Amb n))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hβ
    _ ≤ β * ∑ _k : Fin 2 × Bool, ‖g.symm (q y : Amb n) - (q y : Amb n)‖ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => h k) hβ
    _ = _ := by norm_num; ring


private theorem spin_energy (β : ℝ) (a b : Sph n) :
    β / 2 * ‖(a : Amb n) - (b : Amb n)‖ ^ 2 =
      β - β * inner ℝ (a : Amb n) (b : Amb n) := by
  rw [norm_sub_sq_real, LocScore.spinNorm, LocScore.spinNorm]
  ring

private theorem one_ne_zero_zmod {m : ℕ} (hm : m = 0 ∨ 3 ≤ m) : (1 : ZMod m) ≠ 0 := by
  rcases hm with rfl | hm
  · change (1 : ℤ) ≠ 0
    norm_num
  · have : Fact (1 < m) := ⟨by omega⟩
    exact one_ne_zero

theorem step_nonzero (ht : t = 0 ∨ 3 ≤ t) (hw : w = 0 ∨ 3 ≤ w) (i : Fin 2) :
    step t w i ≠ 0 := by
  fin_cases i
  · exact fun h => one_ne_zero_zmod ht (congrArg Prod.fst h)
  · exact fun h => one_ne_zero_zmod hw (congrArg Prod.snd h)

private theorem energy_singleton (ht : t = 0 ∨ 3 ≤ t) (hw : w = 0 ∨ 3 ≤ w)
    (β : ℝ) (y : Site t w) (q : Ω) :
    energyOn β {y} q = 4 * β -
      β * ∑ k : Fin 2 × Bool, inner ℝ (q (neighbour y k) : Amb n) (q y : Amb n) := by
  classical
  have hd (i : Fin 2) : y ≠ y - step t w i := by
    intro h
    exact step_nonzero ht hw i (by
      have := congrArg (fun x => y - x) h
      simpa using this.symm)
  have hmeet (i : Fin 2) : bondsMeeting {y} i = {y, y - step t w i} := by
    ext x
    simp [bondsMeeting]
  have hmain (i : Fin 2) : ∑ x ∈ bondsMeeting {y} i, bondEnergy β q x i =
      2 * β - β * ∑ b : Bool, inner ℝ (q (neighbour y (i, b)) : Amb n) (q y : Amb n) := by
    rw [hmeet, Finset.sum_insert (by simpa using hd i), Finset.sum_singleton]
    simp [bondEnergy, spin_energy, neighbour, real_inner_comm (q y : Amb n)]
    ring
  rw [energyOn, Fintype.sum_prod_type]
  simp_rw [hmain, Finset.sum_sub_distrib, ← Finset.mul_sum]
  norm_num
  ring

theorem logRatio_energy (ht : t = 0 ∨ 3 ≤ t) (hw : w = 0 ∨ 3 ≤ w)
    (β : ℝ) (y : Site t w) (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Ω) :
    logRatio β y g q = energyOn β {y} q - energyOn β {y} (turn y g.symm q) := by
  have hn (k : Fin 2 × Bool) : neighbour y k ≠ y := by
    cases h : k.2
    · intro he
      have he' : y - step t w k.1 = y := by simpa [neighbour, h] using he
      exact step_nonzero ht hw k.1 (by simpa using sub_eq_self.mp he')
    · intro he
      have he' : y + step t w k.1 = y := by simpa [neighbour, h] using he
      exact step_nonzero ht hw k.1 (by simpa using add_left_cancel (he'.trans (add_zero y).symm))
  rw [energy_singleton ht hw, energy_singleton ht hw]
  simp only [logRatio, turn_off g.symm q (hn _), turn_at, rotSpin, inner_sub_right,
    Finset.sum_sub_distrib]
  ring


private theorem turn_glue (y : Site t w) (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (q : Config ({y} : Finset (Site t w)) n) (η : Ω) :
    turn y g (glue {y} q η) =
      glue {y} (turn (⟨y, Finset.mem_singleton_self y⟩) g q) η := by
  funext x
  by_cases hx : x = y
  · subst x
    simp [turn, glue]
  · simp [turn, glue, hx]

private theorem singleton_lintegral_turn
    (ht : t = 0 ∨ 3 ≤ t) (hw : w = 0 ∨ 3 ≤ w)
    (β : ℝ) (y : Site t w) (g : Amb n ≃ₗᵢ[ℝ] Amb n) (η : Ω)
    (φ : Ω → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ q, φ (turn y g (glue {y} q η)) ∂condLaw β {y} η) =
      ∫⁻ q, ENNReal.ofReal (Real.exp (logRatio β y g (glue {y} q η))) *
        φ (glue {y} q η) ∂condLaw β {y} η := by
  let Q : Finset (Site t w) := {y}
  let yc : Q := ⟨y, Finset.mem_singleton_self y⟩
  let R : Config Q n → Config Q n := turn yc g
  let S : Config Q n → Config Q n := turn yc g.symm
  let ρ := productUnif Q n
  let d (q : Config Q n) :=
    ENNReal.ofReal (Real.exp (-energyOn β Q (glue Q q η)))
  let r (q : Config Q n) := ENNReal.ofReal (Real.exp (logRatio β y g (glue Q q η)))
  let f (q : Config Q n) := φ (glue Q q η)
  have hd : Measurable d := ((Real.continuous_exp.comp
    ((continuous_energyOn β Q).comp (continuous_glue Q η)).neg).measurable.ennreal_ofReal)
  have hr : Measurable r := ((Real.continuous_exp.comp
    ((continuous_logRatio β y g).comp (continuous_glue Q η))).measurable.ennreal_ofReal)
  have hf : Measurable f := hφ.comp (continuous_glue Q η).measurable
  change (∫⁻ q, φ (turn y g (glue Q q η)) ∂normalize (ρ.withDensity d)) =
    ∫⁻ q, r q * f q ∂normalize (ρ.withDensity d)
  have hfun : (fun q : Config Q n => φ (turn y g (glue Q q η))) =
      fun q => f (R q) := funext fun q => congrArg φ (turn_glue y g q η)
  rw [hfun]
  have hfR : Measurable (fun q => f (R q)) := hf.comp (measurable_turn yc g)
  have hrf : Measurable (fun q => r q * f q) := hr.mul hf
  unfold normalize
  rw [lintegral_smul_measure, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ hd hfR,
    lintegral_withDensity_eq_lintegral_mul _ hd hrf]
  congr 1
  have hp := productUnif_turn yc g
  have he := hp.lintegral_comp (f := fun q => d (S q) * f q)
    ((hd.comp (measurable_turn yc g.symm)).mul hf)
  change (∫⁻ q, d (S (R q)) * f (R q) ∂ρ) = ∫⁻ q, d (S q) * f q ∂ρ at he
  simp only [R, S, turn_inverse] at he
  simp only [Pi.mul_apply, R]
  rw [he]
  apply lintegral_congr
  intro q
  have hd' : d (S q) = d q * r q := by
    have hglue : glue Q (S q) η = turn y g.symm (glue Q q η) :=
      (turn_glue y g.symm q η).symm
    dsimp [d, r]
    rw [hglue, logRatio_energy ht hw, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← Real.exp_add]
    congr 2
    ring
  change d (S q) * f q = d q * (r q * f q)
  rw [hd', mul_assoc]

/-- Conditional resampling integrates every nonnegative measurable test. -/
theorem gibbs_lintegral (hn : 0 < n) {β : ℝ} (μ : Measure Ω)
    (hμ : IsGibbsLaw β μ) (Q : Finset (Site t w)) (φ : Ω → ℝ≥0∞)
    (hφ : Measurable φ) :
    (∫⁻ q, φ q ∂μ) = ∫⁻ η, ∫⁻ q, φ (glue Q q η) ∂condLaw β Q η ∂μ := by
  obtain ⟨K, _, hK⟩ := CondUpdateKernel.proof n t w hn β Q
  have hm : Measurable (condUpdate (n := n) β Q) := by
    rw [← funext hK]
    exact K.measurable
  conv_lhs => rw [← hμ.2 Q, Measure.lintegral_bind hm.aemeasurable hφ.aemeasurable]
  apply lintegral_congr
  intro η
  rw [condUpdate, lintegral_map hφ (continuous_glue Q η).measurable]

/-- Exact density formula for a one-site rotation of any Gibbs law. -/
theorem turn_map (hn : 0 < n) (ht : t = 0 ∨ 3 ≤ t) (hw : w = 0 ∨ 3 ≤ w)
    {β : ℝ} (μ : Measure Ω) (hμ : IsGibbsLaw β μ)
    (y : Site t w) (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
    μ.map (turn y g) = μ.withDensity (fun q => ENNReal.ofReal (Real.exp (logRatio β y g q))) := by
  ext s hs : 1
  let φ : Ω → ℝ≥0∞ := s.indicator (fun _ => 1)
  have hφ : Measurable φ := measurable_const.indicator hs
  let r (q : Ω) := ENNReal.ofReal (Real.exp (logRatio β y g q))
  have hr : Measurable r := (Real.continuous_exp.comp
    (continuous_logRatio β y g)).measurable.ennreal_ofReal
  have h : (∫⁻ q, φ q ∂μ.map (turn y g)) = ∫⁻ q, φ q ∂μ.withDensity r := by
    rw [lintegral_map hφ (measurable_turn y g), lintegral_withDensity_eq_lintegral_mul _ hr hφ]
    have hturn : Measurable (fun q : Ω => φ (turn y g q)) :=
      hφ.comp (measurable_turn y g)
    rw [gibbs_lintegral hn μ hμ {y} _ hturn,
      gibbs_lintegral hn μ hμ {y} _ (hr.mul hφ)]
    exact lintegral_congr fun η => singleton_lintegral_turn ht hw β y g η φ hφ
  simpa [φ, r, lintegral_indicator hs] using h

end SigmaModel.WaveMoved
