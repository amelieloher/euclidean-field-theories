module

public import SigmaModel.Statements.Reflection.Slit
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The slit estimate and scalar contraction

`CountSlitEstimate` formalizes the two-constants bound of L7193–L7207 using the
three-lines theorem. `CountSlitContraction` derives the uniform factor of L7199–L7211.

-/

public section

open Complex Set Filter Topology

namespace SigmaModel

/-- `sin (π ξ / 2)` does not vanish and has positive real part for `0 < Re ξ ≤ 1`. -/
private theorem slitSin_re_pos {ξ : ℂ} (h0 : 0 < ξ.re) (h1 : ξ.re ≤ 1) :
    0 < (Complex.sin (Real.pi * ξ / 2)).re := by
  have hre : (Real.pi * ξ / 2 : ℂ).re = Real.pi * ξ.re / 2 := by simp
  have h : ∀ w : ℂ, (Complex.sin w).re = Real.sin w.re * Real.cosh w.im := by
    intro w
    rw [Complex.sin_eq w, ← ofReal_sin, ← ofReal_cosh, ← ofReal_cos, ← ofReal_sinh,
      ← ofReal_mul,
      ← ofReal_mul, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
  rw [h, hre]
  refine mul_pos (Real.sin_pos_of_pos_of_lt_pi ?_ ?_) (Real.cosh_pos _)
  · positivity
  · nlinarith [Real.pi_pos]

/-- The point of the slit half-plane that belongs to `ξ` in the strip. -/
private noncomputable def slitMap (ε a : ℝ) (ξ : ℂ) : ℂ := ε + a / Complex.sin (Real.pi * ξ / 2)

private theorem slitMap_re_gt {ε a : ℝ} (ha : 0 < a) {ξ : ℂ}
    (h0 : 0 < ξ.re) (h1 : ξ.re ≤ 1) : ε < (slitMap ε a ξ).re := by
  have hs := slitSin_re_pos h0 h1
  have hn : Complex.sin (Real.pi * ξ / 2) ≠ 0 := fun h => by simp [h] at hs
  have hre : (a / Complex.sin (Real.pi * ξ / 2) : ℂ).re =
      a * (Complex.sin (Real.pi * ξ / 2)).re / normSq (Complex.sin (Real.pi * ξ / 2)) := by
    rw [div_re]
    simp
  rw [slitMap, add_re, ofReal_re, hre]
  have hnorm := normSq_pos.mpr hn
  exact lt_add_of_pos_right _ (div_pos (mul_pos ha hs) hnorm)

/-- The line `Re ξ = 1` goes to the slit `(ε, ε + a]`. -/
private theorem slitMap_on_right_edge {ε a : ℝ} (ha : 0 < a) {ξ : ℂ} (h1 : ξ.re = 1) :
    ∃ x : ℝ, ε < x ∧ x ≤ ε + a ∧ slitMap ε a ξ = x := by
  have hξ : (Real.pi * ξ / 2 : ℂ) = (Real.pi * ξ.im / 2 : ℝ) * I + Real.pi / 2 := by
    apply Complex.ext <;> simp [h1]
  have hsin : Complex.sin (Real.pi * ξ / 2) = (Real.cosh (Real.pi * ξ.im / 2) : ℝ) := by
    rw [hξ, Complex.sin_add_pi_div_two, Complex.cos_mul_I]; simp
  have hc := Real.one_le_cosh (Real.pi * ξ.im / 2)
  refine ⟨ε + a / Real.cosh (Real.pi * ξ.im / 2), ?_, ?_, ?_⟩
  · have : 0 < a / Real.cosh (Real.pi * ξ.im / 2) := by positivity
    linarith
  · have : a / Real.cosh (Real.pi * ξ.im / 2) ≤ a := div_le_self ha.le hc
    linarith
  · rw [slitMap, hsin]
    push_cast
    rfl

private theorem slitMap_differentiableAt_comp {f : ℂ → ℂ} {ε a : ℝ}
    (ha : 0 < a) (hf : DifferentiableOn ℂ f {z | ε < z.re})
    {ξ : ℂ} (h0 : 0 < ξ.re) (h1 : ξ.re ≤ 1) :
    DifferentiableAt ℂ (fun z => f (slitMap ε a z)) ξ := by
  have hopen : IsOpen {z : ℂ | ε < z.re} := isOpen_lt continuous_const continuous_re
  have hs := slitSin_re_pos h0 h1
  have hn : Complex.sin (Real.pi * ξ / 2) ≠ 0 := fun h => by simp [h] at hs
  have hmap : DifferentiableAt ℂ (slitMap ε a) ξ := by
    unfold slitMap
    refine (differentiableAt_const _).add ((differentiableAt_const _).div ?_ hn)
    fun_prop
  have hξ := slitMap_re_gt (ε := ε) ha h0 h1
  exact ((hf _ hξ).differentiableAt (hopen.mem_nhds hξ)).comp ξ hmap

open Complex.HadamardThreeLines in
private theorem slitBound_on_closedStrip {f : ℂ → ℂ} {ε a M m ω l : ℝ}
    (ha : 0 < a) (hl : 0 < l) (hlω : l < ω) (hω : ω < 1)
    (hf : DifferentiableOn ℂ f {z | ε < z.re})
    (hfM : ∀ z : ℂ, ε < z.re → ‖f z‖ ≤ M)
    (hfm : ∀ x : ℝ, ε < x → x ≤ ε + a → ‖f x‖ ≤ m) :
    ‖f (slitMap ε a ω)‖ ≤ M ^ (1 - (ω - l) / (1 - l)) * m ^ ((ω - l) / (1 - l)) := by
  have hl1 := hlω.trans hω
  have hcl : DiffContOnCl ℂ (fun ξ => f (slitMap ε a ξ)) (verticalStrip l 1) := by
    refine DifferentiableOn.diffContOnCl ?_
    intro ξ hξ
    have hclosure : closure (verticalStrip l 1) ⊆ verticalClosedStrip l 1 :=
      closure_minimal (fun _ hz => ⟨hz.1.le, hz.2.le⟩)
        (isClosed_Icc.preimage continuous_re)
    have h := hclosure hξ
    exact (slitMap_differentiableAt_comp ha hf (hl.trans_le h.1) h.2).differentiableWithinAt
  have hB : BddAbove ((norm ∘ fun ξ => f (slitMap ε a ξ)) '' verticalClosedStrip l 1) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨ξ, hξ, rfl⟩
    exact hfM _ (slitMap_re_gt ha (hl.trans_le hξ.1) hξ.2)
  have hLeft (ξ : ℂ) (h : ξ.re = l) : ‖f (slitMap ε a ξ)‖ ≤ M :=
    hfM _ (slitMap_re_gt ha (h.symm ▸ hl) (h.symm ▸ hl1.le))
  have hRight (ξ : ℂ) (h : ξ.re = 1) : ‖f (slitMap ε a ξ)‖ ≤ m := by
    obtain ⟨x, hx0, hx1, hx⟩ := slitMap_on_right_edge (ε := ε) ha h
    rw [hx]
    exact hfm x hx0 hx1
  have hinterp := norm_le_interp_of_mem_verticalClosedStrip' (z := (ω : ℂ)) hl1
    ⟨by simpa using hlω.le, by simpa using hω.le⟩ hcl hB hLeft hRight
  simpa using hinterp

/-- L7193–L7207. Apply three lines away from the left edge, then let the edge tend to zero. -/
theorem CountSlitEstimate.proof : CountSlitEstimate.Stmt := by
  intro ε a M m ω f ha hM hm hω hω' hf hfM hfm
  have hz : ((ε + a / Real.sin (Real.pi * ω / 2) : ℝ) : ℂ) = slitMap ε a ω := by
    simp [slitMap]
  rw [hz]
  let weight (l : ℝ) := (ω - l) / (1 - l)
  have hweight : ContinuousAt weight 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have hinterp : ContinuousAt (fun l => M ^ (1 - weight l) * m ^ weight l) 0 :=
    (continuousAt_const.rpow (continuousAt_const.sub hweight) (Or.inl hM.ne')).mul
      (continuousAt_const.rpow hweight (Or.inl hm.ne'))
  have hlim := hinterp.tendsto.mono_left (show 𝓝[>] 0 ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hweight_zero : weight 0 = ω := by simp [weight]
  rw [hweight_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hω] with l hl
  exact slitBound_on_closedStrip ha hl.1 hl.2 hω' hf hfM hfm

/-- L7203–L7207. The weight for the slit ending at `1/2`, evaluated at `24/7`. -/
private theorem slitContraction_weight :
    ∃ ω : ℝ, 0 < ω ∧ ω < 1 ∧ 2 / 25 < ω ∧
      (1 : ℝ) / 28 + (13 / 28) / Real.sin (Real.pi * ω / 2) = 24 / 7 := by
  let v : ℝ := Real.arcsin (13 / 95)
  have hv : 0 < v := Real.arcsin_pos.mpr (by norm_num)
  have hv' : v < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr (by norm_num)
  let ω := 2 * v / Real.pi
  have hω : 0 < ω := by
    dsimp [ω]
    positivity
  have hω' : ω < 1 := by
    dsimp [ω]
    rw [div_lt_one Real.pi_pos]
    linarith
  have heq : Real.pi * ω / 2 = v := by
    dsimp [ω]
    field_simp [Real.pi_ne_zero]
  have hsin : Real.sin (Real.pi * ω / 2) = 13 / 95 := by
    rw [heq, Real.sin_arcsin (by norm_num : -1 ≤ (13 : ℝ) / 95) (by norm_num)]
  refine ⟨ω, hω, hω', ?_, ?_⟩
  · have hlt := Real.sin_lt (x := Real.pi * ω / 2) (by positivity)
    rw [hsin] at hlt
    nlinarith [Real.pi_lt_d2]
  · rw [hsin]
    norm_num

/-- L7199–L7211. The three-lines weight gives an absolute contraction factor. -/
theorem CountSlitContraction.proof : CountSlitContraction.Stmt := by
  obtain ⟨ω, hω, hω', hmargin, hx⟩ := slitContraction_weight
  let ρ := (25 : ℝ) / 24 * (1 - ω / 2)
  refine ⟨ρ, ?_, ?_, ?_⟩
  · dsimp [ρ]
    linarith
  · dsimp [ρ]
    linarith
  intro uQuarter uSeven uTwentyFive hSeven hfamily
  have hlim : 24 / 25 * uTwentyFive ≤ (1 - ω) * uQuarter + ω * (uSeven / 2) := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hη : 0 < δ / 2 := by positivity
    obtain ⟨Y, f, hY, hf, hfM, hfm, hfval⟩ := hfamily (δ / 2) hη
    have hslit : ∀ x : ℝ, 1 / 28 < x → x ≤ 1 / 28 + 13 / 28 →
        ‖f (x : ℂ)‖ ≤ Real.exp (Y * (uSeven / 2 + δ / 2)) := by
      norm_num
      exact hfm
    have hbound := CountSlitEstimate.proof (1 / 28) (13 / 28)
      (Real.exp (Y * (uQuarter + δ / 2))) (Real.exp (Y * (uSeven / 2 + δ / 2))) ω f
      (by norm_num) (Real.exp_pos _) (Real.exp_pos _) hω hω' hf hfM hslit
    rw [hx] at hbound
    have hcast : ((24 / 7 : ℝ) : ℂ) = (24 : ℂ) / 7 := by
      push_cast
      rfl
    rw [hcast, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add] at hbound
    have hlog := Real.exp_le_exp.mp (hfval.trans hbound)
    have hcancel := le_of_mul_le_mul_left (by
      calc
        Y * (24 / 25 * uTwentyFive - δ / 2) ≤
            Y * (uQuarter + δ / 2) * (1 - ω) + Y * (uSeven / 2 + δ / 2) * ω := hlog
        _ = Y * ((1 - ω) * uQuarter + ω * (uSeven / 2) + δ / 2) := by ring) hY
    linarith
  have hSlitTerm : ω * (uSeven / 2) ≤ ω * (uQuarter / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hω.le
  dsimp [ρ]
  linarith only [hlim, hSlitTerm]

end SigmaModel
