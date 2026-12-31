module

public import YMFlow.M1.Proofs.Cubes.GlueA
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.Graphs.Graphs03
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Resolvent.Resolvent01
import YMFlow.Lib.SUChart.SUChart06

/-!
# Cubes: (e.glue)

`𝒵₀ > 0` (`𝒢₀` contains the fields with `|V_e| ≤ s` on every link, `s = min(τ/32, 2)`), and the bound
`𝒵 ≥ e^{-err} (𝒵₀ a^{|Fc|})^{|𝒴|} a^{#external}` with `a = c r^{N²-1}`, `r = min(τ/16, 1)`, gives
`|𝒴| log 𝒵₀ - err - 128 (|Λ|/R) D α ≤ log 𝒵` with `-log a ≤ D α`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M1.Cubes

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- `𝒵₀ > 0`. -/
theorem Z0_pos (hN : 0 < N)
    (hprod : ∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W)
    (hconj : ∀ V g : SU N, absSU (g * V * g⁻¹) = absSU V)
    (hinv : ∀ V : SU N, absSU V⁻¹ = absSU V) {cb : ℝ} (hcb : 0 < cb)
    (hball : ∀ r : ℝ, 0 < r → r ≤ 2 →
      ENNReal.ofReal (cb * r ^ (N ^ 2 - 1)) ≤ haarSU N {V | absSU V ≤ r})
    (F : Flow K) (m : ℕ) (hm : F.Def m) (hS : Continuous (F.S m hm)) (R : ℕ) :
    0 < F.Z0 m hm R := by
  have hτ : 0 < F.tau m hm := (Lib.Gaussian.tau_lower (F.adm m hm)).1
  set s : ℝ := min (F.tau m hm / 32) 2 with hs
  have hs0 : 0 < s := lt_min (by positivity) (by norm_num)
  have hs1 : s ≤ F.tau m hm / 32 := min_le_left _ _
  have hs2 : s ≤ 2 := min_le_right _ _
  set B : Set (Field (Torus (F.side m)) (SU N)) :=
    Set.univ.pi fun _ => {v : SU N | absSU v ≤ s} with hB
  have hBm : MeasurableSet B :=
    MeasurableSet.univ_pi fun _ => measurableSet_le Lib.Misc.continuous_absSU.measurable measurable_const
  have hBG : B ⊆ F.G0 m hm R := by
    intro V hV p _
    have h := hol_perturb hprod hconj hinv V 1 p (ρ := s) fun l => by
      simpa using hV (p.links l) (Set.mem_univ _)
    rw [Lib.Misc.hol_one, Lib.SUChart.absSU_one' hN] at h
    linarith
  have hg : Continuous fun V : Field (Torus (F.side m)) (SU N) => F.SY0 m hm R V :=
    Lib.Misc.continuous_SY0 hS R
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hpt : ∀ V, B.indicator (fun _ => ENNReal.ofReal (Real.exp (-M))) V ≤ afun F m hm R V := by
    intro V
    by_cases hV : V ∈ B
    · rw [Set.indicator_of_mem hV]
      unfold afun
      rw [Set.indicator_of_mem (hBG hV)]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have := hM V trivial
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self (F.SY0 m hm R V)]
    · rw [Set.indicator_of_notMem hV]; exact bot_le
  have hBμ : haarField (N := N) (F.side m) B =
      haarSU N {v | absSU v ≤ s} ^ Fintype.card (Link (Torus (F.side m))) := by
    rw [hB]
    unfold haarField
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ]
  have hh : 0 < haarSU N {v | absSU v ≤ s} :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by positivity)) (hball s hs0 hs2)
  have hlow : 0 < ∫⁻ V, afun F m hm R V ∂haarField (F.side m) := by
    refine lt_of_lt_of_le ?_ (lintegral_mono hpt)
    rw [lintegral_indicator_const hBm, hBμ]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
      (ENNReal.pow_pos hh _).ne'
  rw [← ofReal_Z0 hS R] at hlow
  exact ENNReal.ofReal_pos.1 hlow

open Classical in
/-- `|𝒴| |Fc| + #external ≤ 128 |Λ|/R`. -/
theorem count_le {L : ℕ+} {R : ℕ} (hR : 2 ≤ R) (hRL : R ^ 2 ≤ (L : ℕ)) :
    (Fintype.card (CubeIdx (L : ℕ) R) : ℝ) * ((faceSet (L := L) R).card : ℝ) +
      ((Finset.univ.filter fun e : Link (Torus L) =>
        ¬ ∃ k : CubeIdx (L : ℕ) R, InternalK R k e).card : ℝ) ≤
      128 * ((L : ℕ) : ℝ) ^ 4 / R := by
  classical
  have h1 := card_ext_le (L := L) R hR hRL
  have h2R := two_mul_le_side (L := L) hR hRL
  have h2 := card_faceSet_le (L := L) R (by omega)
  have hMR : ((cubeCount (L : ℕ) R : ℕ) : ℝ) * R ≤ ((L : ℕ) : ℝ) := by
    exact_mod_cast Lib.Resolvent.cubeCount_mul_le (L := L) R
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  set M : ℝ := ((cubeCount (L : ℕ) R : ℕ) : ℝ)
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  rw [Lib.Graphs.card_cubeIdx]
  push_cast
  have h4 : (M * R) ^ 4 ≤ ((L : ℕ) : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hMR 4
  have h3 : M ^ 4 * ((faceSet (L := L) R).card : ℝ) ≤ 32 * ((L : ℕ) : ℝ) ^ 4 / R := by
    rw [le_div_iff₀ hR0]
    calc M ^ 4 * ((faceSet (L := L) R).card : ℝ) * R ≤ M ^ 4 * (32 * (R : ℝ) ^ 3) * R := by
          gcongr
      _ = 32 * (M * R) ^ 4 := by ring
      _ ≤ 32 * ((L : ℕ) : ℝ) ^ 4 := by linarith
  have : 32 * ((L : ℕ) : ℝ) ^ 4 / R + 96 * ((L : ℕ) : ℝ) ^ 4 / R = 128 * ((L : ℕ) : ℝ) ^ 4 / R := by
    ring
  linarith

/-- `-log a ≤ D α` for `a = c_b r^n`, `r = min(τ/16, 1)`, `τ ≥ c/√α`. -/
theorem neg_log_le {cb c τ α : ℝ} (n : ℕ) (hcb : 0 < cb) (hc : 0 < c) (hα : 3 ≤ α)
    (hτ : c / Real.sqrt α ≤ τ) :
    -Real.log (cb * min (τ / 16) 1 ^ n) ≤
      (|Real.log cb| + n * |Real.log (c / 16)| + n) * α := by
  have hα0 : 0 < α := by linarith
  have hs : 0 < Real.sqrt α := Real.sqrt_pos.2 hα0
  have hτ0 : 0 < τ := lt_of_lt_of_le (div_pos hc hs) hτ
  set r := min (τ / 16) 1 with hr
  have hr0 : 0 < r := lt_min (by positivity) one_pos
  have hlogr : -|Real.log (c / 16)| - α / 2 ≤ Real.log r := by
    rcases min_choice (τ / 16) 1 with h | h
    · rw [hr, h]
      have h1 : Real.log (c / 16 / Real.sqrt α) ≤ Real.log (τ / 16) := by
        refine Real.log_le_log (by positivity) ?_
        have : c / 16 / Real.sqrt α = c / Real.sqrt α / 16 := by ring
        rw [this]; linarith
      rw [Real.log_div (by positivity) hs.ne', Real.log_sqrt hα0.le] at h1
      have h2 := Real.log_le_sub_one_of_pos hα0
      have h3 := neg_abs_le (Real.log (c / 16))
      linarith
    · rw [hr, h, Real.log_one]
      have := abs_nonneg (Real.log (c / 16))
      linarith
  rw [Real.log_mul hcb.ne' (pow_pos hr0 n).ne', Real.log_pow]
  have h1 := neg_abs_le (Real.log cb)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : -((n : ℝ) * Real.log r) ≤ n * (|Real.log (c / 16)| + α / 2) := by
    nlinarith
  have hα1 : (1 : ℝ) ≤ α := by linarith
  have h3 : |Real.log cb| ≤ |Real.log cb| * α := le_mul_of_one_le_right (abs_nonneg _) hα1
  have h4 : n * |Real.log (c / 16)| ≤ n * |Real.log (c / 16)| * α :=
    le_mul_of_one_le_right (by positivity) hα1
  nlinarith

end YMFlow.M1.Cubes
