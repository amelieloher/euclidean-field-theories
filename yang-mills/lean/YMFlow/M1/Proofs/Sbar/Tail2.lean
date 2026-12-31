module

public import YMFlow.M1.Proofs.Sbar.Tail
public import YMFlow.M1.Statements.Basics
import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.OneStep.OneStep04

@[expose] public section

noncomputable section

namespace YMFlow.M1.Sbar

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {L : ℕ+}

theorem ratio_A {c u s τ : ℝ} (hc : 0 < c) (hu : 0 < u) (hτ : 0 < τ) (i : ℕ) (hs : u ^ 5 < s) :
    1 ≤ (1 / τ) ^ i * Real.exp (-(c * u ^ 3)) * (Real.exp (c * s / u ^ 2) * τ ^ i) := by
  have h1 : (1 / τ) ^ i * τ ^ i = 1 := by
    rw [← mul_pow, one_div, inv_mul_cancel₀ hτ.ne', one_pow]
  have h2 : c * u ^ 3 ≤ c * s / u ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : c * u ^ 3 * u ^ 2 = c * u ^ 5 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hs.le hc.le
  calc (1 : ℝ) ≤ Real.exp (c * s / u ^ 2 - c * u ^ 3) := Real.one_le_exp (by linarith)
    _ = (1 / τ) ^ i * τ ^ i * (Real.exp (-(c * u ^ 3)) * Real.exp (c * s / u ^ 2)) := by
        rw [h1, one_mul, ← Real.exp_add]; ring_nf
    _ = _ := by ring

theorem ratio_B {c u s τ : ℝ} (hc : 0 < c) (hu : 0 < u) (hτ : 0 < τ) (i : ℕ) (hs : 0 ≤ s) :
    1 ≤ (1 / τ) ^ i * (Real.exp (c * s / u ^ 2) * τ ^ i) := by
  have h1 : (1 / τ) ^ i * τ ^ i = 1 := by
    rw [← mul_pow, one_div, inv_mul_cancel₀ hτ.ne', one_pow]
  calc (1 : ℝ) ≤ Real.exp (c * s / u ^ 2) := Real.one_le_exp (by positivity)
    _ = (1 / τ) ^ i * τ ^ i * Real.exp (c * s / u ^ 2) := by rw [h1, one_mul]
    _ = _ := by ring

section
variable {c C : ℝ} {Cj : ℕ → ℝ} {α : ℝ} {H : Field (Torus L) (SU N) → ℝ}
  (d : AdmissibleData N c C Cj L α H)

/-- The tail of the omitted sets, with the weight: `α ≥ A₀` case. -/
theorem tail_big (hL : 10 * Real.log α ^ 5 < (L : ℕ)) (f : Link (Torus L)) (i : ℕ) (hi : i ≤ 6) :
    ∑ X ∈ (Lib.OneStep.Om L α).filter (fun X => f ∈ X), supDeriv (d.E X) X i ≤
      ENNReal.ofReal ((1 / d.τ) ^ i * Real.exp (-(c * Real.log α ^ 3)) * α ^ (-1 - c)) := by
  have hc := d.W.c_pos
  have hα3 := d.three_le
  have hu : 0 < Real.log α := Real.log_pos (by linarith)
  refine tail_gen d f i hi _ (by have := Lib.Misc.tau_pos d; positivity) (fun X hX _ => ?_)
  have hX' : ¬ Lib.OneStep.Ret L α X := (Finset.mem_filter.1 hX).2
  have hs : Real.log α ^ 5 < (sdiam X : ℝ) := by
    unfold Lib.OneStep.Ret at hX'
    by_cases h1 : (sdiam X : ℝ) ≤ Real.log α ^ 5
    · have h2 : ¬ 10 * sdiam X ≤ (L : ℕ) := fun h => hX' ⟨h1, h⟩
      have h3 : (L : ℕ) < 10 * sdiam X := by omega
      have h4 : ((L : ℕ) : ℝ) < 10 * (sdiam X : ℝ) := by exact_mod_cast h3
      linarith
    · exact not_le.1 h1
  exact ratio_A hc hu (Lib.Misc.tau_pos d) i hs

theorem tail_small (f : Link (Torus L)) (i : ℕ) (hi : i ≤ 6) :
    ∑ X ∈ (Lib.OneStep.Om L α).filter (fun X => f ∈ X), supDeriv (d.E X) X i ≤
      ENNReal.ofReal ((1 / d.τ) ^ i * α ^ (-1 - c)) := by
  have hc := d.W.c_pos
  have hα3 := d.three_le
  have hu : 0 < Real.log α := Real.log_pos (by linarith)
  exact tail_gen d f i hi _ (by have := Lib.Misc.tau_pos d; positivity)
    (fun X _ _ => ratio_B hc hu (Lib.Misc.tau_pos d) i (Nat.cast_nonneg _))

end

/-- The final estimate of the omitted sets (note, proof of Statement 2.17(b)). -/
theorem tail {ε : ℝ} {K : Construction N ε} (hSide : _root_.YMFlow.Side.Stmt N ε K) (v : ℝ) (hv : 0 < v) :
    ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ (F : Flow K) (m : ℕ) (hm : F.Def m) (f : Link (Torus (F.side m))) (i : ℕ),
      i ≤ 6 → ∑ X ∈ (Lib.OneStep.Om (F.side m) (F.βs m)).filter (fun X => f ∈ X),
        supDeriv ((F.adm m hm).E X) X i ≤ ENNReal.ofReal (C1 * F.βs m ^ (-v)) := by
  have hN : (0 : ℝ) < N := by
    have := K.two_le_N
    exact_mod_cast (by omega : 0 < N)
  have hκ : 0 < kappa N := by unfold kappa; positivity
  have hc := K.c_pos
  obtain ⟨A0, hA03, hA0⟩ := real_A0 (K.βstar + kappa N * Real.log K.b) (kappa N) hκ
  set Cc : ℝ := (1 + 1 / K.c) ^ 6 with hCc
  set M0 : ℝ := (2 + v) * max 1 ((2 + v) / K.c) with hM0
  have hCc0 : 0 ≤ Cc := by positivity
  refine ⟨Cc * max (Real.exp M0) (A0 ^ (2 + v)), by positivity, fun F m hm f i hi => ?_⟩
  have hα3 : 3 ≤ F.βs m := (F.adm m hm).three_le
  have hα1 : 1 ≤ F.βs m := by linarith
  have hαpos : 0 < F.βs m := by linarith
  have hR1 := real_R1 hα1 hc i hi
  have hτ := Lib.Misc.inv_tau_le (F.adm m hm)
  have hpow : (1 / (F.adm m hm).τ) ^ i * F.βs m ^ (-1 - K.c) ≤ Cc * F.βs m ^ 2 := by
    refine le_trans ?_ hR1
    have hτ0 : 0 ≤ 1 / (F.adm m hm).τ := (one_div_pos.2 (Lib.Misc.tau_pos (F.adm m hm))).le
    gcongr
  by_cases hA : A0 ≤ F.βs m
  · obtain ⟨h1, h2, h3⟩ := hSide F m hm
    have hex := hA0 (F.βs m) hA
    have hL : 10 * Real.log (F.βs m) ^ 5 < ((F.side m : ℕ) : ℝ) := by
      have e : (F.βs m / 2 - (K.βstar + kappa N * Real.log K.b)) / kappa N =
          (F.βs m / 2 - K.βstar - kappa N * Real.log K.b) / kappa N := by ring_nf
      rw [e] at hex
      exact lt_of_lt_of_le hex (h3.trans h2)
    refine (tail_big (F.adm m hm) hL f i hi).trans (ENNReal.ofReal_le_ofReal ?_)
    have hexp : 0 ≤ Real.exp (-(K.c * Real.log (F.βs m) ^ 3)) := (Real.exp_pos _).le
    have hR3 := real_R3 hα1 hc hv
    calc (1 / (F.adm m hm).τ) ^ i * Real.exp (-(K.c * Real.log (F.βs m) ^ 3)) * F.βs m ^ (-1 - K.c)
        = ((1 / (F.adm m hm).τ) ^ i * F.βs m ^ (-1 - K.c)) *
            Real.exp (-(K.c * Real.log (F.βs m) ^ 3)) := by ring
      _ ≤ (Cc * F.βs m ^ 2) * Real.exp (-(K.c * Real.log (F.βs m) ^ 3)) := by gcongr
      _ = Cc * (F.βs m ^ 2 * Real.exp (-(K.c * Real.log (F.βs m) ^ 3))) := by ring
      _ ≤ Cc * (Real.exp M0 * F.βs m ^ (-v)) := by gcongr
      _ ≤ Cc * (max (Real.exp M0) (A0 ^ (2 + v)) * F.βs m ^ (-v)) := by
          gcongr
          exact le_max_left _ _
      _ = _ := by ring
  · push Not at hA
    refine (tail_small (F.adm m hm) f i hi).trans (ENNReal.ofReal_le_ofReal ?_)
    have hR4 := real_R4 hα1 hA.le hv
    calc (1 / (F.adm m hm).τ) ^ i * F.βs m ^ (-1 - K.c) ≤ Cc * F.βs m ^ 2 := hpow
      _ ≤ Cc * (A0 ^ (2 + v) * F.βs m ^ (-v)) := by gcongr
      _ ≤ Cc * (max (Real.exp M0) (A0 ^ (2 + v)) * F.βs m ^ (-v)) := by
          gcongr
          exact le_max_right _ _
      _ = _ := by ring

end YMFlow.M1.Sbar
