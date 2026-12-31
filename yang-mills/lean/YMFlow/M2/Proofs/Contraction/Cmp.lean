module

public import YMFlow.M2.Proofs.Contraction.Line
public import YMFlow.M1.Defs.Forms
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import YMFlow.M2.Statements.Contraction
public import Mathlib.Analysis.Complex.ExponentialBounds
import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.Gaussian.Gaussian05
public import YMFlow.Lib.Graphs.Graphs04
import YMFlow.Lib.Misc.Misc05

/-!
# t.contraction: comparison of a derivative at `A` and at `0` (10:363-366, 10:398-404)

If the derivative of order `l+1` is of order `u + 1/2` at the fields with `|A| ≤ L^K`, then
`‖D^l𝓡_m(A) − D^l𝓡_m(0)‖_{f,D}` is of order `u + 1/2` at the fields with `|A_g| ≤ L^K` on `Y_m(f)`: cut `A` off
outside `Y_m(f)` (l.localisation, `Local`), then use the line formula. `nearFin` and its cardinality
are copied from M2 `Proofs/ThirdGauge/Near.lean`.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Contraction

open YMFlow YMFlow.M2

variable {N : ℕ}

/-! ## The links of `Y_m(e)` -/

/-! ## The field cut off outside `Y_m(e)` -/

open Classical in
/-- `A` on `Y(e)`, `0` elsewhere. -/
def cut (β : ℝ) (e : Link ℤ) (A : Field ℤ (Lie N)) : Field ℤ (Lie N) :=
  fun g => if g ∈ nearLinks β e then A g else 0

theorem cut_near {β : ℝ} {e : Link ℤ} (A : Field ℤ (Lie N)) : ∀ f ∈ nearLinks β e, A f = cut β e A f :=
  fun f hf => by simp [cut, hf]

theorem cut_off {β : ℝ} {e : Link ℤ} (A : Field ℤ (Lie N)) :
    ∀ g ∉ Lib.Graphs.nearFin ⌊Real.log β ^ 4⌋₊ e, cut β e A g = 0 := fun g hg => by
  have : g ∉ nearLinks β e := fun h => hg (Lib.Graphs.mem_nearFin h)
  simp [cut, this]

theorem cut_le {β : ℝ} {e : Link ℤ} {A : Field ℤ (Lie N)} {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ g ∈ nearLinks β e, ‖A g‖ ≤ M) (g : Link ℤ) : ‖cut β e A g‖ ≤ M := by
  unfold cut
  split_ifs with h
  · exact hA g h
  · simpa using hM

variable {ε : ℝ} {K : Construction N ε}

/-- `ofReal` of a constant times a power, monotone in the constant and the exponent. -/
theorem ofReal_pow_mono {β C C' x y : ℝ} (hβ : 1 ≤ β) (hC : C ≤ C') (hC' : 0 ≤ C') (hxy : x ≤ y) :
    ENNReal.ofReal (C * β ^ x) ≤ ENNReal.ofReal (C' * β ^ y) := by
  refine ENNReal.ofReal_le_ofReal ?_
  have h0 : 0 ≤ β ^ x := Real.rpow_nonneg (by linarith) _
  calc C * β ^ x ≤ C' * β ^ x := mul_le_mul_of_nonneg_right hC h0
    _ ≤ C' * β ^ y := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hβ hxy) hC'

/-- **The comparison with the derivative at `0`.** -/
theorem cmp (hloc : _root_.YMFlow.M2.Localisation.Stmt N ε K) {l' : ℕ} (hl : l' + 1 < 3)
    (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) {D Kx : ℝ} (hD : 1 ≤ D) (hK : 0 ≤ Kx) {ε₁ : ℝ} (hε : 0 < ε₁)
    (hnext : ∃ Cn : ℝ, ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m ≤ Dt.M, ∀ (e : Link ℤ)
      (A : Field ℤ (Lie N)), (∀ f, ‖A f‖ ≤ Real.log (Dt.βs m) ^ Kx) →
        wlRowNorm (Dt.R m) (l' + 1) A e D ≤ ENNReal.ofReal (Cn * Dt.βs m ^ (-(u + 1 / 2) + ε₁ / 2))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m ≤ Dt.M, ∀ (f : Link ℤ)
      (A : Field ℤ (Lie N)), (∀ g ∈ nearLinks (Dt.βs m) f, ‖A g‖ ≤ Real.log (Dt.βs m) ^ Kx) →
        coefRowNorm (l' := l') (fun es Xs => (Dt.R m).deriv A es Xs - (Dt.R m).deriv 0 es Xs) f D ≤
          ENNReal.ofReal (C * Dt.βs m ^ (-(u + 1 / 2) + ε₁)) := by
  obtain ⟨Cn, hCn⟩ := hnext
  obtain ⟨CL, hCL⟩ := hloc.2.2.1 u cdec Cdec C2 C3 D hD (max (u + 1 / 2) 0) (le_max_right _ _)
  obtain ⟨Cg, hCg0, hCg⟩ := Lib.Misc.log_rpow_le hK (half_pos hε)
  set dim : ℝ := ((Fintype.card (LieIdx N) : ℕ) : ℝ)
  have hdim : 0 ≤ dim := Nat.cast_nonneg _
  refine ⟨max CL 0 + dim * Cg * max Cn 0, by positivity, fun Dt m hm f A hA => ?_⟩
  have hβ3 := Dt.hyp.three_le m hm
  have hu := Dt.hyp.u_nonneg
  set β := Dt.βs m
  have hβ1 : 1 ≤ β := by linarith
  have hβ0 : 0 < β := by linarith
  have hL : 1 ≤ Real.log β := Lib.Gaussian.one_le_log hβ3
  have hM : 0 ≤ Real.log β ^ Kx := Real.rpow_nonneg (by linarith) _
  have hcut := cut_le hM hA
  have h1 := hCL Dt m hm l' (by omega) A (cut β f A) f (cut_near A)
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ u + 1 / 2)] at h1
  have h2 := row_line (Dt.R m) (Dt.hyp.decay m hm) hl 0 (cut_off (e := f) A) hcut f
    (by linarith : 0 ≤ D) (T := ENNReal.ofReal (Cn * β ^ (-(u + 1 / 2) + ε₁ / 2))) fun s hs => by
      refine hCn Dt m hm f _ fun g => ?_
      rw [zero_add, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (hcut g)
  rw [zero_add] at h2
  have h3 : coefRowNorm (l' := l') (fun es Xs => (Dt.R m).deriv A es Xs - (Dt.R m).deriv 0 es Xs) f D ≤
      1 * coefRowNorm (l' := l') (fun es Xs => (Dt.R m).deriv A es Xs -
        (Dt.R m).deriv (cut β f A) es Xs) f D +
      1 * coefRowNorm (l' := l') (fun es Xs => (Dt.R m).deriv (cut β f A) es Xs -
        (Dt.R m).deriv 0 es Xs) f D :=
    Lib.Gaussian.coefRowNorm_le_add f D fun es as => by
      rw [one_mul, one_mul, ← sub_add_sub_cancel _ ((Dt.R m).deriv (cut β f A) _ _)]
      exact enorm_add_le _ _
  rw [one_mul, one_mul] at h3
  refine h3.trans ((add_le_add h1 h2).trans ?_)
  have hpow : 0 ≤ β ^ (-(u + 1 / 2) + ε₁) := Real.rpow_nonneg hβ0.le _
  rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add (ofReal_pow_mono hβ1 (le_max_left _ _) (le_max_right _ _) (by linarith)) ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc dim * Real.log β ^ Kx * (Cn * β ^ (-(u + 1 / 2) + ε₁ / 2))
      ≤ dim * (Cg * β ^ (ε₁ / 2)) * (max Cn 0 * β ^ (-(u + 1 / 2) + ε₁ / 2)) := by
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left Cn 0)
          (Real.rpow_nonneg hβ0.le _)) (by positivity)).trans ?_
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCg β hβ1) hdim) (by positivity)
    _ = dim * Cg * max Cn 0 * (β ^ (ε₁ / 2) * β ^ (-(u + 1 / 2) + ε₁ / 2)) := by ring
    _ = _ := by
        rw [← Real.rpow_add hβ0]
        congr 2
        ring

end YMFlow.M2.Proofs.Contraction
