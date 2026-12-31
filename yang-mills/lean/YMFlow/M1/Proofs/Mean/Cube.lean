module

public import YMFlow.M1.Proofs.Mean.Level
public import YMFlow.M1.Proofs.Mean.Count
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Defs.Nodes
public import Mathlib.Tactic.Group
public import YMFlow.Defs.Measure
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Constructions.Pi
public import YMFlow.Lib.Haar.Haar01
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.SUChart.SUChart06

/-!
# Mean: `S_{Y₀}`, `𝒢₀`, `𝒵₀`

The facts of Statements 2.8 and Fact 2.5(a) which are used (`SUF`); `|S_{Y₀}| ≤ C α R⁴` by the path lemma
(`V̄` differs from `1` on at most `4R⁴` links); `𝒵₀ ≥ exp(-A) a^{4R⁴}` when `𝒢₀` contains the fields with `|V_e| ≤ s`
on the links internal to `Y₀`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M1.Mean

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The facts of Statement 2.8 and of Fact 2.5(a) which the proof uses. -/
structure SUF (N : ℕ) where
  pos : 0 < N
  prod : ∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W
  conj : ∀ V g : SU N, absSU (g * V * g⁻¹) = absSU V
  inv : ∀ V : SU N, absSU V⁻¹ = absSU V
  Clog : ℝ
  Clog_pos : 0 < Clog
  log : ∀ V : SU N, ∃ A : Lie N, expSU A = V ∧ ‖A‖ ≤ Clog * absSU V
  csu : ℝ
  csu_pos : 0 < csu
  ball : ∀ r : ℝ, 0 < r → r ≤ 2 →
    ENNReal.ofReal (csu * r ^ (N ^ 2 - 1)) ≤ haarSU N {V | absSU V ≤ r}
  haar_inv : (haarSU N).map (·⁻¹) = haarSU N

theorem SUF.exists (hN : 2 ≤ N) (hInv : Facts.Haar.InvStmt N) (hSU : Facts.SU.Stmt N) :
    Nonempty (SUF N) := by
  obtain ⟨hprod, hconj, hinv, -, ⟨Cl, hCl, hlog⟩, -, cs, hcs, -, hball⟩ := hSU hN
  exact ⟨⟨by omega, hprod, hconj, hinv, Cl, hCl, hlog, cs, hcs, hball, hInv.2.2⟩⟩

section Hol

variable (S : SUF N)

include S

/-- `d(ab, a'b') ≤ d(a, a') + d(b, b')` for `d(a, a') = |a a'⁻¹|`. -/
theorem dist_mul (a a' b b' : SU N) :
    absSU (a * b * (a' * b')⁻¹) ≤ absSU (a * a'⁻¹) + absSU (b * b'⁻¹) := by
  have e : a * b * (a' * b')⁻¹ = (a * (b * b'⁻¹) * a⁻¹) * (a * a'⁻¹) := by group
  rw [e]
  have := S.prod (a * (b * b'⁻¹) * a⁻¹) (a * a'⁻¹)
  rw [S.conj] at this
  linarith

theorem dist_inv (a a' : SU N) : absSU (a⁻¹ * (a'⁻¹)⁻¹) = absSU (a * a'⁻¹) := by
  have e : a⁻¹ * (a'⁻¹)⁻¹ = a⁻¹ * (a * a'⁻¹)⁻¹ * a⁻¹⁻¹ := by group
  rw [e, S.conj, S.inv]

theorem abs_le_dist (a a' : SU N) : absSU a ≤ absSU a' + absSU (a * a'⁻¹) := by
  have e : a = (a * a'⁻¹) * a' := by group
  have := S.prod (a * a'⁻¹) a'
  rw [← e] at this
  linarith

/-- Perturbation of a holonomy. -/
theorem hol_perturb {L : ℕ+} (U U' : Field (Torus L) (SU N))
    (p : Plaq (Torus L)) {ρ : ℝ} (h : ∀ l, absSU (U (p.links l) * (U' (p.links l))⁻¹) ≤ ρ) :
    absSU (hol U p) ≤ absSU (hol U' p) + 4 * ρ := by
  have h0 : absSU (U (p.1, p.2.1.1) * (U' (p.1, p.2.1.1))⁻¹) ≤ ρ := h 0
  have h1 : absSU (U (p.1 + unit p.2.1.1, p.2.1.2) * (U' (p.1 + unit p.2.1.1, p.2.1.2))⁻¹) ≤ ρ :=
    h 1
  have h2 : absSU (U (p.1 + unit p.2.1.2, p.2.1.1) * (U' (p.1 + unit p.2.1.2, p.2.1.1))⁻¹) ≤ ρ :=
    h 2
  have h3 : absSU (U (p.1, p.2.1.2) * (U' (p.1, p.2.1.2))⁻¹) ≤ ρ := h 3
  have hd := abs_le_dist S (hol U p) (hol U' p)
  have k1 := dist_mul S (U (p.1, p.2.1.1) * U (p.1 + unit p.2.1.1, p.2.1.2) *
    (U (p.1 + unit p.2.1.2, p.2.1.1))⁻¹) (U' (p.1, p.2.1.1) * U' (p.1 + unit p.2.1.1, p.2.1.2) *
    (U' (p.1 + unit p.2.1.2, p.2.1.1))⁻¹) (U (p.1, p.2.1.2))⁻¹ (U' (p.1, p.2.1.2))⁻¹
  have k2 := dist_mul S (U (p.1, p.2.1.1) * U (p.1 + unit p.2.1.1, p.2.1.2))
    (U' (p.1, p.2.1.1) * U' (p.1 + unit p.2.1.1, p.2.1.2))
    (U (p.1 + unit p.2.1.2, p.2.1.1))⁻¹ (U' (p.1 + unit p.2.1.2, p.2.1.1))⁻¹
  have k3 := dist_mul S (U (p.1, p.2.1.1)) (U' (p.1, p.2.1.1))
    (U (p.1 + unit p.2.1.1, p.2.1.2)) (U' (p.1 + unit p.2.1.1, p.2.1.2))
  rw [dist_inv S] at k1 k2
  have e1 : hol U p = U (p.1, p.2.1.1) * U (p.1 + unit p.2.1.1, p.2.1.2) *
    (U (p.1 + unit p.2.1.2, p.2.1.1))⁻¹ * (U (p.1, p.2.1.2))⁻¹ := rfl
  have e2 : hol U' p = U' (p.1, p.2.1.1) * U' (p.1 + unit p.2.1.1, p.2.1.2) *
    (U' (p.1 + unit p.2.1.2, p.2.1.1))⁻¹ * (U' (p.1, p.2.1.2))⁻¹ := rfl
  rw [← e1, ← e2] at k1
  linarith

end Hol

section Bound

variable {F : Flow K} {m : ℕ} {hm : F.Def m} {Cp : ℝ} (hb : Pointwise.Body F m hm Cp) (S : SUF N)

include hb S in
theorem SY0_bound (R : ℕ) (V : Field (Torus (F.side m)) (SU N)) :
    |F.SY0 m hm R V| ≤ Cp * F.βs m * (S.Clog * (2 * (4 * (R : ℝ) ^ 4))) := by
  classical
  have h := lip_S hb S.log (1 : Field (Torus (F.side m)) (SU N)) (restrictY0 R V)
  unfold Flow.SY0
  have hM : 0 ≤ Cp * F.βs m := (lineBound_S hb).nonneg
  refine h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ S.Clog_pos.le) hM)
  have h1 : ∀ e : Link (Torus (F.side m)), absSU (restrictY0 R V e * ((1 : Field (Torus (F.side m)) (SU N)) e)⁻¹) ≤
      if InternalY0 R e then 2 else 0 := by
    intro e
    simp only [Pi.one_apply, inv_one, mul_one]
    unfold restrictY0
    by_cases he : InternalY0 R e
    · simp only [he, if_true]; exact Lib.Misc.absSU_le_two _
    · simp only [he, if_false]; exact (Lib.SUChart.absSU_one' S.pos).le
  refine (Finset.sum_le_sum fun e _ => h1 e).trans ?_
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have := card_links_Y0_le (L := F.side m) R
  have h2 : ((Finset.univ.filter fun e : Link (Torus (F.side m)) => InternalY0 R e).card : ℝ) ≤
      4 * (R : ℝ) ^ 4 := by exact_mod_cast this
  nlinarith

end Bound

end YMFlow.M1.Mean
