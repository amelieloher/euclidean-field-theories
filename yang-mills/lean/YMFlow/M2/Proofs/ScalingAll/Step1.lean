module

public import YMFlow.M2.Proofs.ScalingAll.KBnd
public import YMFlow.M2.Proofs.ScalingAll.BodyK
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.Series.Series03
import YMFlow.Lib.Torus.Torus10

/-!
# One step: `J_n^*K_n = K_{n+1} - K_{n+1}²`

The symbol of `J_n^*K_n` is `K̂'ᴴ ⟨C K̂ C⟩₁ K̂' = K̂' ⟨C⟩₁ K̂'` (`⟨·⟩₁` the conjugated symbol of one step),
and by (e.covstep) `C' = Π(1 + ⟨C⟩₁)Π`, so it is `K̂' C' K̂' - K̂'ΠK̂' = K̂' - K̂'²`; a translation invariant
kernel with summable columns is determined by its symbol.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow Matrix MeasureTheory

/-- **Uniqueness**: a translation invariant kernel with summable columns and vanishing symbol vanishes. -/
theorem kern_eq_zero {X : Kern} (hT : X.TransInv) {M : ℝ} (hX : Lib.Series.ColB X M)
    (h0 : ∀ q, X.symbolK q = 0) : X = 0 := by
  funext e f
  obtain ⟨x, i⟩ := e
  obtain ⟨y, i'⟩ := f
  have hTI := hT (-y) (x, i) (y, i')
  simp only [add_neg_cancel] at hTI
  rw [← hTI]
  have h := l1_inv (col X (0, i')) (hX (0, i')).1 (x + -y) i
  have hz : ∀ q, fourierField (col X (0, i')) q i = 0 := fun q => by
    rw [← symbol_col hT, h0]; rfl
  simp only [hz, mul_zero, integral_zero] at h
  have := (mul_eq_zero.1 h.symm).resolve_left two_pi_pow_ne
  exact_mod_cast this

theorem ColB.sub {A B : Kern} {a b : ℝ} (hA : Lib.Series.ColB A a) (hB : Lib.Series.ColB B b) : Lib.Series.ColB (A - B) (a + b) := by
  rw [Lib.Torus.colB_iff_rowB]
  have : (A - B).transpose = A.transpose - B.transpose := rfl
  rw [this]
  exact RowB.sub ((Lib.Torus.colB_iff_rowB _ _).1 hA) ((Lib.Torus.colB_iff_rowB _ _).1 hB)

theorem fm_ne_zero {ℓ : ℝ} (hℓ : 0 < ℓ) {u : Dir → ℝ} (hu : u ∈ kbox) (h0 : u ≠ 0) (z : Pt ℤ) :
    Lib.Haar.fm ℓ z u ≠ 0 := by
  intro hz
  apply h0
  funext α
  have h1 := congrFun hz α
  simp only [Lib.Haar.fm, Pi.zero_apply, div_eq_zero_iff, hℓ.ne', or_false] at h1
  have hb := hu.1 α
  have hb' := hu.2 α
  simp only at hb hb'
  have hp := Real.pi_pos
  have hzα : z α = 0 := by
    by_contra hne
    have : (1 : ℝ) ≤ |(z α : ℝ)| := by
      have := Int.one_le_abs hne
      exact_mod_cast this
    have : 2 * Real.pi ≤ |u α| := by
      rw [show u α = -(2 * Real.pi * z α) by linarith, abs_neg, abs_mul, abs_of_pos (by positivity)]
      nlinarith
    have := abs_le.2 ⟨hb, hb'⟩
    linarith
  rw [hzα] at h1
  simp only [Int.cast_zero, mul_zero, add_zero] at h1
  exact h1

/-- The algebra of the step: `K̂'ᴴ S K̂' = K̂' - K̂'²` when `C' = Π(1+S)Π`, `K̂' = ΠK̂'Π` Hermitian and
`K̂'C'K̂' = K̂'`. -/
theorem step_algebra {Kh C' S P : Matrix Dir Dir ℂ} (hH : Khᴴ = Kh) (hP : P * P = P)
    (hKP : Kh = P * Kh * P) (hC : C' = P * (1 + S) * P) (hKCK : Kh * C' * Kh = Kh) :
    Khᴴ * S * Kh = Kh - Kh * Kh := by
  have h1 : Kh * P = Kh := by
    conv_lhs => rw [hKP]
    rw [Matrix.mul_assoc, hP]; exact hKP.symm
  have h2 : P * Kh = Kh := by
    conv_lhs => rw [hKP]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP]; exact hKP.symm
  have h3 : Kh * C' * Kh = Kh * Kh + Kh * S * Kh := by
    rw [hC]
    calc Kh * (P * (1 + S) * P) * Kh = (Kh * P) * (1 + S) * (P * Kh) := by
          simp only [Matrix.mul_assoc]
      _ = Kh * (1 + S) * Kh := by rw [h1, h2]
      _ = Kh * Kh + Kh * S * Kh := by rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
  rw [hH]
  exact eq_sub_of_add_eq' (hKCK.symm.trans h3).symm

end YMFlow.M2.Proofs.ScalingAll
