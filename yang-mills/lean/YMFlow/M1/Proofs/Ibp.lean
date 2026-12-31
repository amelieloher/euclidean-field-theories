module

public import YMFlow.M1.Statements.Large
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Proofs.Ibp.Reg
public import YMFlow.M1.Proofs.Ibp.Step
public import YMFlow.M1.Proofs.Ibp.Bound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public section

noncomputable section

open Filter Topology MeasureTheory
open scoped ENNReal

namespace YMFlow.M1.Ibp

open YMFlow

variable {N : ℕ} {L : ℕ+}

/-- The bound of the statement: `2 η⁻² eps^(2^(1-j))`. -/
def bnd (η eps : ℝ) (j : ℕ) : ℝ := 2 * (η ^ 2)⁻¹ * eps ^ ((2 : ℝ) ^ (1 - (j : ℝ)))

theorem bnd_succ_sq {η eps : ℝ} (he : 0 < eps) (j : ℕ) :
    bnd η eps (j + 1) ^ 2 = 2 * (η ^ 2)⁻¹ * bnd η eps j := by
  unfold bnd
  have h1 : (2 : ℝ) ^ (1 - ((j + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ (1 - (j : ℝ)) / 2 := by
    rw [show (1 - ((j + 1 : ℕ) : ℝ)) = (1 - (j : ℝ)) - 1 by push_cast; ring,
      Real.rpow_sub (by norm_num), Real.rpow_one]
  have h2 : (eps ^ ((2 : ℝ) ^ (1 - (j : ℝ)) / 2)) ^ 2 = eps ^ ((2 : ℝ) ^ (1 - (j : ℝ))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul he.le]
    congr 1
    push_cast
    ring
  rw [h1, mul_pow, h2]
  ring

theorem mixedDeriv_zero_len {R : Type} [CommRing R] [DecidableEq R] (G : Field R (SU N) → ℝ)
    (As : Fin 0 → Field R (Lie N)) (U : Field R (SU N)) : mixedDeriv G As U = G U := by
  unfold mixedDeriv
  rw [iteratedFDeriv_zero_apply, expSeq_zero_len]

theorem hasDerivAt_one (HC : HaarChart N) {H : Field (Torus L) (SU N) → ℝ}
    (hH : IsCk 1 H Finset.univ) (A : Field (Torus L) (Lie N)) (V : Field (Torus L) (SU N)) :
    HasDerivAt (fun t : ℝ => H (expMul (t • A) V)) (mixedDeriv H (fun _ : Fin 1 => A) V) 0 := by
  have hH' : IsCk ((1 : ℕ) : WithTop ℕ∞) H Finset.univ := by simpa using hH
  have := hasDerivAt_mixedDeriv HC hH' (j := 0) (by norm_num)
    (fun i => i.elim0) A V
  simp only [mixedDeriv_zero_len] at this
  have e : (Fin.cons A (fun i : Fin 0 => i.elim0) : Fin 1 → Field (Torus L) (Lie N)) =
      fun _ : Fin 1 => A := by
    funext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  rwa [e] at this

theorem step (hInv : Facts.Haar.InvStmt N) (HC : HaarChart N)
    (H G : Field (Torus L) (SU N) → ℝ) (μ : Measure (Field (Torus L) (SU N)))
    [IsProbabilityMeasure μ] (c : ℝ)
    (hμ : μ = (haarField L).withDensity fun U => ENNReal.ofReal (Real.exp (c - H U)))
    (k : ℕ) (η eps : ℝ)
    (hH : IsCk 1 H Finset.univ) (hG : IsCk ((k + 1 : ℕ) : WithTop ℕ∞) G Finset.univ)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (he : 0 < eps)
    (hHb : ∀ (e : Link (Torus L)) (A : Field (Torus L) (Lie N)), IsUnitFieldAt e A →
      ∀ U, |mixedDeriv H (fun _ : Fin 1 => A) U| ≤ η⁻¹)
    (hGb : ∀ i : ℕ, 2 ≤ i → i ≤ k + 1 → ∀ (es : Fin i → Link (Torus L))
      (As : Fin i → Field (Torus L) (Lie N)),
      (∀ l, IsUnitFieldAt (es l) (As l)) → ∀ U, |mixedDeriv G As U| ≤ η⁻¹)
    (j : ℕ) (hj : 1 ≤ j) (hjk : j + 1 ≤ k)
    (ih : ∀ (es : Fin j → Link (Torus L)) (As : Fin j → Field (Torus L) (Lie N)),
      (∀ l, IsUnitFieldAt (es l) (As l)) →
        eLpNorm (mixedDeriv G As) 2 μ ≤ ENNReal.ofReal (bnd η eps j))
    (es : Fin (j + 1) → Link (Torus L)) (As : Fin (j + 1) → Field (Torus L) (Lie N))
    (hu : ∀ l, IsUnitFieldAt (es l) (As l)) :
    eLpNorm (mixedDeriv G As) 2 μ ≤ ENNReal.ofReal (bnd η eps (j + 1)) := by
  have hGc : ∀ i, i ≤ k + 1 → ∀ (As : Fin i → Field (Torus L) (Lie N)),
      Continuous (mixedDeriv G As) := fun i hi As => continuous_mixedDeriv HC hG hi As
  have hH' : IsCk ((1 : ℕ) : WithTop ℕ∞) H Finset.univ := by simpa using hH
  have hη : 0 < η⁻¹ := inv_pos.2 hη0
  have hη2 : η⁻¹ ≤ (η ^ 2)⁻¹ := by
    rw [← inv_pow]
    exact le_self_pow₀ ((one_le_inv₀ hη0).2 hη1) (by norm_num)
  have hηη : η⁻¹ * η⁻¹ = (η ^ 2)⁻¹ := by rw [← inv_pow, sq]
  set A := As 0 with hA
  set As' : Fin j → Field (Torus L) (Lie N) := Fin.tail As with hAs'
  have hcons : (Fin.cons A As' : Fin (j + 1) → Field (Torus L) (Lie N)) = As :=
    Fin.cons_self_tail As
  have du : ∀ V, HasDerivAt (fun t : ℝ => mixedDeriv G As' (expMul (t • A) V))
      (mixedDeriv G As V) 0 := fun V => by
    have := hasDerivAt_mixedDeriv HC hG (j := j) (by omega) As' A V
    rwa [hcons] at this
  have du1 : ∀ V, HasDerivAt (fun t : ℝ => mixedDeriv G As (expMul (t • A) V))
      (mixedDeriv G (Fin.cons A As : Fin (j + 2) → Field (Torus L) (Lie N)) V) 0 := fun V =>
    hasDerivAt_mixedDeriv HC hG (j := j + 1) (by omega) As A V
  have hHc : Continuous H := by
    have := continuous_mixedDeriv HC hH' (j := 0) (by norm_num) (fun i => i.elim0)
    have e : mixedDeriv H (fun i : Fin 0 => i.elim0 : Fin 0 → Field (Torus L) (Lie N)) = H := by
      funext U; exact mixedDeriv_zero_len H _ U
    rwa [e] at this
  have hhc : Continuous (mixedDeriv H (fun _ : Fin 1 => A)) :=
    continuous_mixedDeriv HC hH' (j := 1) le_rfl _
  have hb1 : ∀ U, |mixedDeriv G As U| ≤ η⁻¹ := hGb (j + 1) (by omega) (by omega) es As hu
  have hb2 : ∀ U, |mixedDeriv G (Fin.cons A As : Fin (j + 2) → Field (Torus L) (Lie N)) U| ≤ η⁻¹ :=
    hGb (j + 2) (by omega) (by omega) (Fin.cons (es 0) es) _ (by
      intro l
      refine Fin.cases ?_ (fun l => ?_) l
      · simpa using hu 0
      · simpa using hu l)
  have hbh : ∀ U, |mixedDeriv H (fun _ : Fin 1 => A) U| ≤ η⁻¹ := hHb (es 0) A (hu 0)
  have hbK : ∀ U, |mixedDeriv G As U * mixedDeriv H (fun _ : Fin 1 => A) U -
      mixedDeriv G (Fin.cons A As : Fin (j + 2) → Field (Torus L) (Lie N)) U| ≤
      2 * (η ^ 2)⁻¹ := by
    intro U
    calc _ ≤ |mixedDeriv G As U * mixedDeriv H (fun _ : Fin 1 => A) U| +
          |mixedDeriv G (Fin.cons A As : Fin (j + 2) → Field (Torus L) (Lie N)) U| :=
          abs_sub _ _
      _ = |mixedDeriv G As U| * |mixedDeriv H (fun _ : Fin 1 => A) U| +
          |mixedDeriv G (Fin.cons A As : Fin (j + 2) → Field (Torus L) (Lie N)) U| := by
          rw [abs_mul]
      _ ≤ η⁻¹ * η⁻¹ + η⁻¹ := add_le_add
          (mul_le_mul (hb1 U) (hbh U) (abs_nonneg _) hη.le) (hb2 U)
      _ ≤ 2 * (η ^ 2)⁻¹ := by rw [hηη]; linarith
  have hid := ibp_identity hInv c A H (mixedDeriv G As') (mixedDeriv G As)
    (mixedDeriv G (Fin.cons A As : Fin (j + 2) → Field (Torus L) (Lie N)))
    (mixedDeriv H (fun _ : Fin 1 => A)) hHc (hGc j (by omega) _) (hGc (j + 1) (by omega) _)
    (hGc (j + 2) (by omega) _) hhc du du1 (hasDerivAt_one HC hH A)
  rw [← hμ] at hid
  have hK : 0 ≤ 2 * (η ^ 2)⁻¹ := by positivity
  have hl2 := l2_step μ (mixedDeriv G As') (mixedDeriv G As)
    (mixedDeriv G (Fin.cons A As : Fin (j + 2) → Field (Torus L) (Lie N)))
    (mixedDeriv H (fun _ : Fin 1 => A)) (hGc j (by omega) _) (hGc (j + 1) (by omega) _)
    (hGc (j + 2) (by omega) _) hhc _ hK hbK hid
  have hu' := ih (Fin.tail es) As' (fun l => hu l.succ)
  have hb0 : 0 ≤ bnd η eps (j + 1) := by unfold bnd; positivity
  have h3 : eLpNorm (mixedDeriv G As) 2 μ ^ 2 ≤ ENNReal.ofReal (bnd η eps (j + 1)) ^ 2 := by
    refine hl2.trans ?_
    rw [← ENNReal.ofReal_pow hb0, bnd_succ_sq he, ENNReal.ofReal_mul hK]
    exact mul_le_mul_right hu' _
  exact (ENNReal.pow_le_pow_left_iff (by norm_num)).1 h3

theorem proof : ∀ (N : ℕ), (_root_.YMFlow.Facts.Haar.InvStmt N ∧ _root_.YMFlow.Facts.Haar.PosStmt N ∧
    _root_.YMFlow.Facts.Haar.ChartStmt N) → _root_.YMFlow.Ibp.Stmt N := by
  rintro N ⟨hInv, -, -, ⟨HC⟩⟩ L μ H G k η eps hprob ⟨c, hμ⟩ hH hk hη0 hη1 he hG hHb hGb hG1 j hj1 hjk es As hu
  haveI := hprob
  have hmeas : AEStronglyMeasurable (mixedDeriv G As) μ :=
    (continuous_mixedDeriv HC hG (by omega) As).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  have key : ∀ j : ℕ, 1 ≤ j → j ≤ k → ∀ (es : Fin j → Link (Torus L))
      (As : Fin j → Field (Torus L) (Lie N)), (∀ l, IsUnitFieldAt (es l) (As l)) →
      eLpNorm (mixedDeriv G As) 2 μ ≤ ENNReal.ofReal (bnd η eps j) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _ es As hu
      have hAs : As = fun _ : Fin 1 => As 0 := by
        funext i; rw [Fin.fin_one_eq_zero i]
      rw [hAs]
      refine (hG1 (es 0) (As 0) (hu 0)).trans (ENNReal.ofReal_le_ofReal ?_)
      unfold bnd
      simp only [Nat.cast_one, sub_self, Real.rpow_zero, Real.rpow_one]
      have : 1 ≤ (η ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hη0.le hη1)
      nlinarith
    | succ j hj ih =>
      intro hjk es As hu
      exact step hInv HC H G μ c hμ k η eps hH hG hη0 hη1 he hHb hGb j hj (by omega)
        (ih (by omega)) es As hu
  exact key j hj1 hjk es As hu

end YMFlow.M1.Ibp
