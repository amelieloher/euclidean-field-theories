module

public import YMFlow.M1.Proofs.Taylor.Lik3
public import YMFlow.M1.Proofs.Taylor.DirSum
public import YMFlow.M1.Proofs.Taylor.Count
import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor10

/-!
# The likelihood terms along fine and coarse directions (for Statement 6.5)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Taylor

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- `A' ↦ T_f(A', b)` is affine with linear part `T_f(·, 0)`. -/
theorem Tf_split (L : ℕ+) (z : Pt ℤ) (A' : Field (Torus L) (Lie N)) (b : Lie N) :
    Tf K L z (A', b) = Tf K L z (0, b) + (Tf K L z).comp (ContinuousLinearMap.inl ℝ _ (Lie N)) A' := by
  rw [ContinuousLinearMap.comp_apply, ← map_add]
  simp

theorem dirDeriv_likA {j : ℕ} (L : ℕ+) (z : Pt ℤ) (i : Dir) (s : ℝ) (A : Field (Torus L) (Lie N))
    (b : Lie N) (es : Fin j → Link (Torus L)) (Xs : Fin j → Lie N)
    (hg : ContDiffAt ℝ j (likFun K i s) (Tf K L z (A, b))) :
    dirDeriv (fun A' => likFun K i s (Tf K L z (A', b))) A es Xs =
      iteratedFDeriv ℝ j (likFun K i s) (Tf K L z (A, b)) (fun k => Tf K L z (atLink (es k) (Xs k), 0)) := by
  have h := Lib.Taylor.dirDeriv_comp_aff (likFun K i s) ((Tf K L z).comp (ContinuousLinearMap.inl ℝ _ (Lie N)))
    (Tf K L z (0, b)) A es Xs (by rw [← Tf_split]; exact hg)
  have e : (fun A' => likFun K i s (Tf K L z (A', b))) =
      fun A' => likFun K i s (Tf K L z (0, b) + (Tf K L z).comp (ContinuousLinearMap.inl ℝ _ (Lie N)) A') := by
    funext A'; rw [Tf_split]
  rw [e, h, ← Tf_split]
  rfl

/-- The coarse-field part `B' ↦ (0, B'_f)` followed by `T_f`. -/
def MBf (K : Construction N ε) (L : ℕ+) (z : Pt ℤ) {R : Type} (f : Link R) :
    Field R (Lie N) →L[ℝ] Wp K :=
  (Tf K L z).comp ((ContinuousLinearMap.inr ℝ (Field (Torus L) (Lie N)) (Lie N)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Link R => Lie N) f))

theorem MBf_apply (L : ℕ+) (z : Pt ℤ) {R : Type} (f : Link R) (B : Field R (Lie N)) :
    MBf K L z f B = Tf K L z (0, B f) := rfl

theorem Tf_split_B (L : ℕ+) (z : Pt ℤ) (A : Field (Torus L) (Lie N)) (b : Lie N) :
    Tf K L z (A, b) = Tf K L z (A, 0) + Tf K L z (0, b) := by
  rw [← map_add]; simp

theorem dirDeriv_likB {j : ℕ} (L : ℕ+) (z : Pt ℤ) (i : Dir) (s : ℝ) (A : Field (Torus L) (Lie N))
    {R : Type} [CommRing R] [DecidableEq R] [Fintype (Link R)] (B : Field R (Lie N)) (f : Link R)
    (es : Fin j → Link R) (Xs : Fin j → Lie N)
    (hg : ContDiffAt ℝ j (likFun K i s) (Tf K L z (A, B f))) :
    dirDeriv (fun B' => likFun K i s (Tf K L z (A, B' f))) B es Xs =
      iteratedFDeriv ℝ j (likFun K i s) (Tf K L z (A, B f))
        (fun k => Tf K L z (0, atLink (es k) (Xs k) f)) := by
  have h := Lib.Taylor.dirDeriv_comp_aff (likFun K i s) (MBf K L z f) (Tf K L z (A, 0)) B es Xs
    (by rw [MBf_apply, ← Tf_split_B]; exact hg)
  have e : (fun B' : Field R (Lie N) => likFun K i s (Tf K L z (A, B' f))) =
      fun B' => likFun K i s (Tf K L z (A, 0) + MBf K L z f B') := by
    funext B'; rw [MBf_apply, ← Tf_split_B]
  rw [e, h, MBf_apply, ← Tf_split_B]
  rfl

theorem norm_atLink_le {R : Type} [DecidableEq R] [Fintype (Link R)] (e : Link R) {X : Lie N}
    (hX : ‖X‖ ≤ 1) : ‖atLink e X‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun g => ?_
  by_cases h : g = e
  · subst h; simpa [atLink] using hX
  · simp [atLink, h]

theorem norm_Tf_atLink_le (L : ℕ+) (z : Pt ℤ) (e : Link (Torus L)) {X : Lie N} (hX : ‖X‖ ≤ 1) :
    ‖Tf K L z (atLink e X, 0)‖ ≤ 1 :=
  (norm_Tf_le K L z _).trans (by
    simpa using max_le (norm_atLink_le e hX) zero_le_one)

theorem norm_Tf_B_le (L : ℕ+) (z : Pt ℤ) {R : Type} [DecidableEq R] [Fintype (Link R)] (f f₀ : Link R)
    {X : Lie N} (hX : ‖X‖ ≤ 1) : ‖Tf K L z (0, atLink f₀ X f)‖ ≤ 1 := by
  refine (norm_Tf_le K L z _).trans ?_
  have : ‖atLink f₀ X f‖ ≤ 1 := by
    have := norm_le_pi_norm (atLink f₀ X) f
    exact this.trans (norm_atLink_le f₀ hX)
  simpa using max_le (by simp : ‖(0 : Field (Torus L) (Lie N))‖ ≤ 1) this

/-- The `A`-derivative of a likelihood term vanishes if the link is not seen by the term. -/
theorem Tf_atLink_eq_zero (L : ℕ+) (z : Pt ℤ) (e : Link (Torus L)) (X : Lie N)
    (h : ¬ ∃ g ∈ Lib.Taylor.XB K, projLink L (g.1 + z, g.2) = e) : Tf K L z (atLink e X, 0) = 0 := by
  have : lamF K L z (atLink e X) = 0 := by
    funext g
    rw [lamF_apply]
    have : projLink L (g.1.1 + z, g.1.2) ≠ e := fun hh => h ⟨g.1, g.2, hh⟩
    simp [atLink, this]
  simp [Tf, this]

end YMFlow.M1.Taylor
