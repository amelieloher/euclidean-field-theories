module

public import YMFlow.M3.Statements.Frames
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# x.lineframe

All transports are `ex r = exp(r 𝔷)`, so (i) and (ii) are scalar identities. For (iii) the shifts satisfy
`d/ds e^{s u·D} H = e^{s u·D}(u·D H)` on smooth lines, and the iterated derivatives follow by induction.
-/

public section

noncomputable section

open Matrix
open scoped Matrix.Norms.Frobenius ContDiff

namespace YMFlow.M3.Proofs.LineFrame

open YMFlow YMFlow.M3.LineFrame

variable {N : ℕ}

/-! ## The exponentials `exp(r 𝔷)` -/

private theorem exp_smul_add (A : LieEnd N) (r r' : ℝ) :
    NormedSpace.exp ((r + r') • A) = NormedSpace.exp (r • A) * NormedSpace.exp (r' • A) := by
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left r).smul_right r')

private theorem dot4_perpV (u v : Dir → ℝ) : dot4 u (perpV v) = u 0 * v 1 - u 1 * v 0 := by
  simp [dot4, perpV, OmegaM, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

private theorem Upsilon_eq (X : Lie N) (t : ℝ) (x y : Dir → ℝ) :
    Upsilon X t x y = NormedSpace.exp (((1 / 2 : ℝ) * (x 0 + y 0) * (y 1 - x 1)) • zfrak X t) := rfl

private theorem part1 (X : Lie N) (t : ℝ) (x₀ x₀' u u' : Dir → ℝ) :
    Upsilon X t x₀ (x₀ + u) * Upsilon X t (x₀ + u) (x₀' + u') * Upsilon X t (x₀' + u') x₀' =
      Upsilon X t x₀ x₀' *
        NormedSpace.exp (((1 / 2 : ℝ) * (dot4 u (perpV u') - dot4 (u + u') (perpV (x₀ - x₀')))) •
          zfrak X t) := by
  simp only [Upsilon_eq, ← exp_smul_add, dot4_perpV]
  congr 2
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

private theorem commute_exp {M : LieEnd N} {X : Lie N} (h : Commute (adMat X) M) (t r : ℝ) :
    Commute M (NormedSpace.exp (r • zfrak X t)) :=
  ((h.symm.smul_right t).smul_right r).exp_right

private theorem part2 (X : Lie N) (t : ℝ) (F : (Dir → ℝ) → LieEnd N) (hF : ∀ z, Commute (adMat X) (F z))
    (x₀ x₀' u u' : Dir → ℝ) :
    Upsilon X t x₀ (x₀ + u) * (Upsilon X t (x₀ + u) (x₀' + u') * F ((x₀ + u) - (x₀' + u'))) *
        Upsilon X t (x₀' + u') x₀' =
      Upsilon X t x₀ x₀' * shift1 X t u (shift2 X t u' F) (x₀ - x₀') := by
  have hv : x₀ - x₀' + u - u' = (x₀ + u) - (x₀' + u') := by abel
  have hc : Commute (F ((x₀ + u) - (x₀' + u'))) (Upsilon X t (x₀' + u') x₀') :=
    commute_exp (hF _) t _
  have hs : -(1 / 2 : ℝ) * dot4 u (perpV (x₀ - x₀')) + -(1 / 2) * dot4 u' (perpV (x₀ - x₀' + u)) =
      (1 / 2) * (dot4 u (perpV u') - dot4 (u + u') (perpV (x₀ - x₀'))) := by
    simp only [dot4_perpV, Pi.add_apply, Pi.sub_apply]
    ring
  rw [mul_assoc (Upsilon X t x₀ (x₀ + u)), mul_assoc, hc.eq, ← mul_assoc, ← mul_assoc,
    part1, shift1, shift2, hv, mul_assoc, ← mul_assoc (NormedSpace.exp _), ← exp_smul_add, hs]

/-! ## Smooth lines and the partial derivatives -/

/-- Smooth lines: every entry is `C^∞`. -/
private def Sm (H : (Dir → ℝ) → LieEnd N) : Prop := ∀ α β, ContDiff ℝ ∞ fun z => H z α β

private theorem posDeriv_eq {H : (Dir → ℝ) → LieEnd N} {α β : LieIdx N}
    (h : Differentiable ℝ fun z => H z α β) (i : Dir) (y : Dir → ℝ) :
    posDeriv H i y α β = fderiv ℝ (fun z => H z α β) y (Pi.single i 1) := by
  have h1 : HasDerivAt (fun s : ℝ => y + s • (Pi.single i 1 : Dir → ℝ)) ((1 : ℝ) • (Pi.single i 1 : Dir → ℝ)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add y
  have h2 := (h (y + (0 : ℝ) • Pi.single i 1)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  simp only [zero_smul, add_zero, one_smul] at h2
  exact h2.deriv

private theorem fderiv_dir (f : (Dir → ℝ) → ℝ) (y v : Dir → ℝ) :
    fderiv ℝ f y v = ∑ i, v i * fderiv ℝ f y (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (Pi.single i (v i) : Dir → ℝ) = v i • (Pi.single i 1 : Dir → ℝ) := by
    ext j; by_cases h : j = i <;> simp [h]
  rw [this, map_smul, smul_eq_mul]

private theorem Sm.pd {H : (Dir → ℝ) → LieEnd N} (hH : Sm H) (i : Dir) (α β : LieIdx N) :
    ContDiff ℝ ∞ fun z => posDeriv H i z α β := by
  have hd := contDiff_infty_iff_fderiv.1 (hH α β)
  have : (fun z => posDeriv H i z α β) = fun z => fderiv ℝ (fun z => H z α β) z (Pi.single i 1) :=
    funext fun z => posDeriv_eq hd.1 i z
  rw [this]
  exact hd.2.clm_apply contDiff_const

private theorem contDiff_perpV (i : Dir) : ContDiff ℝ ∞ fun z : Dir → ℝ => perpV z i := by
  simp only [perpV, Matrix.mulVec, dotProduct]
  fun_prop

private theorem Sm.d1 {H : (Dir → ℝ) → LieEnd N} (hH : Sm H) (X : Lie N) (t : ℝ) (u : Dir → ℝ) :
    Sm (uD1 X t u H) := by
  intro α β
  have hP := hH.pd
  have hH' : ∀ α β, ContDiff ℝ ∞ fun z => H z α β := hH
  have hq := contDiff_perpV
  simp only [uD1, Dop1, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, smul_eq_mul]
  fun_prop

private theorem Sm.d2 {H : (Dir → ℝ) → LieEnd N} (hH : Sm H) (X : Lie N) (t : ℝ) (u : Dir → ℝ) :
    Sm (uD2 X t u H) := by
  intro α β
  have hP := hH.pd
  have hH' : ∀ α β, ContDiff ℝ ∞ fun z => H z α β := hH
  have hq := contDiff_perpV
  simp only [uD2, Dop2, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.mul_apply, smul_eq_mul]
  fun_prop

/-! ## The derivative of `s ↦ exp(s w) H(x + s v)` -/

/-- The entry `(a,c)` as a continuous linear map. -/
private def entryL (a c : LieIdx N) : LieEnd N →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M a c, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

private theorem hasDerivAt_entry {H : (Dir → ℝ) → LieEnd N} (hH : Sm H) (w : LieEnd N) (x v : Dir → ℝ)
    (α β : LieIdx N) (s : ℝ) :
    HasDerivAt (fun s : ℝ => (NormedSpace.exp (s • w) * H (x + s • v)) α β)
      ((NormedSpace.exp (s • w) * (w * H (x + s • v) + ∑ i, v i • posDeriv H i (x + s • v))) α β) s := by
  have hE : ∀ γ, HasDerivAt (fun s : ℝ => NormedSpace.exp (s • w) α γ)
      ((NormedSpace.exp (s • w) * w) α γ) s :=
    fun γ => (entryL α γ).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const w s)
  have hL : HasDerivAt (fun s : ℝ => x + s • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  have hG : ∀ γ, HasDerivAt (fun s : ℝ => H (x + s • v) γ β)
      (∑ i, v i * posDeriv H i (x + s • v) γ β) s := by
    intro γ
    have hd : Differentiable ℝ fun z => H z γ β := (hH γ β).differentiable (by simp)
    have h1 := (hd (x + s • v)).hasFDerivAt.comp_hasDerivAt s hL
    rw [fderiv_dir] at h1
    simp only [← posDeriv_eq hd] at h1
    exact h1
  have h2 : HasDerivAt (fun s : ℝ => ∑ γ, NormedSpace.exp (s • w) α γ * H (x + s • v) γ β)
      (∑ γ, ((NormedSpace.exp (s • w) * w) α γ * H (x + s • v) γ β +
        NormedSpace.exp (s • w) α γ * ∑ i, v i * posDeriv H i (x + s • v) γ β)) s :=
    HasDerivAt.fun_sum fun γ _ => (hE γ).fun_mul (hG γ)
  convert h2 using 1
  · funext s
    exact Matrix.mul_apply
  · rw [Matrix.mul_add, ← Matrix.mul_assoc, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp [Matrix.sum_apply, Finset.mul_sum]

/-! ## The derivatives of the shifts -/

private theorem dot4_smul_left (s : ℝ) (u v : Dir → ℝ) : dot4 (s • u) v = s * dot4 u v := by
  simp only [dot4, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem dot4_perpV_shift (u x : Dir → ℝ) (r : ℝ) : dot4 u (perpV (x + r • u)) = dot4 u (perpV x) := by
  simp only [dot4_perpV, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem shift1_eq (X : Lie N) (t : ℝ) (u : Dir → ℝ) (H : (Dir → ℝ) → LieEnd N) (x : Dir → ℝ) (s : ℝ) :
    shift1 X t (s • u) H x =
      NormedSpace.exp (s • ((-(1 / 2 : ℝ) * dot4 u (perpV x)) • zfrak X t)) * H (x + s • u) := by
  rw [shift1, smul_smul, dot4_smul_left]
  congr 3
  ring

private theorem shift2_eq (X : Lie N) (t : ℝ) (u : Dir → ℝ) (H : (Dir → ℝ) → LieEnd N) (x : Dir → ℝ) (s : ℝ) :
    shift2 X t (s • u) H x =
      NormedSpace.exp (s • ((-(1 / 2 : ℝ) * dot4 u (perpV x)) • zfrak X t)) * H (x + s • -u) := by
  rw [shift2, smul_smul, dot4_smul_left, smul_neg, ← sub_eq_add_neg]
  congr 3
  ring

private theorem uD1_eq (X : Lie N) (t : ℝ) (u : Dir → ℝ) (H : (Dir → ℝ) → LieEnd N) (y : Dir → ℝ) :
    uD1 X t u H y = (-(1 / 2 : ℝ) * dot4 u (perpV y)) • zfrak X t * H y + ∑ i, u i • posDeriv H i y := by
  simp only [uD1, Dop1, smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul, dot4,
    Matrix.smul_mul, neg_mul, Finset.mul_sum]
  have hc : (∑ i, -(1 / 2 * (u i * perpV y i))) = -(∑ i, u i * (1 / 2 * perpV y i)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hc, neg_smul]
  abel

private theorem uD2_eq (X : Lie N) (t : ℝ) (u : Dir → ℝ) (H : (Dir → ℝ) → LieEnd N) (y : Dir → ℝ) :
    uD2 X t u H y = (-(1 / 2 : ℝ) * dot4 u (perpV y)) • zfrak X t * H y + ∑ i, (-u) i • posDeriv H i y := by
  simp only [uD2, Dop2, smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul, dot4,
    Matrix.smul_mul, neg_mul, Finset.mul_sum, Pi.neg_apply, smul_neg, neg_smul]
  have hc : (∑ i, -(1 / 2 * (u i * perpV y i))) = -(∑ i, u i * (1 / 2 * perpV y i)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hc, neg_smul]
  abel

private theorem hasDerivAt_shift1 {H : (Dir → ℝ) → LieEnd N} (hH : Sm H) (X : Lie N) (t : ℝ)
    (u x : Dir → ℝ) (α β : LieIdx N) (s : ℝ) :
    HasDerivAt (fun s : ℝ => shift1 X t (s • u) H x α β) (shift1 X t (s • u) (uD1 X t u H) x α β) s := by
  simp only [shift1_eq]
  rw [uD1_eq, dot4_perpV_shift]
  exact hasDerivAt_entry hH _ x u α β s

private theorem hasDerivAt_shift2 {H : (Dir → ℝ) → LieEnd N} (hH : Sm H) (X : Lie N) (t : ℝ)
    (u x : Dir → ℝ) (α β : LieIdx N) (s : ℝ) :
    HasDerivAt (fun s : ℝ => shift2 X t (s • u) H x α β) (shift2 X t (s • u) (uD2 X t u H) x α β) s := by
  simp only [shift2_eq]
  have h := dot4_perpV_shift u x (-s)
  rw [neg_smul, ← smul_neg] at h
  rw [uD2_eq, h]
  exact hasDerivAt_entry hH _ x (-u) α β s

/-! ## Iterated derivatives -/

private theorem iterate_mem {α : Type} {P : α → Prop} {A : α → α} (hA : ∀ H, P H → P (A H)) :
    ∀ (n : ℕ) (H : α), P H → P (A^[n] H)
  | 0, _, hH => hH
  | n + 1, H, hH => iterate_mem hA n (A H) (hA H hH)

/-- If `d/ds Φ(s,H) = Φ(s,AH)` on a class preserved by `A`, then the `n`-th derivative is `Φ(s,Aⁿ H)`. -/
private theorem iteratedDeriv_iter {α : Type} {P : α → Prop} (A : α → α) (Φ : ℝ → α → ℝ)
    (hA : ∀ H, P H → P (A H)) (hΦ : ∀ H, P H → ∀ s, HasDerivAt (fun s => Φ s H) (Φ s (A H)) s) :
    ∀ (n : ℕ) (H : α), P H → iteratedDeriv n (fun s => Φ s H) = fun s => Φ s (A^[n] H) := by
  intro n
  induction n with
  | zero => intro H _; simp
  | succ n ih =>
    intro H hH
    have hd : deriv (fun s => Φ s H) = fun s => Φ s (A H) := funext fun s => (hΦ H hH s).deriv
    rw [iteratedDeriv_succ', hd, ih _ (hA H hH), Function.iterate_succ]
    rfl

private theorem part3 (X : Lie N) (t : ℝ) (F : (Dir → ℝ) → LieEnd N) (hF : ∀ α β, ContDiff ℝ ∞ fun z => F z α β)
    (u u' x : Dir → ℝ) (n n' : ℕ) (α β : LieIdx N) :
    iteratedDeriv n (fun s : ℝ =>
        iteratedDeriv n' (fun s' : ℝ => shift1 X t (s • u) (shift2 X t (s' • u') F) x α β) 0) 0 =
      (uD1 X t u)^[n] ((uD2 X t u')^[n'] F) x α β := by
  have h0 : ∀ K : (Dir → ℝ) → LieEnd N, shift2 X t ((0 : ℝ) • u') K = K := fun K => by
    funext y
    simp [shift2, dot4]
  have hin : ∀ s : ℝ, iteratedDeriv n' (fun s' : ℝ => shift1 X t (s • u) (shift2 X t (s' • u') F) x α β) 0 =
      shift1 X t (s • u) ((uD2 X t u')^[n'] F) x α β := by
    intro s
    rw [iteratedDeriv_iter (P := Sm) (uD2 X t u')
      (fun s' H => shift1 X t (s • u) (shift2 X t (s' • u') H) x α β) (fun H hH => hH.d2 X t u')
      (fun H hH s' => ?_) n' F hF]
    · simp only [h0]
    · simp only [shift1, Matrix.mul_apply]
      exact HasDerivAt.fun_sum fun γ _ => (hasDerivAt_shift2 hH X t u' _ γ β s').const_mul _
  simp only [hin]
  rw [iteratedDeriv_iter (P := Sm) (uD1 X t u) (fun s H => shift1 X t (s • u) H x α β)
    (fun H hH => hH.d1 X t u) (fun H hH s => hasDerivAt_shift1 hH X t u x α β s) n _
    (iterate_mem (fun H hH => hH.d2 X t u') n' F hF)]
  simp [shift1, dot4]

theorem proof : ∀ (N : ℕ), _root_.YMFlow.M3.LineFrame.Stmt N :=
  fun _ => ⟨part1, part2, fun X t F hF => part3 X t F hF⟩

end YMFlow.M3.Proofs.LineFrame
