module

public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.Taylor

/-!
# Taylor estimates for SpinHarmonicExpansion

Taylor remainder and its Fréchet derivative for the expansion at L3472–L3475.
-/

public section

noncomputable section

namespace SigmaModel.SpinHarmonic

open Set
open scoped Nat

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Taylor coefficients evaluated on repeated copies of the displacement. -/
@[expose] def diagonalTaylor (f : E → F) (m : ℕ) (w : E) : F :=
  (m.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ m f 0 (fun _ => w)

theorem ray_iteratedDeriv (f : E → F) {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (m : ℕ) (w : E) (t : ℝ) (ht : t • w ∈ U) :
    iteratedDeriv m (fun s : ℝ => f (s • w)) t =
      iteratedFDeriv ℝ m f (t • w) (fun _ => w) := by
  let A := (ContinuousLinearMap.id ℝ ℝ).smulRight w
  have hpre : IsOpen (A ⁻¹' U) := A.continuous.isOpen_preimage _ hU
  have ht' : t ∈ A ⁻¹' U := ht
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change iteratedFDeriv ℝ m (f ∘ A) t (fun _ => 1) = _
  rw [← iteratedFDerivWithin_of_isOpen m hpre ht',
    A.iteratedFDerivWithin_comp_right hf hU.uniqueDiffOn hpre.uniqueDiffOn ht' (by simp),
    iteratedFDerivWithin_of_isOpen m hU (show A t ∈ U from ht)]
  simp [A]

private theorem ray_taylor_bound (f : E → F) {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (k : ℕ) (w : E)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, t • w ∈ U) (M : ℝ)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (k + 1) f (t • w)‖ ≤ M) :
    ‖f w - ∑ m ∈ Finset.range (k + 1), diagonalTaylor f m w‖ ≤ M * ‖w‖ ^ (k + 1) := by
  let A := (ContinuousLinearMap.id ℝ ℝ).smulRight w
  let F₁ := f ∘ A
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) F₁ (Icc 0 1) :=
    hf.comp A.contDiff.contDiffOn hw
  have h01 : (0 : ℝ) < 1 := zero_lt_one
  have hd (m : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      iteratedDerivWithin m F₁ (Icc 0 1) t =
        iteratedFDeriv ℝ m f (t • w) (fun _ => w) := by
    have hlocal : ContDiffAt ℝ (⊤ : ℕ∞) F₁ t :=
      (hf.contDiffAt (hU.mem_nhds (hw t ht))).comp t A.contDiff.contDiffAt
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc h01)
      (hlocal.of_le (by simp)) ht]
    exact ray_iteratedDeriv f hU hf m w t (hw t ht)
  have hb := taylor_mean_remainder_bound (n := k) (C := M * ‖w‖ ^ (k + 1)) h01.le
    (hs.of_le (by simp)) (right_mem_Icc.mpr h01.le) (fun t ht => by
      rw [hd _ _ ht]
      refine ((iteratedFDeriv ℝ (k + 1) f (t • w)).le_opNorm _).trans ?_
      simpa using mul_le_mul_of_nonneg_right (hM t ht) (pow_nonneg (norm_nonneg w) (k + 1)))
  have he : taylorWithinEval F₁ k (Icc 0 1) 0 1 =
      ∑ m ∈ Finset.range (k + 1), diagonalTaylor f m w := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro m _
    simp [hd m 0 (left_mem_Icc.mpr h01.le), diagonalTaylor]
  rw [he] at hb
  have hM₀ := (norm_nonneg _).trans (hM 1 (right_mem_Icc.mpr h01.le))
  have hk : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  simpa [F₁, A] using hb.trans (by
    simp only [sub_zero, one_pow, mul_one]
    exact div_le_self (by positivity) hk)

private theorem derivative_diagonalTaylor (f : E → F) (hf : ContDiffAt ℝ (⊤ : WithTop ℕ∞) f 0)
    (m : ℕ) (w : E) :
    ∃ L : E →L[ℝ] F, HasFDerivAt (diagonalTaylor f (m + 1)) L w ∧
      ∀ v, L v = diagonalTaylor (fderiv ℝ f) m w v := by
  let D := iteratedFDeriv ℝ (m + 1) f 0
  let A : E →L[ℝ] (Fin (m + 1) → E) :=
    ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ E
  have h := ((D.hasFDerivAt (A w)).comp w A.hasFDerivAt).const_smul
    ((m + 1).factorial : ℝ)⁻¹
  refine ⟨_, h, fun v => ?_⟩
  change ((m + 1).factorial : ℝ)⁻¹ •
    (D.linearDeriv (fun _ => w)) (fun _ => v) = _
  rw [D.linearDeriv_apply]
  have hsym (i : Fin (m + 1)) :
      D (Function.update (fun _ => w) i v) =
        D (Function.update (fun _ => w) (Fin.last m) v) := by
    have he : (Function.update (fun _ => w) (Fin.last m) v) ∘
        Equiv.swap i (Fin.last m) = Function.update (fun _ => w) i v := by
      funext j
      have hj : Equiv.swap i (Fin.last m) j = Fin.last m ↔ j = i :=
        (Equiv.swap i (Fin.last m)).apply_eq_iff_eq.symm.trans
          (by simp)
      simp [Function.comp_apply, Function.update_apply, hj]
    rw [← he]
    exact hf.iteratedFDeriv_comp_perm _ _
  simp_rw [hsym]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_right_comm,
    inv_mul_cancel₀ (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0), one_mul]
  unfold D
  rw [iteratedFDeriv_succ_apply_right]
  have hi : Fin.init (Function.update (fun _ : Fin (m + 1) => w) (Fin.last m) v) = fun _ => w := by
    funext j
    simp [Fin.init]
  rw [hi, Function.update_self]
  rfl

/-- Subtracting the fourth-order Taylor polynomial leaves a fifth-order remainder. -/
@[expose] def taylorError (f : E → F) (w : E) : F :=
  f w - ∑ m ∈ Finset.range 5, diagonalTaylor f m w

theorem taylorError_bounds (f : E → F) {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : WithTop ℕ∞) f U) (w : E)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, t • w ∈ U) (M : ℝ)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 5 f (t • w)‖ ≤ M) :
    DifferentiableAt ℝ (taylorError f) w ∧
      ‖taylorError f w‖ ≤ M * ‖w‖ ^ 5 ∧
      ‖fderiv ℝ (taylorError f) w‖ ≤ M * ‖w‖ ^ 4 := by
  have hf' : ContDiffOn ℝ (⊤ : ℕ∞) f U := hf.of_le le_top
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) U :=
    hf'.fderiv_of_isOpen hU (by simp)
  have h0 : (0 : E) ∈ U := by simpa using hw 0 (by simp)
  have h1 : w ∈ U := by simpa using hw 1 (by simp)
  have hf0 := hf.contDiffAt (hU.mem_nhds h0)
  have hfw := (hf'.contDiffAt (hU.mem_nhds h1)).differentiableAt (by simp)
  have hz : diagonalTaylor f 0 = fun _ => f 0 := by
    funext y
    simp [diagonalTaylor, iteratedFDeriv_zero_apply]
  have hsum : HasFDerivAt (fun y => ∑ m ∈ Finset.range 4, diagonalTaylor f (m + 1) y)
      (∑ m ∈ Finset.range 4, diagonalTaylor (fderiv ℝ f) m w) w := by
    have H (m : ℕ) : HasFDerivAt (diagonalTaylor f (m + 1))
        (diagonalTaylor (fderiv ℝ f) m w) w := by
      obtain ⟨L, hL, hEq⟩ := derivative_diagonalTaylor f hf0 m w
      rwa [show diagonalTaylor (fderiv ℝ f) m w = L from
        ContinuousLinearMap.ext fun v => (hEq v).symm]
    have heq : (∑ m ∈ Finset.range 4, diagonalTaylor f (m + 1)) =
        (fun y => ∑ m ∈ Finset.range 4, diagonalTaylor f (m + 1) y) := by
      funext y
      exact Finset.sum_apply y _ _
    rw [← heq]
    exact HasFDerivAt.sum (fun m _ => H m)
  have he : taylorError f = fun y => f y -
      ((∑ m ∈ Finset.range 4, diagonalTaylor f (m + 1) y) + f 0) := by
    funext y
    simp only [taylorError, Finset.sum_range_succ', hz]
  have hR := hfw.hasFDerivAt.sub (hsum.add_const (f 0))
  change HasFDerivAt (fun y => f y -
    ((∑ m ∈ Finset.range 4, diagonalTaylor f (m + 1) y) + f 0)) _ w at hR
  rw [← he] at hR
  refine ⟨hR.differentiableAt, ray_taylor_bound f hU hf' 4 w hw M hM, ?_⟩
  rw [hR.fderiv]
  apply ray_taylor_bound (fderiv ℝ f) hU hd 3 w hw M
  intro t ht
  rw [norm_iteratedFDeriv_fderiv]
  exact hM t ht

end SigmaModel.SpinHarmonic
