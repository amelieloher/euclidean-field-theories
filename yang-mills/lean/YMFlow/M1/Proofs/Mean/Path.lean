module

public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Defs.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift
import YMFlow.Lib.SUChart.SUChart07
import YMFlow.Lib.Torus.Torus06

/-!
# Mean: the path lemma

If the derivative of `s ↦ G(exp(sB)U)` at `0` exists and is at most `M` for every unit field `B` at a link and every
`U` (`LineBound G M`), then `|G(exp(a)U) - G(U)| ≤ M Σ_e ‖a_e‖`, by the mean value theorem along `s ↦ exp(s a_e at e)U` and
a telescoping over the links. With the logarithm of Statement 2.8 this bounds `G(V) - G(U)` by `M C Σ_e |V_e U_e⁻¹|`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Mean

open YMFlow

variable {N : ℕ} {L : ℕ+}

theorem expMul_add_smul (B : Field (Torus L) (Lie N)) (s δ : ℝ) (U : Field (Torus L) (SU N)) :
    expMul ((s + δ) • B) U = expMul (δ • B) (expMul (s • B) U) := by
  funext e
  simp only [expMul, Pi.smul_apply]
  rw [Lib.Torus.expSU_add_smul, mul_assoc]

theorem expMul_zero_field (U : Field (Torus L) (SU N)) : expMul (0 : Field (Torus L) (Lie N)) U = U := by
  funext e
  simp [expMul, Lib.SUChart.expSU_zero']

/-- The derivative of `s ↦ G(exp(sB)U)` at `0` exists, equals `∂_B G(U)` and is at most `M`, for every unit field
`B` at a link and every field `U`. -/
def LineBound (G : Field (Torus L) (SU N) → ℝ) (M : ℝ) : Prop :=
  ∀ (e : Link (Torus L)) (B : Field (Torus L) (Lie N)) (U : Field (Torus L) (SU N)), IsUnitFieldAt e B →
    HasDerivAt (fun s : ℝ => G (expMul (s • B) U)) (mixedDeriv G (fun _ : Fin 1 => B) U) 0 ∧
      |mixedDeriv G (fun _ : Fin 1 => B) U| ≤ M

theorem LineBound.nonneg {G : Field (Torus L) (SU N) → ℝ} {M : ℝ} (hG : LineBound G M) : 0 ≤ M := by
  classical
  set e : Link (Torus L) := ((fun _ => 0), 0)
  exact (abs_nonneg _).trans (hG e (atLink e 0) 1
    ⟨fun f hf => by simp [atLink], by simp [atLink]⟩).2

/-- A function with one derivative in the exponential chart has a derivative along every line. -/
theorem hasDerivAt_line {G : Field (Torus L) (SU N) → ℝ} (hG : IsCk 1 G Finset.univ)
    (B : Field (Torus L) (Lie N)) (U : Field (Torus L) (SU N)) :
    ∃ d, HasDerivAt (fun s : ℝ => G (expMul (s • B) U)) d 0 := by
  classical
  set a : ↥(Finset.univ : Finset (Link (Torus L))) → Lie N := fun e => B e.1 with ha
  have hφ : DifferentiableAt ℝ (chart G Finset.univ U) 0 := (hG U).differentiableAt one_ne_zero
  have d1 : HasDerivAt (fun δ : ℝ => δ • a) a 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const a
  have d2 := hφ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) d1 (by simp)
  have heq : (fun δ : ℝ => G (expMul (δ • B) U)) = chart G Finset.univ U ∘ fun δ : ℝ => δ • a := by
    funext δ
    have hh : extendZero Finset.univ (δ • a) = δ • B := by
      funext e; simp [extendZero, ha]
    simp only [Function.comp_apply, chart, hh]
  rw [heq]
  exact ⟨_, d2⟩

theorem lineBound_of {G : Field (Torus L) (SU N) → ℝ} (hG : IsCk 1 G Finset.univ) {M : ℝ}
    (hM : ∀ (e : Link (Torus L)) (B : Field (Torus L) (Lie N)) (U : Field (Torus L) (SU N)),
      IsUnitFieldAt e B → |mixedDeriv G (fun _ : Fin 1 => B) U| ≤ M) : LineBound G M := by
  intro e B U hB
  obtain ⟨d, hd⟩ := hasDerivAt_line hG B U
  rw [mixedDeriv_one G B U hd]
  exact ⟨hd, by rw [← mixedDeriv_one G B U hd]; exact hM e B U hB⟩

/-- The derivative of `s ↦ G(exp(sB)U)` at every `s`. -/
theorem hasDerivAt_line_shift {G : Field (Torus L) (SU N) → ℝ} {M : ℝ} (hG : LineBound G M) {e : Link (Torus L)}
    {B : Field (Torus L) (Lie N)} (hB : IsUnitFieldAt e B) (U : Field (Torus L) (SU N)) (s : ℝ) :
    HasDerivAt (fun t : ℝ => G (expMul (t • B) U))
      (mixedDeriv G (fun _ : Fin 1 => B) (expMul (s • B) U)) s := by
  have h := (hG e B (expMul (s • B) U) hB).1
  have h2 : HasDerivAt (fun δ : ℝ => G (expMul (δ • B) (expMul (s • B) U)))
      (mixedDeriv G (fun _ : Fin 1 => B) (expMul (s • B) U)) (s - s) := by rwa [sub_self]
  have h' := h2.comp_sub_const s s
  have heq : (fun t : ℝ => G (expMul (t • B) U)) =
      fun x : ℝ => G (expMul ((x - s) • B) (expMul (s • B) U)) := by
    funext t
    have := expMul_add_smul B s (t - s) U
    rw [add_sub_cancel] at this
    rw [this]
  rw [heq]
  exact h'

/-- One link: `|G(exp(a at e)U) - G(U)| ≤ M ‖a‖`. -/
theorem path_bound {G : Field (Torus L) (SU N) → ℝ} {M : ℝ} (hG : LineBound G M) (e : Link (Torus L))
    (a : Lie N) (U : Field (Torus L) (SU N)) :
    |G (expMul (atLink e a) U) - G U| ≤ M * ‖a‖ := by
  classical
  by_cases h0 : a = 0
  · subst h0
    have : atLink e (0 : Lie N) = 0 := by simp [atLink]
    rw [this, expMul_zero_field]
    simp
  have hr : 0 < ‖a‖ := norm_pos_iff.mpr h0
  set r := ‖a‖ with hrdef
  set B : Field (Torus L) (Lie N) := atLink e (r⁻¹ • a) with hBdef
  have hB : IsUnitFieldAt e B := by
    refine ⟨fun f hf => ?_, ?_⟩
    · simp [hBdef, atLink, hf]
    · have h1 : ‖B e‖ = 1 := by
        simp only [hBdef, atLink, Pi.single_eq_same, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr]
        exact inv_mul_cancel₀ hr.ne'
      exact h1.le
  have hM : ∀ s : ℝ, |mixedDeriv G (fun _ : Fin 1 => B) (expMul (s • B) U)| ≤ M := fun s =>
    (hG e B _ hB).2
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t : ℝ => G (expMul (t • B) U))
    (s := Set.univ) (x := 0) (y := r) (C := M)
    (fun s _ => (hasDerivAt_line_shift hG hB U s).hasDerivWithinAt)
    (fun s _ => by simpa [Real.norm_eq_abs] using hM s) convex_univ trivial trivial
  have hBr : r • B = atLink e a := by
    funext f
    by_cases hf : f = e
    · subst hf; simp [hBdef, atLink, smul_smul, hr.ne']
    · simp [hBdef, atLink, hf]
  simp only [hBr, zero_smul, expMul_zero_field, Real.norm_eq_abs, sub_zero, abs_of_pos hr] at hmv
  simpa [mul_comm] using hmv

/-- All the links. -/
theorem expMul_bound {G : Field (Torus L) (SU N) → ℝ} {M : ℝ} (hG : LineBound G M)
    (a : Field (Torus L) (Lie N)) (U : Field (Torus L) (SU N)) :
    |G (expMul a U) - G U| ≤ M * ∑ e, ‖a e‖ := by
  classical
  have key : ∀ s : Finset (Link (Torus L)),
      |G (expMul (fun e => if e ∈ s then a e else 0) U) - G U| ≤ M * ∑ e ∈ s, ‖a e‖ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : (fun e : Link (Torus L) => if e ∈ (∅ : Finset (Link (Torus L))) then a e else 0) = 0 := by
        funext e; simp
      rw [this, expMul_zero_field]; simp
    | insert e s he ih =>
      have hsplit : expMul (fun f => if f ∈ insert e s then a f else 0) U =
          expMul (atLink e (a e)) (expMul (fun f => if f ∈ s then a f else 0) U) := by
        funext f
        by_cases hf : f = e
        · subst hf
          simp [expMul, atLink, he, Lib.SUChart.expSU_zero']
        · simp [expMul, atLink, hf, Lib.SUChart.expSU_zero']
      rw [hsplit, Finset.sum_insert he]
      have h1 := path_bound hG e (a e) (expMul (fun f => if f ∈ s then a f else 0) U)
      have : |G (expMul (atLink e (a e)) (expMul (fun f => if f ∈ s then a f else 0) U)) - G U| ≤
          |G (expMul (atLink e (a e)) (expMul (fun f => if f ∈ s then a f else 0) U)) -
            G (expMul (fun f => if f ∈ s then a f else 0) U)| +
          |G (expMul (fun f => if f ∈ s then a f else 0) U) - G U| := by
        have := abs_add_le (G (expMul (atLink e (a e)) (expMul (fun f => if f ∈ s then a f else 0) U)) -
            G (expMul (fun f => if f ∈ s then a f else 0) U))
          (G (expMul (fun f => if f ∈ s then a f else 0) U) - G U)
        simpa using this
      calc _ ≤ _ := this
        _ ≤ M * ‖a e‖ + M * ∑ f ∈ s, ‖a f‖ := add_le_add h1 ih
        _ = _ := by ring
  have := key Finset.univ
  simpa using this

/-- With the logarithm: `|G(V) - G(U)| ≤ M Clog Σ_e |V_e U_e⁻¹|`. -/
theorem lip_bound {G : Field (Torus L) (SU N) → ℝ} {M : ℝ} (hG : LineBound G M) {Clog : ℝ}
    (hlog : ∀ W : SU N, ∃ A : Lie N, expSU A = W ∧ ‖A‖ ≤ Clog * absSU W)
    (U V : Field (Torus L) (SU N)) :
    |G V - G U| ≤ M * (Clog * ∑ e, absSU (V e * (U e)⁻¹)) := by
  choose lg hlg1 hlg2 using hlog
  set a : Field (Torus L) (Lie N) := fun e => lg (V e * (U e)⁻¹) with ha
  have hV : V = expMul a U := by
    funext e
    simp only [expMul, ha, hlg1, inv_mul_cancel_right]
  have hMnn : 0 ≤ M := hG.nonneg
  have h1 := expMul_bound hG a U
  rw [← hV] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hMnn)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun e _ => hlg2 _

end YMFlow.M1.Mean
