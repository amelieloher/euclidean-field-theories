module

public import YMFlow.M3.Proofs.Annulus.Atoms
public import YMFlow.M3.Proofs.Annulus.Fund

/-!
# l.annulus, helper: bounds uniform in `R` (B:976-984)

`BdR O e k f`: for `R ≥ 32` the function `f R` is `C³` on the open set `O R` with `‖Dᵠf_R‖ ≤ C R^e (log R)^k R^{-q}`,
`q ≤ 3`, one `C` for all `R`. The calculus (sums, products: exponents add) and the atoms: functions `h(R⁻¹Pp)` with `h`
smooth of compact support (the cutoffs `η_R`, `θ_R`, `χ_R`, `χ^{⟨1⟩}`), homogeneous polynomials of degree two on
balls of radius `∝ R` (the phases), and the coefficients of the lines on annuli (`Lines.ScaleBd`, l.kernels (i)).
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace YMFlow.M3.Proofs.Annulus

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Bd

variable {O : Set E} {lam M : ℝ} {f : E → ℝ}

/-- A larger scale costs a constant: `Bd O (a·λ) M f → Bd O λ (a³M) f` for `a ≥ 1`. -/
lemma lam_scale {a : ℝ} (ha : 1 ≤ a) (hl : 0 ≤ lam) (hf : Bd O (a * lam) M f) : Bd O lam (a ^ 3 * M) f := by
  refine ⟨hf.1, by have := hf.2.1; positivity, hf.2.2.1, fun p hp q hq => (hf.2.2.2 p hp q hq).trans ?_⟩
  rw [mul_pow, ← mul_assoc, mul_comm M]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hf.2.1) (pow_nonneg hl q)
  exact pow_le_pow_right₀ ha hq

end Bd

/-- **Bounds uniform in `R`**: `Bd (O R) R⁻¹ (C R^e (log R)^k) (f R)` for `R ≥ 32`. -/
def BdR (O : ℝ → Set E) (e : ℤ) (k : ℕ) (f : ℝ → E → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 32 ≤ R → Bd (O R) R⁻¹ (C * (R ^ e * Real.log R ^ k)) (f R)

namespace BdR

variable {O : ℝ → Set E} {e e' : ℤ} {k k' : ℕ} {f g : ℝ → E → ℝ}

lemma one_le_log {R : ℝ} (hR : 32 ≤ R) : 1 ≤ Real.log R := by
  have h := Real.add_one_le_exp 1
  have h2 : Real.exp 1 < 32 := by
    have := Real.exp_one_lt_d9; linarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith

lemma inv_nonneg' {R : ℝ} (hR : 32 ≤ R) : 0 ≤ R⁻¹ := inv_nonneg.2 (by linarith)

lemma rk_nonneg {R : ℝ} (hR : 32 ≤ R) (e : ℤ) (k : ℕ) : 0 ≤ R ^ e * Real.log R ^ k := by
  have : 0 ≤ Real.log R := (zero_le_one).trans (one_le_log hR)
  have : (0 : ℝ) < R := by linarith
  positivity

lemma mono (hf : BdR O e k f) (he : e ≤ e') (hk : k ≤ k') : BdR O e' k' f := by
  obtain ⟨C, hC, h⟩ := hf
  refine ⟨C, hC, fun R hR => (h R hR).mono (by positivity) (mul_le_mul_of_nonneg_left ?_ hC)⟩
  have h1 : (1 : ℝ) ≤ R := by linarith
  have hl := one_le_log hR
  exact mul_le_mul (zpow_le_zpow_right₀ h1 he) (pow_le_pow_right₀ hl hk) (by positivity) (by positivity)

lemma mono_set (hf : BdR O e k f) {O' : ℝ → Set E} (hO : ∀ R, 32 ≤ R → IsOpen (O' R))
    (h : ∀ R, 32 ≤ R → O' R ⊆ O R) : BdR O' e k f := by
  obtain ⟨C, hC, hf⟩ := hf
  exact ⟨C, hC, fun R hR => (hf R hR).mono_set (hO R hR) (h R hR)⟩

lemma congr (hf : BdR O e k f) (h : ∀ R, 32 ≤ R → ∀ p ∈ O R, f R p = g R p) : BdR O e k g := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨C, hC, fun R hR => ?_⟩
  have hO := (hf R hR).1
  have hev : ∀ p ∈ O R, f R =ᶠ[𝓝 p] g R := fun p hp => by
    filter_upwards [hO.mem_nhds hp] with p' hp' using h R hR p' hp'
  refine ⟨hO, (hf R hR).2.1, (hf R hR).2.2.1.congr fun p hp => (h R hR p hp).symm, fun p hp q hq => ?_⟩
  rw [← ((hev p hp).iteratedFDeriv ℝ q).eq_of_nhds]
  exact (hf R hR).2.2.2 p hp q hq

lemma add (hf : BdR O e k f) (hg : BdR O e k g) : BdR O e k (fun R p => f R p + g R p) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨C', hC', hg⟩ := hg
  exact ⟨C + C', add_nonneg hC hC', fun R hR => ((hf R hR).add (hg R hR)).mono (by positivity) (le_of_eq (by ring))⟩

lemma const_mul (hf : BdR O e k f) (c : ℝ) : BdR O e k (fun R p => c * f R p) := by
  obtain ⟨C, hC, hf⟩ := hf
  exact ⟨|c| * C, by positivity, fun R hR => ((hf R hR).const_mul c).mono (by positivity) (le_of_eq (by ring))⟩

lemma mul (hf : BdR O e k f) (hg : BdR O e' k' g) : BdR O (e + e') (k + k') (fun R p => f R p * g R p) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨C', hC', hg⟩ := hg
  refine ⟨8 * C * C', by positivity, fun R hR => ((hf R hR).mul (inv_nonneg' hR) (hg R hR)).mono
    (inv_nonneg' hR) (le_of_eq ?_)⟩
  have : (R : ℝ) ≠ 0 := by linarith
  rw [zpow_add₀ this, pow_add]
  ring

lemma sum {ι : Type} (s : Finset ι) {F : ι → ℝ → E → ℝ} (hO : ∀ R, 32 ≤ R → IsOpen (O R))
    (h : ∀ i ∈ s, BdR O e k (F i)) : BdR O e k (fun R p => ∑ i ∈ s, F i R p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, le_rfl, fun R hR => ?_⟩
    simpa using Bd.const (hO R hR) (inv_nonneg' hR) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma const (hO : ∀ R, 32 ≤ R → IsOpen (O R)) (c : ℝ) : BdR O 0 0 (fun _ _ => c) := by
  refine ⟨|c|, abs_nonneg c, fun R hR => ?_⟩
  simpa using Bd.const (hO R hR) (inv_nonneg' hR) c

lemma pow (hO : ∀ R, 32 ≤ R → IsOpen (O R)) (hf : BdR O e k f) (j : ℕ) :
    BdR O (j * e) (j * k) (fun R p => f R p ^ j) := by
  induction j with
  | zero => simpa using const hO 1
  | succ j ih =>
    have := ih.mul hf
    simp only [pow_succ]
    convert this using 2 <;> push_cast <;> ring

/-- A linear change of variables of norm at most `a`. -/
lemma comp {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (hf : BdR O e k f) (A : E' →L[ℝ] E) {a : ℝ}
    (ha : 1 ≤ a) (hA : ‖A‖ ≤ a) : BdR (fun R => A ⁻¹' O R) e k (fun R => f R ∘ A) := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨a ^ 3 * C, by positivity, fun R hR => ?_⟩
  have hR0 : (0 : ℝ) < R := by linarith
  have h1 := (hf R hR).comp A
  have h2 : Bd (A ⁻¹' O R) (a * R⁻¹) (C * (R ^ e * Real.log R ^ k)) (f R ∘ A) :=
    h1.mono_lam (by positivity) (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hA (inv_nonneg' hR))
  exact (Bd.lam_scale ha (by positivity) h2).mono (by positivity) (le_of_eq (by ring))

end BdR

/-! ## Atoms -/

namespace Bd

/-- A `C³` function of compact support has bounded derivatives everywhere. -/
lemma of_compactSupport {h : F → ℝ} (hh : ContDiff ℝ 3 h) (hc : HasCompactSupport h) : ∃ C, Bd univ 1 C h := by
  have hb : ∀ q : ℕ, q ≤ 3 → ∃ C, ∀ p, ‖iteratedFDeriv ℝ q h p‖ ≤ C := fun q hq =>
    (hc.iteratedFDeriv q).exists_bound_of_continuous (hh.continuous_iteratedFDeriv (by exact_mod_cast hq))
  choose! C hC using hb
  refine ⟨max (max (C 0) (C 1)) (max (C 2) (C 3)) ⊔ 0, ⟨isOpen_univ, le_sup_right, hh.contDiffOn, ?_⟩⟩
  intro p _ q hq
  rw [one_pow, mul_one]
  refine (hC q hq p).trans (le_trans ?_ le_sup_left)
  interval_cases q <;> simp

end Bd

namespace BdR

variable {O : ℝ → Set E}

/-- **Scaled functions of compact support**: `p ↦ h(R⁻¹Pp)`. -/
lemma scaled {h : F → ℝ} (hh : ContDiff ℝ 3 h) (hc : HasCompactSupport h) (P : E →L[ℝ] F)
    (hO : ∀ R, 32 ≤ R → IsOpen (O R)) : BdR O 0 0 (fun R p => h (R⁻¹ • P p)) := by
  obtain ⟨C, hC⟩ := Bd.of_compactSupport hh hc
  set a : ℝ := max 1 ‖P‖
  refine ⟨a ^ 3 * C, mul_nonneg (by positivity) hC.2.1, fun R hR => ?_⟩
  have hR0 : (0 : ℝ) < R := by linarith
  set A : E →L[ℝ] F := R⁻¹ • P
  have hA : ‖A‖ ≤ a * R⁻¹ := by
    refine (norm_smul_le (R⁻¹) P).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR0), mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg' hR)
  have h1 := (hC.comp A).mono_lam (by positivity) (lam' := a * R⁻¹) (by rw [one_mul]; exact hA)
  have h2 := (Bd.lam_scale (le_max_left _ _) (inv_nonneg' hR) h1).mono_set (hO R hR) (subset_univ _)
  have hfun : (fun p => h (R⁻¹ • P p)) = h ∘ A := by funext p; simp [A]
  show Bd (O R) R⁻¹ _ (fun p => h (R⁻¹ • P p))
  rw [hfun]
  exact h2.mono (inv_nonneg' hR) (le_of_eq (by simp [a]))

end BdR

end YMFlow.M3.Proofs.Annulus
