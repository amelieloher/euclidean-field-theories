module

public import YMFlow.Paper.Defs.AppB
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# l.generator, helper: families of symbols

`Sym ℓ e c f`: the functions `f i` on `ℝ⁴` are smooth with `‖∂^q f_i(x)‖ ≤ K_q (1+‖x‖)^{e-q} (ℓ_i + log(2+‖x‖))^c`,
the constants independent of the index `i` (the sup norm; `ℓ_i` is `log R`). Sums, products and reindexing.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.Generator

open YMFlow

/-- The logarithmic weight at the radius `r`. -/
def Lg (ℓ r : ℝ) : ℝ := ℓ + Real.log (2 + r)

/-- A family of symbols of the order `e`, with `c` powers of the logarithm, uniformly in the index. -/
structure Sym {ι : Type} (ℓ : ι → ℝ) (e : ℝ) (c : ℕ) (f : ι → (Dir → ℝ) → ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (f i)
  bound : ∃ K : ℕ → ℝ, (∀ q, 0 ≤ K q) ∧ ∀ i q x,
    ‖iteratedFDeriv ℝ q (f i) x‖ ≤ K q * (1 + ‖x‖) ^ (e - q) * Lg (ℓ i) ‖x‖ ^ c

theorem one_le_Lg {ℓ r : ℝ} (hℓ : 1 / 2 ≤ ℓ) (hr : 0 ≤ r) : 1 ≤ Lg ℓ r := by
  have h1 : Real.log 2 ≤ Real.log (2 + r) := Real.log_le_log (by norm_num) (by linarith)
  have h2 := Real.log_two_gt_d9
  unfold Lg; linarith

theorem Lg_mono {ℓ r s : ℝ} (hr : 0 ≤ r) (h : r ≤ s) : Lg ℓ r ≤ Lg ℓ s := by
  unfold Lg
  have := Real.log_le_log (show 0 < 2 + r by linarith) (show 2 + r ≤ 2 + s by linarith)
  linarith

/-- `log(2 + ar) ≤ log a + log(2 + r)` for `a ≥ 1`. -/
theorem Lg_mul_le {ℓ r a : ℝ} (hℓ : 1 / 2 ≤ ℓ) (hr : 0 ≤ r) (ha : 1 ≤ a) :
    Lg ℓ (a * r) ≤ (1 + Real.log a) * Lg ℓ r := by
  have h1 : Real.log (2 + a * r) ≤ Real.log a + Real.log (2 + r) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have h2 := one_le_Lg hℓ hr
  have h3 := Real.log_nonneg ha
  unfold Lg at h2 ⊢
  nlinarith

theorem one_le_Lg_pow {ℓ r : ℝ} (hℓ : 1 / 2 ≤ ℓ) (hr : 0 ≤ r) (c : ℕ) : 1 ≤ Lg ℓ r ^ c :=
  one_le_pow₀ (one_le_Lg hℓ hr)

namespace Sym

variable {ι κ : Type} {ℓ : ι → ℝ} {e e' : ℝ} {c c' : ℕ} {f g : ι → (Dir → ℝ) → ℝ}

theorem comp (h : Sym ℓ e c f) (φ : κ → ι) : Sym (fun k => ℓ (φ k)) e c (fun k => f (φ k)) := by
  obtain ⟨K, hK, hb⟩ := h.bound
  exact ⟨fun k => h.smooth (φ k), K, hK, fun k => hb (φ k)⟩

theorem mono (hℓ : ∀ i, 1 / 2 ≤ ℓ i) (h : Sym ℓ e c f) (he : e ≤ e') (hc : c ≤ c') : Sym ℓ e' c' f := by
  obtain ⟨K, hK, hb⟩ := h.bound
  refine ⟨h.smooth, K, hK, fun i q x => (hb i q x).trans ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have h2 := one_le_Lg (hℓ i) (norm_nonneg x)
  have h3 : (0 : ℝ) < (1 + ‖x‖) ^ (e - q) := by positivity
  have h4 := hK q
  gcongr

theorem add (h : Sym ℓ e c f) (h' : Sym ℓ e c g) : Sym ℓ e c (fun i x => f i x + g i x) := by
  obtain ⟨K, hK, hb⟩ := h.bound
  obtain ⟨K', hK', hb'⟩ := h'.bound
  refine ⟨fun i => (h.smooth i).add (h'.smooth i), fun q => K q + K' q, fun q => add_nonneg (hK q) (hK' q),
    fun i q x => ?_⟩
  have e1 : iteratedFDeriv ℝ q (fun x => f i x + g i x) x =
      iteratedFDeriv ℝ q (f i) x + iteratedFDeriv ℝ q (g i) x :=
    fun_iteratedFDeriv_add_apply ((h.smooth i).of_le (by exact_mod_cast le_top)).contDiffAt
      ((h'.smooth i).of_le (by exact_mod_cast le_top)).contDiffAt
  rw [e1]
  refine (norm_add_le _ _).trans ((add_le_add (hb i q x) (hb' i q x)).trans (le_of_eq ?_))
  ring

theorem smul (h : Sym ℓ e c f) {a : ι → ℝ} {A : ℝ} (ha : ∀ i, |a i| ≤ A) : Sym ℓ e c (fun i x => a i * f i x) := by
  obtain ⟨K, hK, hb⟩ := h.bound
  refine ⟨fun i => contDiff_const.mul (h.smooth i), fun q => |A| * K q, fun q => by have := hK q; positivity,
    fun i q x => ?_⟩
  have e1 : iteratedFDeriv ℝ q (fun x => a i * f i x) x = a i • iteratedFDeriv ℝ q (f i) x :=
    iteratedFDeriv_const_smul_apply' (a := a i) ((h.smooth i).of_le (by exact_mod_cast le_top)).contDiffAt
  rw [e1, norm_smul, Real.norm_eq_abs, mul_assoc, mul_assoc]
  refine mul_le_mul ((ha i).trans (le_abs_self A)) ?_ (norm_nonneg _) (abs_nonneg A)
  rw [← mul_assoc]; exact hb i q x

theorem neg (h : Sym ℓ e c f) : Sym ℓ e c (fun i x => -f i x) := by
  have := h.smul (a := fun _ => -1) (A := 1) (fun _ => by norm_num)
  simpa only [neg_one_mul] using this

theorem sub (h : Sym ℓ e c f) (h' : Sym ℓ e c g) : Sym ℓ e c (fun i x => f i x - g i x) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem zero : Sym ℓ e c (fun _ _ => 0) :=
  ⟨fun _ => contDiff_const, fun _ => 0, fun _ => le_rfl, fun i q x => by
    have : iteratedFDeriv ℝ q (fun _ : Dir → ℝ => (0 : ℝ)) x = 0 := by
      have := congrFun (iteratedFDeriv_fun_zero (𝕜 := ℝ) (E := Dir → ℝ) (F := ℝ) (n := q)) x
      exact this
    rw [this]; simp⟩

theorem sum {κ : Type} (s : Finset κ) {F : κ → ι → (Dir → ℝ) → ℝ} (h : ∀ k ∈ s, Sym ℓ e c (F k)) :
    Sym ℓ e c (fun i x => ∑ k ∈ s, F k i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero : Sym ℓ e c fun _ _ => 0)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem mul (h : Sym ℓ e c f) (h' : Sym ℓ e' c' g) : Sym ℓ (e + e') (c + c') (fun i x => f i x * g i x) := by
  obtain ⟨K, hK, hb⟩ := h.bound
  obtain ⟨K', hK', hb'⟩ := h'.bound
  refine ⟨fun i => (h.smooth i).mul (h'.smooth i),
    fun q => ∑ j ∈ Finset.range (q + 1), (q.choose j : ℝ) * K j * K' (q - j),
    fun q => Finset.sum_nonneg fun j _ => by have := hK j; have := hK' (q - j); positivity, fun i q x => ?_⟩
  refine (norm_iteratedFDeriv_mul_le (h.smooth i) (h'.smooth i) x (by exact_mod_cast le_top)).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hx : (0 : ℝ) < 1 + ‖x‖ := by linarith [norm_nonneg x]
  have e1 : (1 + ‖x‖) ^ (e + e' - q) = (1 + ‖x‖) ^ (e - j) * (1 + ‖x‖) ^ (e' - ((q - j : ℕ) : ℝ)) := by
    rw [← Real.rpow_add hx, Nat.cast_sub hj']; congr 1; ring
  rw [e1, pow_add]
  calc _ ≤ (q.choose j : ℝ) * (K j * (1 + ‖x‖) ^ (e - j) * Lg (ℓ i) ‖x‖ ^ c) *
        (K' (q - j) * (1 + ‖x‖) ^ (e' - ((q - j : ℕ) : ℝ)) * Lg (ℓ i) ‖x‖ ^ c') :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hb i j x) (Nat.cast_nonneg _)) (hb' i (q - j) x) (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (hb i j x)))
    _ = _ := by ring

/-- The bound of the function itself. -/
theorem abs_le (h : Sym ℓ e c f) : ∃ K : ℝ, 0 ≤ K ∧ ∀ i x, |f i x| ≤ K * (1 + ‖x‖) ^ e * Lg (ℓ i) ‖x‖ ^ c := by
  obtain ⟨K, hK, hb⟩ := h.bound
  refine ⟨K 0, hK 0, fun i x => ?_⟩
  have := hb i 0 x
  rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero] at this

/-- The reflected family. -/
theorem refl (h : Sym ℓ e c f) : Sym ℓ e c (fun i x => f i (-x)) := by
  obtain ⟨K, hK, hb⟩ := h.bound
  refine ⟨fun i => (h.smooth i).comp contDiff_neg, K, hK, fun i q x => ?_⟩
  have e1 : ‖iteratedFDeriv ℝ q (fun x => f i (-x)) x‖ = ‖iteratedFDeriv ℝ q (f i) (-x)‖ :=
    LinearIsometryEquiv.norm_iteratedFDeriv_comp_right (LinearIsometryEquiv.neg ℝ) (f i) x q
  rw [e1]
  simpa only [norm_neg] using hb i q (-x)

end Sym

end YMFlow.M3.Proofs.Generator
