module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Relative Fréchet derivative bounds for the positive densities in
`LocActionDerivative` and `LocBlockDerivative` (L2754–L2760). -/

@[expose] public section

namespace SigmaModel.LocDerivative

open Set
open scoped Nat

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The order-zero weight times a geometric bound in the derivative order. -/
def JetBound (r : ℕ) (f : E → F) (x : E) (a B : ℝ) : Prop :=
  ∀ j ≤ r, ‖iteratedFDeriv ℝ j f x‖ ≤ a * B ^ j

theorem JetBound.const_smul {r : ℕ} {f : E → F} {x : E} {a B : ℝ}
    (h : JetBound r f x a B) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (c : ℝ) :
    JetBound r (fun y => c • f y) x (|c| * a) B := by
  intro j hj
  rw [iteratedFDeriv_const_smul_apply' (a := c) (hf.contDiffAt.of_le (by simp)),
    norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h j hj) (abs_nonneg _)

theorem JetBound.sum {ι : Type*} {s : Finset ι} {r : ℕ} {f : ι → E → F} {x : E}
    {a : ι → ℝ} {B : ℝ} (h : ∀ k ∈ s, JetBound r (f k) x (a k) B)
    (hf : ∀ k ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f k)) :
    JetBound r (fun y => ∑ k ∈ s, f k y) x (∑ k ∈ s, a k) B := by
  intro j hj
  rw [iteratedFDeriv_sum (fun k hk => (hf k hk).of_le (by simp)),
    Finset.sum_apply, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => h k hk j hj)

theorem JetBound.mul {r : ℕ} {f g : E → ℝ} {x : E} {a c B D : ℝ}
    (h : JetBound r f x a B) (k : JetBound r g x c D)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (ha : 0 ≤ a) (_hc : 0 ≤ c)
    (hB : 0 ≤ B) (_hD : 0 ≤ D) :
    JetBound r (fun y => f y * g y) x (a * c) (B + D) := by
  intro j hj
  apply (norm_iteratedFDeriv_mul_le hf hg x (by simp)).trans
  rw [add_pow, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc
    _ ≤ (j.choose i : ℝ) * (a * B ^ i) * (c * D ^ (j - i)) := by
      gcongr
      · exact h i (hi'.trans hj)
      · exact k (j - i) (by omega)
    _ = _ := by ring

theorem JetBound.const {r : ℕ} {x : E} (a B : ℝ) (hB : 0 ≤ B) :
    JetBound r (fun _ : E => a) x |a| B := by
  intro j _
  cases j with
  | zero => simp [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
  | succ j => simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]; positivity

theorem JetBound.prod {ι : Type*} {s : Finset ι} {r : ℕ} {f : ι → E → ℝ}
    {x : E} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ k ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f k))
    (hpos : ∀ k ∈ s, 0 ≤ f k x) (h : ∀ k ∈ s, JetBound r (f k) x (f k x) B) :
    JetBound r (fun y => ∏ k ∈ s, f k y) x (∏ k ∈ s, f k x) (s.card * B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using JetBound.const (r := r) (x := x) 1 0 (by norm_num)
  | insert k s hk ih =>
    have hs : ∀ l ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f l) := fun l hl => hf l (Finset.mem_insert_of_mem hl)
    have hp : ∀ l ∈ s, 0 ≤ f l x := fun l hl => hpos l (Finset.mem_insert_of_mem hl)
    have ht := ih hs hp (fun l hl => h l (Finset.mem_insert_of_mem hl))
    have hm := (h k (Finset.mem_insert_self _ _)).mul ht
      (hf k (Finset.mem_insert_self _ _)) (contDiff_prod hs)
      (hpos k (Finset.mem_insert_self _ _)) (Finset.prod_nonneg hp) hB (by positivity)
    simpa [Finset.prod_insert hk, Finset.card_insert_of_notMem hk, Nat.cast_succ, add_mul,
      add_comm] using hm

theorem norm_comp_at {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {j : ℕ} {f : E → F} {g : F → G} {x : E}
    (hf : ContDiffAt ℝ j f x) (hg : ContDiffAt ℝ j g (f x))
    {C B : ℝ} (hC : ∀ i ≤ j, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hB : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i f x‖ ≤ B ^ i) :
    ‖iteratedFDeriv ℝ j (g ∘ f) x‖ ≤ j.factorial * C * B ^ j := by
  obtain ⟨t, ht, hgt⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨t', ht't, hto, hxt⟩ := mem_nhds_iff.mp ht
  have hpre := hf.continuousAt.preimage_mem_nhds (hto.mem_nhds hxt)
  obtain ⟨s', hs's, hso, hxs⟩ := mem_nhds_iff.mp (Filter.inter_mem hs hpre)
  rw [← iteratedFDerivWithin_of_isOpen j hso hxs]
  refine norm_iteratedFDerivWithin_comp_le (hgt.mono ht't)
    (hfs.mono fun y hy => (hs's hy).1) le_rfl
    hto.uniqueDiffOn hso.uniqueDiffOn (fun y hy => (hs's hy).2) hxs ?_ ?_
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i hto hxt]
    exact hC i hi
  · intro i hi hij
    rw [iteratedFDerivWithin_of_isOpen i hso hxs]
    exact hB i hi hij

theorem exp_jet {r : ℕ} {f : E → ℝ} {x : E} {B : ℝ} (hB : 0 ≤ B)
    (hf : ContDiffAt ℝ r f x)
    (h : ∀ j, 1 ≤ j → j ≤ r → ‖iteratedFDeriv ℝ j f x‖ ≤ B ^ j) :
    JetBound r (fun y => Real.exp (f y)) x (Real.exp (f x)) (r.factorial * B) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj₀
  · simp [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hjr : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
  refine (norm_comp_at (hf.of_le hjr) Real.contDiff_exp.contDiffAt
    (C := Real.exp (f x)) (B := B) ?_ (fun i hi hij => h i hi (hij.trans hj))).trans ?_
  · intro i _
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  · rw [mul_pow]
    have hfac : (j.factorial : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_le hj
    have hfac₁ : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
    have hle := hfac.trans (le_self_pow₀ hfac₁ (by omega : j ≠ 0))
    calc
      (j.factorial : ℝ) * Real.exp (f x) * B ^ j
          = Real.exp (f x) * (j.factorial * B ^ j) := by ring
      _ ≤ _ := by gcongr

theorem log_jet_constant (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : E → ℝ) (x : E) (B : ℝ), ContDiff ℝ (⊤ : ℕ∞) f → (∀ y, 0 < f y) →
      JetBound r f x (f x) B → ∀ j ≤ r, 1 ≤ j →
        ‖iteratedFDeriv ℝ j (fun y => Real.log (f y)) x‖ ≤ C * B ^ j := by
  let M := 1 + ∑ i ∈ Finset.range (r + 1), ‖iteratedFDeriv ℝ i Real.log 1‖
  have hM (i : ℕ) (hi : i ≤ r) : ‖iteratedFDeriv ℝ i Real.log 1‖ ≤ M := by
    exact (Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i Real.log 1‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨r.factorial * M, by dsimp [M]; positivity, ?_⟩
  intro E _ _ f x B hf hp h j hj hj₁
  let g := fun y => (f x)⁻¹ • f y
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hf.const_smul _
  have hx : g x = 1 := by simp [g, smul_eq_mul, (hp x).ne']
  have hgpos (y : E) : 0 < g y := mul_pos (inv_pos.mpr (hp x)) (hp y)
  have hb (i : ℕ) (hi : i ≤ r) : ‖iteratedFDeriv ℝ i g x‖ ≤ B ^ i := by
    have ht := h.const_smul hf ((f x)⁻¹) i hi
    simpa [g, abs_of_pos (inv_pos.mpr (hp x)), (hp x).ne'] using ht
  have hlog : ContDiff ℝ (⊤ : ℕ∞) (Real.log ∘ g) := by
    exact contDiff_iff_contDiffAt.mpr fun y =>
      (Real.contDiffAt_log.mpr (hgpos y).ne').comp y hg.contDiffAt
  have he : (fun y => Real.log (f y)) = (Real.log ∘ g) + fun _ => Real.log (f x) := by
    ext y
    change Real.log (f y) = Real.log ((f x)⁻¹ * f y) + Real.log (f x)
    rw [Real.log_mul (inv_ne_zero (hp x).ne') (hp y).ne', Real.log_inv]
    ring
  rw [he, iteratedFDeriv_add_apply (hlog.contDiffAt.of_le (by simp)) contDiffAt_const,
    iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, add_zero]
  have hs : IsOpen ({0}ᶜ : Set ℝ) := isClosed_singleton.isOpen_compl
  refine (norm_iteratedFDeriv_comp_le' (t := {0}ᶜ)
    (by rintro _ ⟨y, rfl⟩; exact (hgpos y).ne') hs.uniqueDiffOn
    Real.contDiffOn_log hg (by simp) x (C := M) (D := B) ?_ ?_).trans ?_
  · intro i hi
    rw [hx, iteratedFDerivWithin_of_isOpen i hs (by simp)]
    exact hM i (hi.trans hj)
  · exact fun i _ hi => hb i (hi.trans hj)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj)
        (by dsimp [M]; positivity))
      (pow_nonneg (by simpa using (norm_nonneg _).trans (hb 1 (by omega))) j)

theorem le_pow_of_one_le {a : ℝ} {j : ℕ} (ha : 1 ≤ a) (hj : 1 ≤ j) : a ≤ a ^ j :=
  le_self_pow₀ ha (by omega)

end

end SigmaModel.LocDerivative
