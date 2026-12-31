module

public import Phi44Eps.Proofs.S7.Bounds.Pins
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Abel

/-!
# Upper bounds for the sums of a jump, a contact and a join against a nonnegative function

Paper `paper/phi44eps.tex`, lines 1801–1815 and 2181–2211. All sums are in `[0,∞]`, so no convergence is assumed. A series of nonnegative real numbers that diverges has the value `0`; so the
bounds are inequalities, `ofReal_tsum_le`.
-/

public section

open Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.Present

variable {ι X Y : Type}

theorem ofReal_tsum_le {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) : ENNReal.ofReal (∑' x, f x) ≤ ∑' x, ENNReal.ofReal (f x) := by
  by_cases h : Summable f
  · rw [ENNReal.ofReal_tsum_of_nonneg hf h]
  · rw [tsum_eq_zero_of_not_summable h, ENNReal.ofReal_zero]
    exact bot_le

/-- A finite bound in `[0,∞]` for nonnegative terms. -/
theorem summable_of_ofReal {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) {A : ℝ≥0∞} (hA : A ≠ ⊤) (h : ∑' x, ENNReal.ofReal (f x) ≤ A) :
    Summable f ∧ ∑' x, f x ≤ A.toReal := by
  have hs : Summable f := (ENNReal.summable_toReal (ne_top_of_le_ne_top hA h)).congr fun x => ENNReal.toReal_ofReal (hf x)
  refine ⟨hs, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hf hs] at h
  exact (ENNReal.ofReal_le_iff_le_toReal hA).1 h

/-- The sum of a convolution against a function. -/
theorem tsum_conv (A B G : Site → ℝ≥0∞) : ∑' x, (∑' y, A y * B (x - y)) * G x = ∑' y, ∑' z, A y * B z * G (y + z) := by
  simp only [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun y => ?_
  rw [← (Equiv.addLeft y).tsum_eq]
  exact tsum_congr fun z => by simp

theorem ofReal_siteConv_le {f h : Site → ℝ} (hf : ∀ x, 0 ≤ f x) (hh : ∀ x, 0 ≤ h x) (x : Site) :
    ENNReal.ofReal (siteConv f h x) ≤ ∑' y, ENNReal.ofReal (f y) * ENNReal.ofReal (h (x - y)) :=
  (ofReal_tsum_le fun y => mul_nonneg (hf y) (hh _)).trans_eq (tsum_congr fun y => ENNReal.ofReal_mul (hf y))

/-- The sum of a product over the maps from a finite set. -/
theorem tsum_prod_maps {m : ℕ} (f : Fin m → X → ℝ≥0∞) : ∑' x : Fin m → X, ∏ i, f i (x i) = ∏ i, ∑' y, f i y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← (Fin.consEquiv fun _ => X).tsum_eq, ENNReal.tsum_prod', Fin.prod_univ_succ, ← ih fun i => f i.succ, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    rw [Fin.prod_univ_succ]
    simp [Fin.consEquiv]

section Jump

variable [DecidableEq ι]

omit [DecidableEq ι] in
theorem Shift.update_add {α : Type*} [DecidableEq ι] {F : (ι → Site) → α} (hF : Shift F) (x : ι → Site) (l : ι) (b c : Site) :
    F (Function.update (fun i => x i + c) l (b + c)) = F (Function.update x l b) := by
  rw [← hF (Function.update x l b) c]
  congr 1
  funext i
  by_cases hi : i = l
  · subst hi; simp
  · simp [hi]

theorem shift_jumpShape {q : Site → ℝ} {w : (ι → Site) → ℝ} (hw : Shift w) (l : ι) : Shift (jumpShape q l w) := by
  intro x c
  rw [jumpShape, ← (Equiv.addRight c).tsum_eq, jumpShape]
  refine tsum_congr fun b => ?_
  rw [Equiv.coe_addRight, add_sub_add_right_eq_sub, hw.update_add]

/-- A jump against a function `F`. -/
theorem tsum_jump_le {q : Site → ℝ} {w : (ι → Site) → ℝ} (hq : ∀ v, 0 ≤ q v) (hw : ∀ x, 0 ≤ w x) (F : (ι → Site) → ℝ≥0∞) {l i₀ : ι} (h : i₀ ≠ l) :
    ∑' x : Pin i₀, ENNReal.ofReal (jumpShape q l w x.1) * F x.1 ≤
      ∑' x : Pin i₀, ∑' v : Site, ENNReal.ofReal (w x.1) * ENNReal.ofReal (q v) * F (Function.update x.1 l (x.1 l + v)) := by
  have h1 (x : ι → Site) : ENNReal.ofReal (jumpShape q l w x) ≤ ∑' b, ENNReal.ofReal (q (x l - b)) * ENNReal.ofReal (w (Function.update x l b)) :=
    (ofReal_tsum_le fun b => mul_nonneg (hq _) (hw _)).trans_eq (tsum_congr fun b => ENNReal.ofReal_mul (hq _))
  refine (ENNReal.tsum_le_tsum fun x : Pin i₀ => mul_le_mul' (h1 x.1) (le_refl (F x.1))).trans_eq ?_
  simp only [← ENNReal.tsum_mul_right]
  rw [← ENNReal.tsum_prod, ← ENNReal.tsum_prod]
  rw [← (jumpSites l i₀ h).symm.tsum_eq fun p : Pin i₀ × Site => ENNReal.ofReal (q (p.1.1 l - p.2)) * ENNReal.ofReal (w (Function.update p.1.1 l p.2)) * F p.1.1]
  refine tsum_congr fun p => ?_
  simp only [jumpSites, Equiv.coe_fn_symm_mk, Function.update_self, Function.update_idem, add_sub_cancel_left, Function.update_eq_self]
  rw [mul_comm (ENNReal.ofReal (q _))]

end Jump

/-- A contact against a function `F` of the remaining points. -/
theorem tsum_contact_le {R D : ℝ} (hR : 0 ≤ R) (hD : ∀ x, R ^ 3 * smoothingKernel R x ≤ D) (hK : ∀ x, 0 ≤ smoothingKernel R x) {w : (Option (Option ι) → Site) → ℝ}
    (hw : ∀ x, 0 ≤ w x) (F : (ι → Site) → ℝ≥0∞) (i₀ : ι) :
    ∑' x : Pin i₀, ENNReal.ofReal (contactShape R w x.1) * F x.1 ≤
      ENNReal.ofReal D * ∑' y : Pin (some (some i₀) : Option (Option ι)), ENNReal.ofReal (w y.1) * F fun i => y.1 (some (some i)) := by
  have hc (x : Site) : 0 ≤ R ^ 3 * smoothingKernel R x := mul_nonneg (pow_nonneg hR 3) (hK x)
  have h1 (x : ι → Site) : ENNReal.ofReal (contactShape R w x) ≤ ∑' p : Site × Site, ENNReal.ofReal D * ENNReal.ofReal (w (attachSite (attachSite x p.1) p.2)) := by
    refine (ofReal_tsum_le fun p => mul_nonneg (hc _) (hw _)).trans (ENNReal.tsum_le_tsum fun p => ?_)
    rw [ENNReal.ofReal_mul (hc _)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hD _)) le_rfl
  refine (ENNReal.tsum_le_tsum fun x : Pin i₀ => mul_le_mul' (h1 x.1) (le_refl (F x.1))).trans_eq ?_
  simp only [← ENNReal.tsum_mul_right]
  rw [← ENNReal.tsum_prod, ← (contactEquiv i₀).tsum_eq, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun p => mul_assoc _ _ _

section Join

variable [DecidableEq ι] [Fintype ι]

/-- A join against a function `F`, in the coordinates `joinEquiv`. -/
theorem tsum_join_le {R : ℝ} (hK : ∀ x, 0 ≤ smoothingKernel R x) (B : Finset ι) {w : (Option B → Site) → ℝ} {w' : (Option (Bᶜ : Finset ι) → Site) → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hw' : ∀ x, 0 ≤ w' x) (hs : Shift w') (F : (ι → Site) → ℝ≥0∞) {i₀ : ι} (h₀ : i₀ ∈ B) :
    ∑' x : Pin i₀, ENNReal.ofReal (joinShape R B w w' x.1) * F x.1 ≤
      ∑' p : Pin (some ⟨i₀, h₀⟩ : Option B) × Site × Pin (none : Option (Bᶜ : Finset ι)),
        ENNReal.ofReal (smoothingKernel R p.2.1) * (ENNReal.ofReal (w p.1.1) * ENNReal.ofReal (w' p.2.2.1)) * F (joinSites B p.1.1 p.2.1 p.2.2.1) := by
  have h1 (x : ι → Site) : ENNReal.ofReal (joinShape R B w w' x) ≤ ∑' p : Site × Site, ENNReal.ofReal (smoothingKernel R (p.1 - p.2)) *
      (ENNReal.ofReal (w (attachSite (fun i : B => x i) p.1)) * ENNReal.ofReal (w' (attachSite (fun i : (Bᶜ : Finset ι) => x i) p.2))) := by
    refine (ofReal_tsum_le fun p => mul_nonneg (hK _) (mul_nonneg (hw _) (hw' _))).trans_eq (tsum_congr fun p => ?_)
    rw [ENNReal.ofReal_mul (hK _), ENNReal.ofReal_mul (hw _)]
  refine (ENNReal.tsum_le_tsum fun x : Pin i₀ => mul_le_mul' (h1 x.1) (le_refl (F x.1))).trans_eq ?_
  simp only [← ENNReal.tsum_mul_right]
  rw [← ENNReal.tsum_prod, ← (joinEquiv B i₀ h₀).symm.tsum_eq]
  refine tsum_congr fun p => ?_
  have h2 : joinSites B ((joinEquiv B i₀ h₀).symm p).1.1 ((joinEquiv B i₀ h₀).symm p).2.1 ((joinEquiv B i₀ h₀).symm p).2.2.1 = p.1.1 :=
    congrArg (fun q => q.1.1) ((joinEquiv B i₀ h₀).apply_symm_apply p)
  rw [h2]
  have h3 : w' ((joinEquiv B i₀ h₀).symm p).2.2.1 = w' (attachSite (fun i : (Bᶜ : Finset ι) => p.1.1 i) p.2.2) := hs.sub _ _
  rw [h3]
  rfl

end Join

end Phi44Eps.Proofs.Present
