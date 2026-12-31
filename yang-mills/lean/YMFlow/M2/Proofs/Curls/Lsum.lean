module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# l.curls, tools: a linear sum, sums along a line, Fubini along one coordinate

`lsum` is a linear map on all real functions which is the `tsum` on the summable ones (a linear
extension, `LinearMap.exists_extend`); every operator of the construction is built from it, so that it is
linear on all chains. `hl a f` is the position form of `(u - u|_{k=0})/(e^{ik}-1)` on one line.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.Curls

/-! ## The linear sum -/

/-- The summable real functions. -/
def summableSub (ι : Type) : Submodule ℝ (ι → ℝ) where
  carrier := {f | Summable f}
  add_mem' := fun ha hb => Summable.add ha hb
  zero_mem' := summable_zero
  smul_mem' := fun c _ hf => (Summable.mul_left c hf : _)

/-- The `tsum` on the summable functions, a linear map. -/
def tsumL (ι : Type) : summableSub ι →ₗ[ℝ] ℝ where
  toFun f := ∑' i, (f : ι → ℝ) i
  map_add' f g := by
    change ∑' i, ((f : ι → ℝ) i + (g : ι → ℝ) i) = _
    exact Summable.tsum_add f.2 g.2
  map_smul' c f := by
    change ∑' i, c * (f : ι → ℝ) i = c • ∑' i, (f : ι → ℝ) i
    rw [tsum_mul_left, smul_eq_mul]

theorem exists_lsum (ι : Type) : ∃ L : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ f, Summable f → L f = ∑' i, f i := by
  obtain ⟨L, hL⟩ := LinearMap.exists_extend (tsumL ι)
  refine ⟨L, fun f hf => ?_⟩
  have := congrArg (fun g => g ⟨f, hf⟩) hL
  simpa [tsumL] using this

/-- A linear map on all real functions which is the `tsum` on the summable ones. -/
def lsum (ι : Type) : (ι → ℝ) →ₗ[ℝ] ℝ := Classical.choose (exists_lsum ι)

theorem lsum_eq {ι : Type} {f : ι → ℝ} (hf : Summable f) : lsum ι f = ∑' i, f i :=
  Classical.choose_spec (exists_lsum ι) f hf

theorem enorm_lsum_le {ι : Type} (f : ι → ℝ) : ‖lsum ι f‖ₑ ≤ ∑' i, ‖f i‖ₑ := by
  by_cases h : ∑' i, ‖f i‖ₑ = ⊤
  · rw [h]; exact le_top
  · rw [lsum_eq (Summable.of_enorm h)]
    exact enorm_tsum_le_tsum_enorm

/-! ## Indicator sums -/

theorem summable_ite {ι : Type} {f : ι → ℝ} (hf : Summable f) (p : ι → Prop) [DecidablePred p] :
    Summable fun j => if p j then f j else 0 := by
  refine Summable.of_norm_bounded hf.abs fun j => ?_
  by_cases h : p j <;> simp [h]

theorem tsum_ite_split {ι : Type} {f : ι → ℝ} (hf : Summable f) (p q r : ι → Prop) [DecidablePred p]
    [DecidablePred q] [DecidablePred r] (h : ∀ j, p j ↔ (q j ∨ r j)) (hd : ∀ j, ¬(q j ∧ r j)) :
    ∑' j, (if p j then f j else 0) =
      ∑' j, (if q j then f j else 0) + ∑' j, (if r j then f j else 0) := by
  rw [← Summable.tsum_add (summable_ite hf q) (summable_ite hf r)]
  refine tsum_congr fun j => ?_
  by_cases hq : q j
  · have hr : ¬ r j := fun hr => hd j ⟨hq, hr⟩
    simp [hq, hr, (h j).2 (Or.inl hq)]
  · by_cases hr : r j
    · simp [hq, hr, (h j).2 (Or.inr hr)]
    · have hp : ¬ p j := fun hp => ((h j).1 hp).elim hq hr
      simp [hp, hq, hr]

theorem tsum_ite_eq_self {ι : Type} [DecidableEq ι] (f : ι → ℝ) (a : ι) :
    ∑' j, (if j = a then f j else 0) = f a := by
  exact tsum_ite_eq a f

/-! ## One line: the operator `hl` -/

/-- `hl a f = Σ_{j>a} f j` for `a ≥ 0` and `-Σ_{j≤a} f j` for `a < 0`: the position form of
`(u - u|_{k=0})/(e^{ik}-1)` on one line. -/
def hl (a : ℤ) (f : ℤ → ℝ) : ℝ :=
  if 0 ≤ a then lsum ℤ (fun j => if a < j then f j else 0)
  else -lsum ℤ (fun j => if j ≤ a then f j else 0)

theorem hl_linear (a : ℤ) (f g : ℤ → ℝ) (c d : ℝ) :
    hl a (fun j => c * f j + d * g j) = c * hl a f + d * hl a g := by
  have h1 : ∀ p : ℤ → Prop, ∀ [DecidablePred p], (fun j => if p j then c * f j + d * g j else 0) =
      c • (fun j => if p j then f j else 0) + d • (fun j => if p j then g j else 0) := by
    intro p _
    funext j
    by_cases h : p j <;> simp [h]
  unfold hl
  split_ifs
  · rw [h1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  · rw [h1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring

/-- `hl (a-1) f - hl a f = f a - [a = 0] Σ f`. -/
theorem hl_sub {f : ℤ → ℝ} (hf : Summable f) (a : ℤ) :
    hl (a - 1) f - hl a f = f a - if a = 0 then ∑' j, f j else 0 := by
  unfold hl
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have h1 : ¬ 0 ≤ a - 1 := by omega
    have h2 : ¬ 0 ≤ a := by omega
    rw [if_neg h1, if_neg h2, if_neg (by omega), lsum_eq (summable_ite hf _), lsum_eq (summable_ite hf _),
      tsum_ite_split hf (fun j => j ≤ a) (fun j => j ≤ a - 1) (fun j => j = a) (fun j => by omega)
        (fun j => by omega), tsum_ite_eq_self]
    ring
  · subst ha
    rw [if_neg (by omega), if_pos le_rfl, if_pos rfl, lsum_eq (summable_ite hf _),
      lsum_eq (summable_ite hf _)]
    have h3 : ∑' j, f j = ∑' j, (if j ≤ 0 - 1 then f j else 0) + ∑' j, (if j = 0 then f j else 0) +
        ∑' j, (if 0 < j then f j else 0) := by
      have e1 : ∑' j, f j = ∑' j, (if True then f j else 0) := by simp
      rw [e1, tsum_ite_split hf (fun _ => True) (fun j => j ≤ 0 - 1 ∨ j = 0) (fun j => 0 < j)
          (fun j => by simp only [true_iff]; omega) (fun j => by omega),
        tsum_ite_split hf (fun j => j ≤ 0 - 1 ∨ j = 0) (fun j => j ≤ 0 - 1) (fun j => j = 0)
          (fun j => Iff.rfl) (fun j => by omega)]
    rw [h3, tsum_ite_eq_self]
    ring
  · have h1 : 0 ≤ a - 1 := by omega
    rw [if_pos h1, if_pos ha.le, if_neg (by omega), lsum_eq (summable_ite hf _),
      lsum_eq (summable_ite hf _),
      tsum_ite_split hf (fun j => a - 1 < j) (fun j => j = a) (fun j => a < j) (fun j => by omega)
        (fun j => by omega), tsum_ite_eq_self]
    ring

/-- `hl a (f(·-1) - f) = f a`. -/
theorem hl_diff {f : ℤ → ℝ} (hf : Summable f) (a : ℤ) : hl a (fun j => f (j - 1) - f j) = f a := by
  have hs : Summable fun j : ℤ => f (j - 1) :=
    (Equiv.summable_iff (Equiv.subRight (1 : ℤ))).2 hf
  have hshift : ∀ p : ℤ → Prop, ∀ [DecidablePred p], ∑' j, (if p j then f (j - 1) else 0) =
      ∑' i, (if p (i + 1) then f i else 0) := by
    intro p _
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
    refine tsum_congr fun i => ?_
    simp
  have hsplit : ∀ p : ℤ → Prop, ∀ [DecidablePred p], (fun j => if p j then f (j - 1) - f j else 0) =
      (fun j => if p j then f (j - 1) else 0) - (fun j => if p j then f j else 0) := by
    intro p _
    funext j
    by_cases h : p j <;> simp [h]
  unfold hl
  split_ifs with ha
  · rw [hsplit, map_sub, lsum_eq (summable_ite hs _), lsum_eq (summable_ite hf _), hshift,
      tsum_ite_split hf (fun i => a < i + 1) (fun i => i = a) (fun i => a < i) (fun i => by omega)
        (fun i => by omega), tsum_ite_eq_self]
    ring
  · rw [hsplit, map_sub, lsum_eq (summable_ite hs _), lsum_eq (summable_ite hf _), hshift,
      tsum_ite_split hf (fun j => j ≤ a) (fun j => j + 1 ≤ a) (fun j => j = a) (fun j => by omega)
        (fun j => by omega), tsum_ite_eq_self]
    ring

/-! ## Fubini along one coordinate -/

/-- Functions with a fixed value at `s`, together with a value, are all functions. -/
def updEquiv {ι α : Type} [DecidableEq ι] (s : ι) (c₀ : α) :
    ↥{f : ι → α | f s = c₀} × α ≃ (ι → α) where
  toFun p := Function.update p.1.1 s p.2
  invFun f := (⟨Function.update f s c₀, by simp⟩, f s)
  left_inv p := by
    obtain ⟨⟨f, hf⟩, c⟩ := p
    simp only [Function.update_idem, Function.update_self, Prod.mk.injEq, and_true]
    ext1
    simp only
    rw [show c₀ = f s from hf.symm, Function.update_eq_self]
  right_inv f := by simp

theorem tsum_upd_real {ι α : Type} [DecidableEq ι] [DecidableEq α] (s : ι) (c₀ : α)
    {h : (ι → α) → ℝ} (hh : Summable h) :
    ∑' f, (if f s = c₀ then ∑' c, h (Function.update f s c) else 0) = ∑' f, h f := by
  have e1 : (fun f : ι → α => if f s = c₀ then ∑' c, h (Function.update f s c) else 0) =
      Set.indicator {f | f s = c₀} (fun f => ∑' c, h (Function.update f s c)) := by
    funext f
    simp [Set.indicator]
  rw [e1, ← tsum_subtype, ← (updEquiv s c₀).tsum_eq]
  have hs : Summable (h ∘ updEquiv s c₀) := (Equiv.summable_iff _).2 hh
  rw [Summable.tsum_prod' (f := fun p => h (updEquiv s c₀ p)) hs fun f => hh.comp_injective ?_]
  · rfl
  · intro c c' hcc
    have := congrFun hcc s
    simpa [updEquiv] using this

theorem tsum_upd_enn {ι α : Type} [DecidableEq ι] [DecidableEq α] (s : ι) (c₀ : α)
    (h : (ι → α) → ℝ≥0∞) :
    ∑' f, (if f s = c₀ then ∑' c, h (Function.update f s c) else 0) = ∑' f, h f := by
  have e1 : (fun f : ι → α => if f s = c₀ then ∑' c, h (Function.update f s c) else 0) =
      Set.indicator {f | f s = c₀} (fun f => ∑' c, h (Function.update f s c)) := by
    funext f
    simp [Set.indicator]
  rw [e1, ← tsum_subtype, ← (updEquiv s c₀).tsum_eq, ENNReal.tsum_prod']
  rfl

end YMFlow.M2.Proofs.Curls
