module

public import SigmaModel.Proofs.Mob.RadialReduction.SingleTransfer
public import SigmaModel.Proofs.Mob.RadialReduction.Telescope

/-! L5220 and L5237. Shrink a merged test to the canonical unit-multiplier window. -/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory Bg
open scoped ENNReal NNReal

/-- Successive integral output multipliers, with a fixed positive minimum. -/
noncomputable def reducedMultiplier (a : ℕ) : ℕ → ℕ
  | 0 => a
  | m+1 => ⌈(reducedMultiplier a m : ℝ)/2⌉₊

theorem reducedMultiplier_zero (a : ℕ) : reducedMultiplier a 0 = a := by
  rw [reducedMultiplier]

theorem reducedMultiplier_pos {a : ℕ} (ha : 1 ≤ a) (m : ℕ) :
    1 ≤ reducedMultiplier a m := by
  induction m with
  | zero => exact ha
  | succ m ih =>
    rw [reducedMultiplier]
    apply Nat.one_le_ceil_iff.mpr
    have h : (1:ℝ) ≤ reducedMultiplier a m := by exact_mod_cast ih
    linarith

theorem reducedMultiplier_le {a : ℕ} (m : ℕ) :
    reducedMultiplier a m ≤ a := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [reducedMultiplier]
    refine (Nat.ceil_le.mpr ?_).trans ih
    have h : 0 ≤ (reducedMultiplier a m:ℝ) := by positivity
    linarith

/-- At most a successive halvings are needed to obtain multiplier one. -/
theorem reducedMultiplier_one {a : ℕ} (ha : 1 ≤ a) {m : ℕ} (hm : a ≤ m) :
    reducedMultiplier a m = 1 := by
  have h : ∀ j, reducedMultiplier a j ≤ max 1 (a-j) := by
    intro j
    induction j with
    | zero => simp [reducedMultiplier,ha]
    | succ j ih =>
      have hj := reducedMultiplier_pos ha j
      by_cases he : reducedMultiplier a j ≤ 1
      · have h' : reducedMultiplier a j = 1 := by omega
        rw [reducedMultiplier,h']
        norm_num
      · have hlt := output_multiplier_lt (a := reducedMultiplier a j) (by omega)
        rw [reducedMultiplier]
        omega
  have hh := h m
  rw [Nat.sub_eq_zero_of_le hm,max_eq_left (by omega : 0 ≤ 1)] at hh
  exact Nat.le_antisymm hh (reducedMultiplier_pos ha m)

/-- The new multiplier gives exactly the output square of the current prediction. -/
theorem reducedMultiplier_radius (a m : ℕ) (b : ℝ) :
    spinRadius (reducedMultiplier a (m+1):ℝ) b =
      spinOutputRadius (reducedMultiplier a m:ℝ) b := by
  rw [radius_nat_mul,reducedMultiplier]
  rfl

/-- Norm estimates at the fixed original tensor coordinates telescope while the
one-window radius shrinks through any finite number of steps. -/
theorem shrink_telescope {P : Type*} {Ω : P → Type} [∀ t, MeasurableSpace (Ω t)]
    {n l : ℕ} {B : ℝ} (μ : ∀ t, Measure (Ω t)) (p : ℝ≥0) (hp : 1 ≤ p)
    (o : ℕ → Lattice) (r : ℕ → ℕ) (f : ∀ t, ℕ → Ω t → Lattice → Amb n)
    (V : P → Finset Lattice) (z : ℕ → Lattice → Lattice) (m : ℕ)
    (e : ℕ → ℝ) (he : ∀ i < m, 0 ≤ e i)
    (hstep : ∀ i < m, ∀ F : LocalTest (spinWindow (o i) (r i)) n l 1 B,
      ∃ G : LocalTest (spinWindow (o (i+1)) (r (i+1))) n l 1 B,
        ∀ t (J : Fin l → Fin n), SpinLpLe (μ t) p
          (fun q => ((V t).card:ℝ)⁻¹ * ∑ x ∈ V t,
            (F.test (fun y => f t i q (z i x+y.1)) J -
              G.test (fun y => f t (i+1) q (z (i+1) x+y.1)) J)) (e i))
    (F : LocalTest (spinWindow (o 0) (r 0)) n l 1 B) :
    ∃ G : LocalTest (spinWindow (o m) (r m)) n l 1 B,
      ∀ t (J : Fin l → Fin n), SpinLpLe (μ t) p
        (fun q => ((V t).card:ℝ)⁻¹ * ∑ x ∈ V t,
          (F.test (fun y => f t 0 q (z 0 x+y.1)) J -
            G.test (fun y => f t m q (z m x+y.1)) J)) (∑ i ∈ Finset.range m, e i) := by
  let A := fun i => LocalTest (spinWindow (o i) (r i)) n l 1 B
  let E (i : ℕ) (F : A i) (t : P × (Fin l → Fin n)) (q : Ω t.1) :=
    ((V t.1).card:ℝ)⁻¹ * ∑ x ∈ V t.1, F.test (fun y => f t.1 i q (z i x+y.1)) t.2
  have hstep' (i : ℕ) (hi : i < m) (F : A i) : ∃ G : A (i+1),
      ∀ t, SpinLpLe (μ t.1) p (E i F t - E (i+1) G t) (e i) := by
    obtain ⟨G,hG⟩ := hstep i hi F
    refine ⟨G,fun t => ?_⟩
    convert hG t.1 t.2 using 1
    funext q
    simp only [E,Pi.sub_apply,Finset.sum_sub_distrib,mul_sub]
  obtain ⟨G,hG⟩ := uniform_telescope (fun t : P × (Fin l → Fin n) => μ t.1)
    p hp A E m e he hstep' F
  refine ⟨G,fun t J => ?_⟩
  convert hG (t,J) using 1
  funext q
  simp only [E,Pi.sub_apply,Finset.sum_sub_distrib,mul_sub]

end SigmaModel.MobRadialReduction
