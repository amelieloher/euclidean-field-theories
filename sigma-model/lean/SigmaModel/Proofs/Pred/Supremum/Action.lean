module

public import SigmaModel.Proofs.Pred.Supremum.Algebra
public import SigmaModel.Proofs.Pred.Supremum.EdgeSums

/-! Absolute row operations for the plane representation, P2:L2419–2421. -/

public section
namespace SigmaModel.PredSup
noncomputable section

theorem action_add_fun {X Y : Type} {K : X → Y → ℝ} {r F H : ℝ}
    (hK : RowMass K r) {f h : Y → ℝ} (hf : ∀ y, |f y| ≤ F) (hh : ∀ y, |h y| ≤ H)
    (x : X) :
    action K (fun y => f y + h y) x = action K f x + action K h x := by
  simp only [action, mul_add]
  exact (action_abs_summable hK hf x).of_abs.tsum_add (action_abs_summable hK hh x).of_abs

theorem action_sub_fun {X Y : Type} {K : X → Y → ℝ} {r F H : ℝ}
    (hK : RowMass K r) {f h : Y → ℝ} (hf : ∀ y, |f y| ≤ F) (hh : ∀ y, |h y| ≤ H)
    (x : X) :
    action K (fun y => f y - h y) x = action K f x - action K h x := by
  simp only [action, mul_sub]
  exact (action_abs_summable hK hf x).of_abs.tsum_sub (action_abs_summable hK hh x).of_abs

theorem action_add_kernel {X Y : Type} {K J : X → Y → ℝ} {r s F : ℝ}
    (hK : RowMass K r) (hJ : RowMass J s) {f : Y → ℝ} (hf : ∀ y, |f y| ≤ F) (x : X) :
    action (K + J) f x = action K f x + action J f x := by
  simp only [action, Pi.add_apply, add_mul]
  exact (action_abs_summable hK hf x).of_abs.tsum_add (action_abs_summable hJ hf x).of_abs

theorem action_smul_kernel {X Y : Type} (t : ℝ) (K : X → Y → ℝ) (f : Y → ℝ) (x : X) :
    action (t • K) f x = t * action K f x := by
  simp only [action, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

theorem rowMass_add {X Y : Type} {K J : X → Y → ℝ} {r s : ℝ}
    (hK : RowMass K r) (hJ : RowMass J s) : RowMass (K + J) (r+s) := by
  intro x
  have hs := (hK x).1.add (hJ x).1
  have hl (y : Y) : |(K+J) x y| ≤ |K x y| + |J x y| := abs_add_le _ _
  have h := hs.of_nonneg_of_le (fun _ => abs_nonneg _) hl
  refine ⟨h, (h.tsum_le_tsum hl hs).trans ?_⟩
  rw [(hK x).1.tsum_add (hJ x).1]
  exact add_le_add (hK x).2 (hJ x).2

theorem rowMass_smul {X Y : Type} (t : ℝ) {K : X → Y → ℝ} {r : ℝ}
    (hK : RowMass K r) : RowMass (t • K) (|t| *r) := by
  intro x
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
  refine ⟨(hK x).1.mul_left _, ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (hK x).2 (abs_nonneg _)

theorem rowMass_one {X : Type} : RowMass (kerOne : X → X → ℝ) 1 := by
  classical
  intro x
  refine ⟨summable_of_ne_finset_zero (s := {x}) (fun y hy => by simp_all [kerOne, eq_comm]),
    ?_⟩
  rw [tsum_eq_single x]
  · simp [kerOne]
  · intro y hy; simp [kerOne, Ne.symm hy]

theorem rowMass_conv {G : Lattice → ℝ} (hG : Summable (fun t => |G t|)) :
    RowMass (convKer G) (∑' t, |G t|) := by
  intro x
  have h := translate_sum hG x
  exact ⟨h.1, h.2.le⟩

theorem rowMass_bound_nonneg {X Y : Type} [Nonempty X] {K : X → Y → ℝ} {r : ℝ}
    (hK : RowMass K r) : 0 ≤ r :=
  (tsum_nonneg fun _ => abs_nonneg _).trans (hK (Classical.choice inferInstance)).2

theorem absorb_sup {X : Type} [Nonempty X] (f : X → ℝ) {m b S₀ : ℝ}
    (hb : b ≤ 1/2) (hS : ∀ x, |f x| ≤ S₀)
    (h : ∀ S, 0 ≤ S → (∀ x, |f x| ≤ S) → ∀ x, |f x| ≤ m+b*S) :
    ∀ x, |f x| ≤ 2*m := by
  let S := sSup (Set.range fun x => |f x|)
  have hbd : BddAbove (Set.range fun x => |f x|) := ⟨S₀, by
    intro t ht
    obtain ⟨x, rfl⟩ := ht
    exact hS x⟩
  have hs (x : X) : |f x| ≤ S := le_csSup hbd ⟨x, rfl⟩
  have hn : 0 ≤ S := (abs_nonneg _).trans (hs (Classical.choice inferInstance))
  have hm : S ≤ m+b*S := csSup_le (Set.range_nonempty _) (by
    intro t ht
    obtain ⟨x, rfl⟩ := ht
    exact h S hn hs x)
  intro x
  exact (hs x).trans (by nlinarith [mul_le_mul_of_nonneg_right hb hn])

end
end SigmaModel.PredSup


