module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import SigmaModel.Proofs.Replace.Sobolev.GridLines
public import SigmaModel.Proofs.Replace.Sobolev.CountingCauchy

/-! Counting estimate for the variation of a power of the norm, P2:L1351–1354. -/

public section

namespace SigmaModel.DiscreteSobolev

open Function

private theorem norm_pow_diff_le {V : Type*} [SeminormedAddCommGroup V]
    (k : ℕ) (a b : V) :
    |‖a‖^k - ‖b‖^k| ≤ k * (‖a‖^(k-1) + ‖b‖^(k-1)) * ‖a-b‖ := by
  have hmax : (max ‖a‖ ‖b‖) ^ (k-1) ≤ ‖a‖^(k-1) + ‖b‖^(k-1) := by
    rcases le_total ‖a‖ ‖b‖ with hab | hba
    · rw [max_eq_right hab]
      exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left hba]
      exact le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ |‖a‖-‖b‖| * k * (max ‖a‖ ‖b‖)^(k-1) := by
      simpa only [abs_of_nonneg (norm_nonneg a), abs_of_nonneg (norm_nonneg b)] using
        abs_pow_sub_pow_le ‖a‖ ‖b‖ k
    _ ≤ ‖a-b‖ * k * (‖a‖^(k-1) + ‖b‖^(k-1)) := by
      gcongr
      exact abs_norm_sub_norm_le a b
    _ = _ := by ring

private theorem finiteSupport_weighted {ι : Type*} (a b : ι → ℝ)
    (hb : HasFiniteSupport b) : HasFiniteSupport (fun i => a i * b i) := by
  apply hb.subset
  intro i hi
  simp only [mem_support] at hi ⊢
  intro h
  exact hi (by rw [h, mul_zero])

theorem variation_bound {G V : Type*} [AddGroup G] [SeminormedAddCommGroup V]
    (k : ℕ) (hk : 2 ≤ k) (φ : G → V) (hφ : HasFiniteSupport φ) (a : G) :
    (∑' x, |‖φ (x+a)‖^k - ‖φ x‖^k|) ≤
      2*k * Real.sqrt (∑' x, ‖φ x‖^(2*k-2)) *
        Real.sqrt (∑' x, ‖φ (x+a) - φ x‖^2) := by
  let w := fun x => ‖φ x‖^(k-1)
  let g := fun x => ‖φ (x+a) - φ x‖
  have hw : HasFiniteSupport w :=
    finiteSupport_map_zero hφ (fun v => ‖v‖^(k-1)) (by simp [show k-1 ≠ 0 by omega])
  have hw' : HasFiniteSupport (fun x => w (x+a)) := HasFiniteSupport.comp_of_injective (f := w)
    (add_left_injective a) hw
  have hg : HasFiniteSupport g :=
    finiteSupport_map_zero (finiteSupport_shiftDiff hφ a) norm (by simp)
  have hf : HasFiniteSupport (fun x => ‖φ x‖^k) :=
    finiteSupport_map_zero hφ (fun v => ‖v‖^k) (by simp [show k ≠ 0 by omega])
  have hdiff : HasFiniteSupport (fun x => |‖φ (x+a)‖^k - ‖φ x‖^k|) :=
    finiteSupport_map_zero (finiteSupport_shiftDiff hf a) abs (by simp)
  have h1 := counting_cauchy (fun x => w (x+a)) g hw' hg
    (fun _ => by dsimp [w]; positivity) (fun _ => norm_nonneg _)
  have h2 := counting_cauchy w g hw hg (fun _ => by dsimp [w]; positivity)
    (fun _ => norm_nonneg _)
  have hshift : (∑' x, w (x+a)^2) = ∑' x, w x^2 :=
    (Equiv.addRight a).tsum_eq (fun x => w x^2)
  rw [hshift] at h1
  have hwexp : (∑' x, w x^2) = ∑' x, ‖φ x‖^(2*k-2) := by
    apply tsum_congr
    intro x
    dsimp [w]
    rw [← pow_mul, show (k-1)*2 = 2*k-2 by omega]
  rw [hwexp] at h1 h2
  have hsum1 : Summable (fun x => w (x+a)*g x) :=
    summable_of_hasFiniteSupport (finiteSupport_weighted (fun x => w (x+a)) g hg)
  have hsum2 : Summable (fun x => w x*g x) :=
    summable_of_hasFiniteSupport (finiteSupport_weighted w g hg)
  calc
    _ ≤ ∑' x, (k:ℝ) * (w (x+a)*g x + w x*g x) := by
      apply Summable.tsum_le_tsum _ (summable_of_hasFiniteSupport hdiff)
        ((hsum1.add hsum2).mul_left _)
      intro x
      have h := norm_pow_diff_le k (φ (x+a)) (φ x)
      dsimp [w, g]
      rw [← add_mul, ← mul_assoc]
      exact h
    _ = (k:ℝ)*((∑' x, w (x+a)*g x)+(∑' x, w x*g x)) := by
      rw [tsum_mul_left, hsum1.tsum_add hsum2]
    _ ≤ _ := by
      have hn : (0:ℝ) ≤ k := by positivity
      have h := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hn
      dsimp [g] at h
      linarith only [h]

end SigmaModel.DiscreteSobolev
