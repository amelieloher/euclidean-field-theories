module

public import SigmaModel.Proofs.Loc.BulkLower.Convex
public import SigmaModel.Proofs.Loc.RectanglePressure.Pressure

/-! Lower pressure from two finite square integrals, L3181–L3200.
Separate convexity and the normalized excess comparison are from L2771–L2779. -/

public section

namespace SigmaModel.LocBulkLower

open Filter

private noncomputable def logPart (n : ℕ) (β : ℝ) (t w : ℕ) : ℝ :=
  if ht : t ≠ 0 then
    if hw : w ≠ 0 then
      letI : NeZero t := ⟨ht⟩
      letI : NeZero w := ⟨hw⟩
      Real.log (partitionFn β t w n)
    else 0
  else 0

private theorem logPart_eq (n : ℕ) (β : ℝ) (t w : ℕ) [NeZero t] [NeZero w] :
    logPart n β t w = Real.log (partitionFn β t w n) := by
  simp [logPart, NeZero.ne t, NeZero.ne w]

private theorem comparisons {n : ℕ} {β p : ℝ} (hn : 3 ≤ n) (hβ : 0 < β)
    (hp : IsPressure n β p) {t w : ℕ} (ht : 3 ≤ t) (hw : 3 ≤ w) :
    let f := logPart n β
    2 * f (t + 1) w ≤ f t w + f (t + 2) w ∧
    2 * f t (w + 1) ≤ f t w + f t (w + 2) ∧
    f (t + 1) w / (((t + 1 : ℕ) : ℝ) * w) ≤ f t w / ((t : ℝ) * w) ∧
    f t (w + 1) / ((t : ℝ) * (w + 1 : ℕ)) ≤ f t w / ((t : ℝ) * w) := by
  let instT : NeZero t := ⟨by omega⟩
  let instW : NeZero w := ⟨by omega⟩
  obtain ⟨_, h₁, h₂, h₃, h₄⟩ := LocRectanglePressure.proof n hn β p hβ hp t w ht hw
  simp only [logPart_eq]
  unfold excess at h₁ h₂ h₃ h₄
  refine ⟨?_, ?_, ?_, ?_⟩
  · push_cast at h₁
    linarith only [h₁]
  · push_cast at h₂
    linarith only [h₂]
  · rw [sub_div, sub_div, mul_div_cancel_left₀ _ (by positivity),
      mul_div_cancel_left₀ _ (by positivity)] at h₃
    linarith only [h₃]
  · rw [sub_div, sub_div, mul_div_cancel_left₀ _ (by positivity),
      mul_div_cancel_left₀ _ (by positivity)] at h₄
    linarith only [h₄]

/-- The two square partition estimates give a lower bound on the joint pressure limit. -/
theorem pressure_lower_of_squares {n m : ℕ} [NeZero m] {β p c e : ℝ}
    (hn : 3 ≤ n) (hβ : 0 < β) (hp : IsPressure n β p) (hm : 3 ≤ m) (he : 0 ≤ e)
    (h₁ : Real.log (partitionFn β m m n) ≤ (m : ℝ)^2 * (c + e))
    (h₂ : (2 * (m : ℝ))^2 * (c - e) ≤ Real.log (partitionFn β (2*m) (2*m) n)) :
    c - 7 * e ≤ p := by
  let f := logPart n β
  let density := fun t w => f t w / ((t : ℝ) * w)
  have hcomp (t w : ℕ) (ht : m ≤ t) (hw : m ≤ w) :=
    comparisons hn hβ hp (hm.trans ht) (hm.trans hw)
  have hupper (t w : ℕ) (ht : m ≤ t) (hw : m ≤ w) :
      f t w ≤ (t : ℝ) * w * (c + e) := by
    have hbase : density m m ≤ c + e := by
      apply (div_le_iff₀ (by positivity : 0 < (m : ℝ) * m)).mpr
      dsimp [f]
      rw [logPart_eq]
      linarith only [h₁]
    have ht' : density t w ≤ density m w := by
      induction t, ht using Nat.le_induction with
      | base => rfl
      | succ t ht ih => exact ((hcomp t w ht hw).2.2.1).trans ih
    have hw' (v : ℕ) (hv : m ≤ v) : density m v ≤ density m m := by
      induction v, hv using Nat.le_induction with
      | base => rfl
      | succ w hw ih => exact ((hcomp m w le_rfl hw).2.2.2).trans ih
    have hd := ht'.trans ((hw' w hw).trans hbase)
    have ht₀ : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    have hw₀ : 0 < (w : ℝ) := by exact_mod_cast (show 0 < w by omega)
    have hh := (div_le_iff₀ (mul_pos ht₀ hw₀)).mp hd
    linarith only [hh]
  have hlower : (2 * (m : ℝ))^2 * (c - e) ≤ f (2*m) (2*m) := by
    dsimp [f]
    rwa [logPart_eq]
  apply ge_of_tendsto hp
  filter_upwards [eventually_ge_atTop ((2*m, 2*m) : ℕ × ℕ)] with a ha
  have ha₁ : 2*m ≤ a.1 := ha.1
  have ha₂ : 2*m ≤ a.2 := ha.2
  have hh := rectangle_lower f (by omega : 0 < m) he
    (fun t w ht hw => (hcomp t w ht hw).1)
    (fun t w ht hw => (hcomp t w ht hw).2.1)
    hupper hlower (a.1 + 3) (a.2 + 3) (by omega : 2*m ≤ a.1 + 3)
    (by omega : 2*m ≤ a.2 + 3)
  dsimp [f] at hh
  rw [logPart_eq] at hh
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [hh]

end SigmaModel.LocBulkLower

