module

public import SigmaModel.Proofs.Grad.StripSigma.BlockGeometry
public import SigmaModel.Proofs.Obs.Fold.KernelAlgebra
import SigmaModel.Proofs.Grad.StripMass.Mass
import SigmaModel.Proofs.Compact.GridFacts.Lift
import SigmaModel.Proofs.Pred.Distance.PeriodFibres
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Row errors for the aligned precision (P2:L3283–3287)

An aligned row has no Gram error until its block reaches an enlarged interval.
Beyond that distance the nonnegative unit-mass averaging rows give a bound by two.
-/

public section

namespace SigmaModel.GradStripSigma

open Compact SigmaModel.Grad SigmaModel.Pred SigmaModel.Pred.Distance
open GradStripColumns ObsFold

private theorem gram_row {g : Grid} {φ : ℝ → ℝ} (K : Lattice → Lattice → ℝ)
    (z w : Lattice) :
    g.liftA φ K z w - K z w = g.liftQ φ (g.liftIndex z) z * g.liftQ φ (g.liftIndex z) w := by
  unfold Grid.liftA
  split
  · rename_i h
    rw [← h, add_sub_cancel_left]
  · rename_i h
    rw [show g.liftQ φ (g.liftIndex z) w = 0 by
      simp only [Grid.liftQ, ite_eq_right (Ne.symm h)], mul_zero, add_zero, sub_self]

private theorem aligned_gram_row {g gb : Grid} {φ : ℝ → ℝ}
    (hφ : IsBump φ) (hg : g.Legal) (hgb : gb.Legal)
    (hL : 10 ≤ g.L) (he : gb.L = g.L) (hr : gb.remainder = 0)
    (Y z : Lattice)
    (hfar : stepNorm (g.liftIndex z-Y) + g.L <
      cutDistance ((Periods.square g.coarse g.coarse).proj Y)) :
    ∀ w, g.liftQ φ (g.liftIndex z) z * g.liftQ φ (g.liftIndex z) w =
      gb.liftQ φ (gb.liftIndex (z-shift g Y)) (z-shift g Y) *
        gb.liftQ φ (gb.liftIndex (z-shift g Y)) (w-shift g Y) := by
  let Z := g.liftIndex z
  have hZ : gb.liftIndex (z-shift g Y) = Z :=
    (aligned_block_iff hg hgb hr he Y Z z hfar).mp rfl
  have hq (w : Lattice) :
      g.liftQ φ Z w = gb.liftQ φ Z (w-shift g Y) := by
    rw [GridStrip.liftQ_eq hφ hg hL, GridStrip.liftQ_equal hφ hgb (by omega) hr, he]
    obtain ⟨hw₀,hs₀⟩ := aligned_axis hg Y Z 0 hfar
    obtain ⟨hw₁,hs₁⟩ := aligned_axis hg Y Z 1 hfar
    rw [hw₀,hw₁,hs₀,hs₁]
    simp only [Pi.sub_apply, sub_sub]
    rw [add_comm (shift g Y 0), add_comm (shift g Y 1)]
  intro w
  rw [hZ, ← hq z, ← hq w]

private theorem gram_abs_sum {g : Grid} {φ : ℝ → ℝ} (hφ : IsBump φ) (hg : g.Legal)
    (hL : 10 ≤ g.L) (K : Lattice → Lattice → ℝ) (z : Lattice) :
    Summable (fun w => |g.liftA φ K z w-K z w|) ∧
      (∑' w, |g.liftA φ K z w-K z w|) ≤ 1 := by
  obtain ⟨_, hq, hn⟩ := CompactLiftGrid.proof φ hφ g hg hL
  let Z := g.liftIndex z
  have hf (w : Lattice) : |g.liftA φ K z w-K z w| =
      g.liftQ φ Z z * g.liftQ φ Z w := by
    rw [gram_row, abs_of_nonneg (mul_nonneg (hn _ _) (hn _ _))]
  have hs := (hq Z).2
  refine ⟨(hs.mul_left _).summable.congr (fun w => (hf w).symm), ?_⟩
  rw [tsum_congr hf, (hs.mul_left _).tsum_eq, mul_one]
  exact hs.tsum_eq ▸ hs.summable.le_tsum z (fun w _ => hn w Z)

/-- The Gram part of the precision satisfies the localized row error with a
constant depending only on the fixed block length. -/
theorem aligned_gram_error {g gb : Grid} {φ : ℝ → ℝ}
    (hφ : IsBump φ) (hg : g.Legal) (hgb : gb.Legal)
    (hL : 10 ≤ g.L) (he : gb.L = g.L) (hr : gb.remainder = 0)
    (K Kb : Lattice → Lattice → ℝ) (Y z : Lattice) :
    let v := shift g Y
    (∑' w, |(g.liftA φ K z w-K z w) -
      (gb.liftA φ Kb (z-v) (w-v)-Kb (z-v) (w-v))|) ≤
      (2*(g.L+3) : ℝ) * gradCutWeight g.coarse Y *
        (1+stepNorm (g.liftIndex z-Y)) := by
  dsimp only
  let v := shift g Y
  let f (w : Lattice) := g.liftA φ K z w-K z w
  let h (w : Lattice) := gb.liftA φ Kb (z-v) w-Kb (z-v) w
  let r := stepNorm (g.liftIndex z-Y)
  by_cases hfar : r + g.L < cutDistance ((Periods.square g.coarse g.coarse).proj Y)
  · have hz (w : Lattice) : f w = h (w-v) := by
      dsimp only [f,h]
      rw [gram_row, gram_row]
      exact aligned_gram_row hφ hg hgb hL he hr Y z hfar w
    change (∑' w, |f w-h (w-v)|) ≤ _
    simp_rw [hz, sub_self, abs_zero, tsum_zero]
    exact by unfold gradCutWeight; positivity
  · obtain ⟨hf, hf'⟩ := gram_abs_sum hφ hg hL K z
    obtain ⟨hs, hs'⟩ := gram_abs_sum hφ hgb (by omega) Kb (z-v)
    have hs₁ : Summable (fun w => |h (w-v)|) := (Equiv.subRight v).summable_iff.mpr hs
    have hs₂ : (∑' w, |h (w-v)|) ≤ 1 :=
      ((Equiv.subRight v).tsum_eq (fun w => |h w|)).le.trans hs'
    have ha (w : Lattice) : |f w-h (w-v)| ≤ |f w|+|h (w-v)| := abs_sub _ _
    have ht := hf.add hs₁
    have ht' := ht.of_nonneg_of_le (fun _ => abs_nonneg _) ha
    have hd : cutDistance ((Periods.square g.coarse g.coarse).proj Y) ≤ r + g.L :=
      le_of_not_gt hfar
    have hψ : 1 ≤ (g.L+3 : ℝ) * gradCutWeight g.coarse Y * (1+r) := by
      rw [cutWeight_eq, mul_right_comm, ← div_eq_mul_inv,
        le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)), one_mul]
      have hδ : (cutDistance ((Periods.square g.coarse g.coarse).proj Y) : ℝ) ≤ r + g.L := by
        exact_mod_cast hd
      let d : ℝ := cutDistance ((Periods.square g.coarse g.coarse).proj Y)
      have hdn : 0 ≤ d := Nat.cast_nonneg _
      have hsqrt : Real.sqrt (1+d) ≤ 1+d :=
        (Real.sqrt_le_left (by positivity)).mpr (by nlinarith [sq_nonneg d])
      have hL' : (0 : ℝ) ≤ g.L := Nat.cast_nonneg _
      have hr' : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      have hprod := mul_nonneg hL' hr'
      apply hsqrt.trans
      change d ≤ (r : ℝ) + g.L at hδ
      nlinarith only [hδ, hprod, hr']
    change (∑' w, |f w-h (w-v)|) ≤ _
    calc
      _ ≤ (∑' w, (abs (f w) + abs (h (w-v)))) := ht'.tsum_le_tsum ha ht
      _ ≤ 2 := by
        rw [hf.tsum_add hs₁]
        simpa only [one_add_one_eq_two] using add_le_add hf' hs₂
      _ ≤ _ := by
        simpa only [mul_one, mul_assoc, r] using
          mul_le_mul_of_nonneg_left hψ (by norm_num : (0:ℝ) ≤ 2)

/-- Exponential strip data for the kinetic term and the Gram error combine
into a row defect about any fine site of the alignment block. -/
theorem aligned_precision_row {A E α rate : ℝ}
    (hA : 0 < A) (hE : 0 < E) (hα : 0 < α) (hrate : 0 < rate)
    (L : ℕ) (hL : 10 ≤ L) :
    ∃ J : ℝ, 0 < J ∧
      ∀ (g gb : Grid) (φ : ℝ → ℝ) (K Kb : Lattice → Lattice → ℝ),
        g.Legal → gb.Legal → IsBump φ → g.L = L → gb.L = L → gb.remainder = 0 →
        (∀ x y v, Kb (x+v) (y+v) = Kb x y) →
        (∀ x y, |K x y-Kb x y| ≤ A/(g.L : ℝ) *
          (Real.exp (-α * cutDistance ((Periods.square g.fine g.fine).proj x)/g.L) +
            E*Real.exp (-α * cutDistance ((Periods.square g.fine g.fine).proj x))) *
              Real.exp (-rate*stepNorm (x-y))) →
        ∀ x Y, g.liftIndex x = Y → ∀ z, let v := shift g Y
          (∑' w, |gb.liftA φ Kb (z-v) (w-v)-g.liftA φ K z w|) ≤
            J*gradCutWeight g.coarse Y*(1+stepNorm (x-z)) := by
  have hl : (0:ℝ) < L := by positivity
  have hl1 : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  let S := ∑' z : Lattice, Real.exp (-rate*stepNorm z)
  have hS : 0 ≤ S := tsum_nonneg fun _ => Real.exp_nonneg _
  let T := A / L * ((1+E)*(1+1/α)*Real.sqrt L) * S
  have hT : 0 ≤ T := by positivity
  refine ⟨4*(T+2*(L+3)), by positivity, ?_⟩
  intro g gb φ K Kb hg hgb hφ hgL hbL hreg hK hd x Y hx z
  dsimp only
  let v := shift g Y
  let d := cutDistance ((Periods.square g.fine g.fine).proj z)
  let p := gradCutWeight g.coarse Y
  have hp : 0 ≤ p := (cutWeight_pos _ _).le
  let m := (2 + (stepNorm (g.liftIndex z-Y) : ℝ))*p
  have hm : 0 ≤ m := by positivity
  have he : Real.exp (-α * d) ≤ Real.exp (-α * d / L) :=
    Real.exp_le_exp.mpr (by
      rw [le_div_iff₀ hl]
      exact (mul_le_mul_of_nonpos_left hl1
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (Nat.cast_nonneg _))).trans_eq
          (mul_one _))
  have hd' : Real.exp (-α*d/L) + E*Real.exp (-α*d) ≤
      ((1+E)*(1+1/α)*Real.sqrt L) * m := by
    have hbase := exp_le_cutWeight hα (show 1 ≤ L by omega) g.fine z
    have hw := GradStripMass.cutWeight_parent g hg z Y
    have h₁ := hbase.trans (mul_le_mul_of_nonneg_left hw (by positivity))
    calc
      _ ≤ (1+E)*Real.exp (-α*d/L) := by linarith [mul_le_mul_of_nonneg_left he hE.le]
      _ ≤ _ := (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq (by ring)
  have hK' (w : Lattice) : Kb (z-v) (w-v) = Kb z w := by
    simpa only [sub_add_cancel] using (hK (z-v) (w-v) v).symm
  let f (w : Lattice) := Kb (z-v) (w-v)-K z w
  have hf (w : Lattice) : |f w| ≤ (A/L*((1+E)*(1+1/α)*Real.sqrt L)*m) *
      Real.exp (-rate*stepNorm (z-w)) := by
    dsimp only [f]
    rw [hK', abs_sub_comm, ← mul_assoc]
    refine (hd z w).trans ?_
    rw [hgL]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hd' (by positivity)).trans_eq
      (by ring)) (Real.exp_nonneg _)
  obtain ⟨hs, heS⟩ := exp_steps_translate hrate z
  have hf' := (hs.mul_left _).of_nonneg_of_le (fun _ => abs_nonneg _) hf
  have hfT : (∑' w, |f w|) ≤ T*m := by
    refine (hf'.tsum_le_tsum hf (hs.mul_left _)).trans_eq ?_
    rw [tsum_mul_left, heS]
    unfold T S
    ring
  let h (w : Lattice) := (g.liftA φ K z w-K z w) -
    (gb.liftA φ Kb (z-v) (w-v)-Kb (z-v) (w-v))
  obtain ⟨hgs, -⟩ := gram_abs_sum hφ hg (by omega) K z
  obtain ⟨hbs, -⟩ := gram_abs_sum hφ hgb (by omega) Kb (z-v)
  have hbs' := (Equiv.subRight v).summable_iff.mpr hbs
  have hhs : Summable (fun w => |h w|) := (hgs.add hbs').of_nonneg_of_le
    (fun _ => abs_nonneg _) (fun _ => abs_sub _ _)
  have hh := aligned_gram_error hφ hg hgb (by omega) (show gb.L = g.L by omega) hreg K Kb Y z
  have hh' : (∑' w, |h w|) ≤ 2*(L+3)*m := by
    rw [hgL] at hh
    exact hh.trans (by dsimp [m,p]; nlinarith [mul_nonneg hp (show 0 ≤ 2*(L+3:ℝ) by positivity)])
  let F (w : Lattice) := gb.liftA φ Kb (z-v) (w-v)-g.liftA φ K z w
  have hF (w : Lattice) : |F w| ≤ |f w|+|h w| := by
    rw [show F w = f w-h w by dsimp [F,f,h]; ring]
    exact abs_sub _ _
  have hsF := (hf'.add hhs).of_nonneg_of_le (fun _ => abs_nonneg _) hF
  have hmx : m ≤ 4*p*(1+stepNorm (x-z)) := by
    have hi := index_dist_le hg z x
    rw [hx, hgL, ← neg_sub x z, ObsLoads.stepNorm_neg] at hi
    have hq : (stepNorm (x-z) : ℝ) / L ≤ stepNorm (x-z) := div_le_self (by positivity) hl1
    dsimp [m]
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (stepNorm (x-z))]) hp
  change (∑' w, |F w|) ≤ _
  calc
    _ ≤ ∑' w, (|f w| + |h w|) := hsF.tsum_le_tsum hF (hf'.add hhs)
    _ ≤ (T+2*(L+3))*m := by
      rw [hf'.tsum_add hhs, add_mul]
      exact add_le_add hfT hh'
    _ ≤ _ := (mul_le_mul_of_nonneg_left hmx (by positivity)).trans_eq (by ring)

/-- Absolute bounds of the kinetic pass to the precision after adding the Gram term. -/
theorem absBound_liftA {g : Grid} {φ : ℝ → ℝ} (hφ : IsBump φ) (hg : g.Legal)
    (hL : 10 ≤ g.L) {K : Lattice → Lattice → ℝ} (hK : AbsBound K) :
    AbsBound (g.liftA φ K) := by
  let Q (x y : Lattice) := g.liftA φ K x y-K x y
  have hs (x y : Lattice) : Q x y = Q y x := by
    dsimp only [Q]
    rw [gram_row, gram_row]
    by_cases he : g.liftIndex x = g.liftIndex y
    · rw [he, mul_comm]
    · have h₁ : g.liftQ φ (g.liftIndex x) y = 0 := by
        simp [Grid.liftQ, Ne.symm he]
      have h₂ : g.liftQ φ (g.liftIndex y) x = 0 := by
        simp [Grid.liftQ, he]
      rw [h₁,h₂,mul_zero,mul_zero]
  have hQ : AbsBound Q := by
    refine ⟨1,1,zero_le_one,zero_le_one,?_⟩
    simp only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs]
    exact ⟨gram_abs_sum hφ hg hL K, fun y => by
      simp_rw [hs _ y]
      exact gram_abs_sum hφ hg hL K y⟩
  have he : (fun x y => K x y + Q x y) = g.liftA φ K := by
    funext x y
    dsimp [Q]
    ring
  rw [← he]
  exact hK.add hQ

end SigmaModel.GradStripSigma





