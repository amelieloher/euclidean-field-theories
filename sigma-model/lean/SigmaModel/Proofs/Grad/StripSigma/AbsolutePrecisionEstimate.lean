module

public import SigmaModel.Statements.Grad.WeightParts
public import SigmaModel.Proofs.Pred.Matrices.PlaneBound
import SigmaModel.Proofs.Grad.StripSigma.AlignedPrecision
import SigmaModel.Proofs.Grad.StripSigma.LocalizedResolvent
import SigmaModel.Proofs.Grad.StripSigma.SigmaEstimate

/-!
# Sigma estimate with absolute precision bounds (P2:L3279–3292)

This version isolates the absolute-summability premise for the plane resolvent
identity at P2:L3288. Its constants are independent of the precision bounds.
-/

public section

namespace SigmaModel.GradStripSigma

open Compact SigmaModel.Grad SigmaModel.Pred ObsFold
open GradStripColumns

private theorem translate_absBound {A : Lattice → Lattice → ℝ} (h : AbsBound A) (v : Lattice) :
    AbsBound (fun x y => A (x-v) (y-v)) := by
  obtain ⟨r,c,hr,hc,ha⟩ := h
  refine ⟨r,c,hr,hc,?_,?_⟩
  · intro x
    have h := ha.1 (x-v)
    have h₁ := (Equiv.subRight v).summable_iff.mpr h.1
    have h₂ := (Equiv.subRight v).tsum_eq (fun y => ‖A (x-v) y‖)
    simpa only [zero_mul, Real.exp_zero, one_mul] using
      (show Summable (fun y => ‖A (x-v) (y-v)‖) ∧ (∑' y, ‖A (x-v) (y-v)‖) ≤ r from
        ⟨by simpa only [Function.comp_def, Equiv.subRight_apply, zero_mul,
          Real.exp_zero, one_mul] using h₁,
         h₂.le.trans (by simpa only [zero_mul, Real.exp_zero, one_mul] using h.2)⟩)
  · intro y
    have h := ha.2 (y-v)
    have h₁ := (Equiv.subRight v).summable_iff.mpr h.1
    have h₂ := (Equiv.subRight v).tsum_eq (fun x => ‖A x (y-v)‖)
    simpa only [zero_mul, Real.exp_zero, one_mul] using
      (show Summable (fun x => ‖A (x-v) (y-v)‖) ∧ (∑' x, ‖A (x-v) (y-v)‖) ≤ c from
        ⟨by simpa only [Function.comp_def, Equiv.subRight_apply, zero_mul,
          Real.exp_zero, one_mul] using h₁,
         h₂.le.trans (by simpa only [zero_mul, Real.exp_zero, one_mul] using h.2)⟩)

private theorem translate_plane_inverse {A C : Lattice → Lattice → ℝ} (h : IsPlaneInverse A C)
    (v : Lattice) :
    IsPlaneInverse (fun x y => A (x-v) (y-v)) (fun x y => C (x-v) (y-v)) := by
  intro x y
  have he : kerOne (x-v) (y-v) = kerOne x y := by simp [kerOne]
  have hl := (Equiv.subRight v).hasSum_iff.mpr (h (x-v) (y-v)).1
  have hr := (Equiv.subRight v).hasSum_iff.mpr (h (x-v) (y-v)).2
  rw [he] at hl hr
  exact ⟨hl,hr⟩

private theorem to_plane_inverse {g : Grid} {φ : ℝ → ℝ}
    {K C : Lattice → Lattice → ℝ} (h : g.IsLiftInverse φ K C) :
    IsPlaneInverse (g.liftA φ K) C := by
  intro x y
  by_cases hxy : x = y <;> simpa only [kerOne, hxy, ite_true, ite_false] using h x y

/-- For a translation-invariant kernel a single summable row supplies both
absolute bounds. -/
theorem absBound_of_covariant_row (K : Lattice → Lattice → ℝ)
    (hK : ∀ x y v, K (x+v) (y+v) = K x y) (hs : Summable (fun z => |K 0 z|)) :
    AbsBound K := by
  let M := ∑' z, |K 0 z|
  have hM : 0 ≤ M := tsum_nonneg fun _ => abs_nonneg _
  have h (x y : Lattice) : K x y = K 0 (y-x) := by
    simpa only [zero_add, sub_add_cancel] using hK 0 (y-x) x
  refine ⟨M,M,hM,hM,?_⟩
  simp only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs]
  constructor
  · intro x
    simp_rw [h x]
    have hx : HasSum (fun y => |K 0 (y-x)|) M := (Equiv.subRight x).hasSum_iff.mpr hs.hasSum
    exact ⟨hx.summable,hx.tsum_eq.le⟩
  · intro y
    have hy (x : Lattice) := h x y
    simp_rw [hy]
    have hy' : HasSum (fun x => |K 0 (y-x)|) M := (Equiv.subLeft y).hasSum_iff.mpr hs.hasSum
    exact ⟨hy'.summable,hy'.tsum_eq.le⟩

/-- For absolute reference kinetic rows and columns, the full strip estimate follows
with the fixed order of constants. -/
theorem sigma_with_absolute_precisions
    (a B A E α rate aW BW Bp : ℝ) (ha : 0 < a) (hB : 0 < B)
    (hA : 0 < A) (hE : 0 < E) (hα : 0 < α) (hrate : 0 < rate)
    (haW : 0 < aW) (hBW : 0 < BW) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ < aW ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
    ∀ L ≥ 10, ∃ Cs : ℝ, 0 < Cs ∧
      ∀ (g gb : Grid) (φ : ℝ → ℝ) (K Kb C Cb W Wb : Lattice → Lattice → ℝ), g.L = L →
        GradStripInput g gb φ K Kb C Cb W Wb a B A E α rate aW BW Bp s →
        ∀ Y : Lattice, |sigma g (planeFold g.fine W) (planeFold g.fine C)
          ((Periods.square g.coarse g.coarse).proj Y) +
            traceMean (planeFold gb.fine Wb) (planeFold gb.fine Cb)| ≤
              Cs*gradCutWeight g.coarse Y := by
  refine ⟨aW/2, by positivity, by linarith, ?_⟩
  intro s hs hs₀ L hL
  have hl : (0:ℝ) < L := by positivity
  let t := a/L
  let M := B*(L:ℝ)^2
  obtain ⟨J,hJ,hrow⟩ := aligned_precision_row hA hE hα hrate L hL
  obtain ⟨H,hH,hres⟩ := localized_resolvent (t := t) (M := M) (by positivity) (by positivity)
  obtain ⟨Cs,hCs,hest⟩ := sigma_estimate_of_aligned_covariance hs ha hBW hB L (by omega)
    (H*J) (by positivity)
  refine ⟨Cs,hCs,fun g gb φ K Kb C Cb W Wb hgL hin => ?_⟩
  refine hest g gb φ K Kb C Cb W Wb A E α rate aW Bp hgL hin (by linarith) ?_
  intro Y x hx y
  dsimp only
  let v := shift g Y
  obtain ⟨hφ,hL',hr,-,hg,hgb,⟨hkt,hKbRow⟩,-,hd,-⟩ := hin
  have hbL : gb.L = L := hL'.trans hgL
  have hKb := absBound_of_covariant_row Kb hkt hKbRow
  have hDiff : AbsBound (fun x y => K x y-Kb x y) := by
    refine PredMatrices.absBound_of_exp hrate (show 0 ≤ A/L*(1+E) by positivity) ?_
    intro x y
    refine (hd x y).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    rw [hgL]
    have h₁ : Real.exp (-α * cutDistance ((Periods.square g.fine g.fine).proj x) / L) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (Nat.cast_nonneg _)) hl.le
    have h₂ : Real.exp (-α * cutDistance ((Periods.square g.fine g.fine).proj x)) ≤ 1 := by
      exact Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (Nat.cast_nonneg _))
    exact mul_le_mul_of_nonneg_left
      (add_le_add h₁ (mul_le_of_le_one_right hE.le h₂)) (by positivity)
  have hK' : AbsBound K := by simpa only [sub_add_cancel] using hDiff.add hKb
  have hK := absBound_liftA hφ hg.1 (by omega) hK'
  have hKb' := absBound_liftA hφ hgb.1 (by omega) hKb
  have hrow' := hrow g gb φ K Kb hg.1 hgb.1 hφ hgL hbL hr hkt hd x Y hx
  have hdec (u w : Lattice) : |C u w| ≤ M*Real.exp (-t*stepNorm (u-w)) ∧
      |Cb (u-v) (w-v)| ≤ M*Real.exp (-t*stepNorm (u-w)) := by
    have a₁ := hg.2.2.2.2.2.1 u w
    have a₂ := hgb.2.2.2.2.2.1 (u-v) (w-v)
    rw [hgL] at a₁
    rw [hbL, sub_sub_sub_cancel_right] at a₂
    have e (u w : Lattice) : -t * (stepNorm (u-w) : ℝ) = -a * stepNorm (u-w) / L := by
      dsimp [t]; ring
    rw [e]
    exact ⟨a₁,a₂⟩
  have hc := hres (g.liftA φ K) (fun z w => gb.liftA φ Kb (z-v) (w-v))
    C (fun z w => Cb (z-v) (w-v)) hK (translate_absBound hKb' v)
    (to_plane_inverse hg.2.2.2.2.1)
    (translate_plane_inverse (to_plane_inverse hgb.2.2.2.2.1) v)
    hdec x (J*gradCutWeight g.coarse Y) (by
      exact mul_nonneg hJ.le (cutWeight_pos _ _).le) hrow'
  have hh := hc x y
  have hh' := hc y y
  simp only [sub_self, stepNorm, Pi.zero_apply, Int.natAbs_zero, add_zero, Nat.cast_zero,
    add_zero, mul_one] at hh
  refine ⟨hh.trans ?_,hh'.trans_eq (by rw [← mul_assoc H J])⟩
  rw [← mul_assoc H J]
  exact le_mul_of_one_le_right
    (mul_nonneg (mul_nonneg hH.le hJ.le) (cutWeight_pos g.coarse Y).le)
    (le_add_of_nonneg_right (Nat.cast_nonneg (stepNorm (x-y))))

/-- The covariance term against the trace of the reference grid (P2:L3279–3310). -/
theorem proof : GradStripSigma.Stmt := by
  intro a B A D α rate aW BW Bp ha hB hA hD hα hrate haW hBW _
  obtain ⟨s₀, hs₀, -, h⟩ := sigma_with_absolute_precisions a B A D α rate aW BW Bp ha hB hA hD hα
    hrate haW hBW
  exact ⟨s₀, hs₀, fun s hs hs' => ⟨10, by norm_num, fun L hL => h s hs hs' L hL⟩⟩

end SigmaModel.GradStripSigma
