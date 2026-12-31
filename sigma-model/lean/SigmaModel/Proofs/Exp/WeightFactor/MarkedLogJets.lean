module

public import SigmaModel.Proofs.Exp.WeightFactor.AssignedPairs
public import SigmaModel.Proofs.Exp.WeightFactor.MarkedRatio

/-! # Compulsory logarithm perturbation with fixed normalization indices (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

open Classical

variable {n j r : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  {X₀ : StepOn ℝ n G G'} {B : Finset G'} {m : Finset (Mark G G')}
  {K w u Kc : ℝ} {Ag : ℕ → ℝ}

/-- Normalization difference inputs on a fixed finite region. Only differences enter the ratio. -/
structure NormalizationChart (X₀ : StepOn ℝ n G G') (B : Finset G')
    (m : Finset (Mark G G')) (j : ℕ) (K w u Kc : ℝ) (Ag : ℕ → ℝ)
    extends RegularChart X₀ B m j K w u Kc Ag where
  reference : ∀ x ∈ X₀.sites B, |X.nuFree n (X.T.lift x)-Y.nuFree n (Y.T.lift x)| ≤ K*t
  window : ∀ x ∈ X₀.free B m, |X.nu B m x-Y.nu B m x| ≤ K*t

namespace NormalizationChart

local notation "P" => NormalizationChart X₀ B m j K w u Kc Ag
local notation "E" => (Fin j → ℝ)
local notation "tol" =>
  (ChartPair.t ∘ RegularChart.toChartPair ∘ NormalizationChart.toRegularChart : P → ℝ)

/-- Fixed-spin normalization contributions are constant along rotations. -/
theorem normalization_bound (hK : 0 ≤ K) (p : P) :
    |(- ∑ x ∈ p.X.fixed B m, p.X.nuFree n (p.X.T.lift x) +
        ∑ x ∈ p.X.free B m, p.X.within m 4 (p.X.T.sitePlace x)
          (p.X.nu B m x-p.X.nuFree n (p.X.T.lift x))) -
      (- ∑ x ∈ p.Y.fixed B m, p.Y.nuFree n (p.Y.T.lift x) +
        ∑ x ∈ p.Y.free B m, p.Y.within m 4 (p.Y.T.sitePlace x)
          (p.Y.nu B m x-p.Y.nuFree n (p.Y.T.lift x)))| ≤
      (((X₀.fixed B m).card : ℝ)+2*(X₀.free B m).card)*K*p.t := by
  have hX := p.geometry
  have hY := p.toRegularChart.toChartPair.geometry'
  rw [hX.fixed,hY.fixed,hX.free,hY.free]
  rw [show ∀ a b c d : ℝ, (-a+b)-(-c+d) = -(a-c)+(b-d) by
    intros; ring, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  have hF := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s := X₀.fixed B m) (fun x hx =>
      p.reference x (Finset.mem_filter.mp hx).1))
  have hB : ∀ x ∈ X₀.free B m,
      |p.X.within m 4 (p.X.T.sitePlace x)
        (p.X.nu B m x-p.X.nuFree n (p.X.T.lift x)) -
      p.Y.within m 4 (p.Y.T.sitePlace x)
        (p.Y.nu B m x-p.Y.nuFree n (p.Y.T.lift x))| ≤ 2*(K*p.t) := by
    intro x hx
    have he : p.X.T = p.Y.T := hX.fine.trans hY.fine.symm
    have hn : p.X.Near m 4 (p.X.T.sitePlace x) ↔
        p.Y.Near m 4 (p.Y.T.sitePlace x) := by
      rw [he,hX.near,hY.near]
    unfold StepOn.within
    by_cases hx' : p.X.Near m 4 (p.X.T.sitePlace x)
    · rw [ite_eq_left hx',ite_eq_left (hn.mp hx')]
      rw [show ∀ a b c d : ℝ, a-b-(c-d) = (a-c)-(b-d) by intros; ring]
      have hW := p.window x hx
      have hR := p.reference x (Finset.mem_filter.mp hx).1
      exact (abs_sub _ _).trans ((add_le_add hW hR).trans_eq (by ring))
    · rw [ite_eq_right hx',ite_eq_right (fun h => hx' (hn.mpr h)),sub_self,abs_zero]
      exact mul_nonneg (by norm_num) (mul_nonneg hK p.nonneg)
  have hG := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s := X₀.free B m) hB)
  simp only [Finset.sum_const,nsmul_eq_mul] at hF hG
  exact (add_le_add hF hG).trans_eq (by ring)

/-- The changing logarithm of the compulsory factor has a uniform small jet. -/
theorem markedLog_difference (hK : 0 ≤ K) (hu : 0 < u) (hw : 0 < w)
    (hwU : w ≤ 2*u) (hw' : 8*w ≤ 1) (hKc : 1 ≤ Kc) (hj : j ≤ 8) (hr : r ≤ 8)
    (H : EnergyPairInputs (r := r) (d := (ChartPair.t : ChartPair X₀ j K w → ℝ))
      (fun p => p.energy B p.choice (decide (hasOutput m)))
      (fun p => p.energy' B p.choice (decide (hasOutput m)))) :
    ∃ L ≥ 0, ∀ p : P, LiftFlatScore.JetAt r
      (fun z => markedLog p.X (p.toRegularChart.state z) p.choice -
        markedLog p.Y (p.toRegularChart.state z) p.choice) 0 (L*p.t) := by
  obtain ⟨M,L,hM,hL,h⟩ :=
    (RegularChart.strength_uniform (r := r) (X₀ := X₀) (B := B) (m := m)
      (Ag := Ag) (j := j) (w := w) (u := u) (Kc := Kc) hK).mul
    (RegularChart.assigned_uniform hK hu hw hwU hw' hKc hj hr H)
  let N := (((X₀.fixed B m).card : ℝ)+2*(X₀.free B m).card)*K
  refine ⟨L+N,by dsimp [N]; positivity,fun p => ?_⟩
  let c := (- ∑ x ∈ p.X.fixed B m, p.X.nuFree n (p.X.T.lift x) +
      ∑ x ∈ p.X.free B m, p.X.within m 4 (p.X.T.sitePlace x)
        (p.X.nu B m x-p.X.nuFree n (p.X.T.lift x))) -
    (- ∑ x ∈ p.Y.fixed B m, p.Y.nuFree n (p.Y.T.lift x) +
      ∑ x ∈ p.Y.free B m, p.Y.within m 4 (p.Y.T.sitePlace x)
        (p.Y.nu B m x-p.Y.nuFree n (p.Y.T.lift x)))
  have hc : LiftFlatScore.JetAt r (fun _ : E => c) 0 (N*p.t) :=
    (LiftFlatScore.JetAt.const r c 0).mono (by
      simpa only [Real.norm_eq_abs,N,c] using normalization_bound hK p)
  have hd := (h p.toRegularChart).2.2.add hc
  simp only [Function.comp_apply] at hd
  rw [← add_mul] at hd
  convert hd using 1
  funext z
  simp only [markedLog,RegularChart.state,ChartPair.state,c]
  ring

end NormalizationChart
end SigmaModel.WeightFactor
