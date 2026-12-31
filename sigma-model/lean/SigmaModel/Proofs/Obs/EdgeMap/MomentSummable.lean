module

public import SigmaModel.Proofs.Obs.EdgeMap.StreamScale
public import SigmaModel.Proofs.Obs.EdgeMap.Bounds

/-! Absolute first moments of exponentially localized lattice profiles, L965–L973. -/

public section

namespace SigmaModel.ObsEdgeMap

/-- Positive exponential weights absorb a linear distance factor. -/
theorem summable_moment_of_weight {X : Type} (f d m : X → ℝ) {a C : ℝ}
    (ha : 0 < a) (hC : 0 ≤ C) (hd : ∀ x, 0 ≤ d x)
    (hf : Summable (fun x => Real.exp (a*d x)*|f x|))
    (hm : ∀ x, |m x| ≤ C*(1+d x)) :
    Summable (fun x => |m x*f x|) := by
  have he (x : X) : 1+d x ≤ (1+1/a)*Real.exp (a*d x) := by
    have h₁ := Real.add_one_le_exp (a*d x)
    have h₂ := Real.one_le_exp (mul_nonneg ha.le (hd x))
    have h₃ : d x ≤ Real.exp (a*d x)/a := by
      apply (le_div_iff₀ ha).mpr
      nlinarith
    rw [add_mul, one_mul, one_div, inv_mul_eq_div]
    linarith
  refine (hf.mul_left (C*(1+1/a))).of_nonneg_of_le (fun _ => abs_nonneg _) fun x => ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right (hm x) (abs_nonneg _)).trans ?_
  calc
    _ ≤ (C*((1+1/a)*Real.exp (a*d x)))*|f x| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (he x) hC) (abs_nonneg _)
    _ = _ := by ring

/-- A localized scalar column has summable coordinate moments. -/
theorem centre_exp_moments (c : Fin 2 → ℝ) {a M : ℝ} (ha : 0 < a)
    (f : Lattice → ℝ)
    (hf : ∀ x, |f x| ≤ M*Real.exp (-a*∑ i, |(x i : ℝ)-c i|)) :
    Summable (fun x => |f x|) ∧
      ∀ i : Fin 2, Summable (fun x => |(x i : ℝ)*f x|) := by
  let d (x : Lattice) := ∑ i, |(x i : ℝ)-c i|
  have hsum := summable_center_exp ha c
  refine ⟨(hsum.mul_left M).of_nonneg_of_le (fun _ => abs_nonneg _) hf, fun i => ?_⟩
  have hw : Summable (fun x => Real.exp (a/2*d x)*|f x|) := by
    refine ((summable_center_exp (half_pos ha) c).mul_left M).of_nonneg_of_le
      (fun _ => by positivity) fun x => ?_
    refine (mul_le_mul_of_nonneg_left (hf x) (Real.exp_nonneg _)).trans_eq ?_
    change Real.exp (a/2*d x)*(M*Real.exp (-a*d x)) =
      M*Real.exp (-(a/2)*d x)
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have hm (x : Lattice) : |(x i : ℝ)| ≤ (1+|c i|)*(1+d x) := by
    have hh := abs_sub_le (x i : ℝ) (c i) 0
    simp only [sub_zero] at hh
    have hdi : |(x i : ℝ)-c i| ≤ d x :=
      Finset.single_le_sum (f := fun j => |(x j : ℝ)-c j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have hd : 0 ≤ d x := Finset.sum_nonneg fun _ _ => abs_nonneg _
    nlinarith [abs_nonneg (c i), mul_nonneg (abs_nonneg (c i)) hd]
  exact summable_moment_of_weight f d (fun x => (x i : ℝ)) (half_pos ha)
    (by positivity) (fun _ => by dsimp [d]; positivity) hw hm

/-- A fine-site kernel localized about a coarse centre has absolute coordinate moments. -/
theorem coarse_column_moments {g : StepGrid} (hg : g.IsLawful) {a M : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (f : Lattice → ℝ) (Y : Lattice)
    (hf : ∀ x, |f x| ≤ M*Real.exp (-a*(g.centreDist x Y/g.side))) :
    Summable (fun x => |f x|) ∧ ∀ i : Fin 2, Summable (fun x => |(x i : ℝ)*f x|) := by
  have hs : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  have hr : 0 < a/(2*g.side) := by positivity
  apply centre_exp_moments (g.centre Y) hr f
  intro x
  refine (hf x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM)
  have h := mul_le_mul_of_nonneg_left (centreDist_sum_abs g x Y).2 hr.le
  have he : (a/(2*(g.side:ℝ)))*(2*g.centreDist x Y) =
      a*(g.centreDist x Y/g.side) := by ring
  rw [he] at h
  linarith

end SigmaModel.ObsEdgeMap
