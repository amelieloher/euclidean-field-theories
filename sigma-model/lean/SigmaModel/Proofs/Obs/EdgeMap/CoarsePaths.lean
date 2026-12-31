module

public import SigmaModel.Proofs.Obs.EdgeMap.Preliminary
public import SigmaModel.Proofs.Obs.EdgeMap.Metric
public import SigmaModel.Proofs.Obs.EdgeMap.Pointwise

/-! Signed coarse coordinate paths used in L975–L980. -/

@[expose] public section

namespace SigmaModel.ObsEdgeMap

/-- A signed edge counting kernel for a path from Z to Y. -/
noncomputable def pathCharge (Z Y : Lattice) (f : EdgeOf Lattice) : ℝ :=
  pathFlow (Y-Z) (fun z => if z = 0 then 1 else 0) (f.1-Z,f.2)

/-- The path kernel has its two endpoint charges as divergence. -/
theorem pathCharge_div (Z Y x : Lattice) :
    (∑ μ, (pathCharge Z Y (x-unitStep μ,μ) - pathCharge Z Y (x,μ))) =
      (if x = Y then 1 else 0) - (if x = Z then 1 else 0) := by
  have he (μ : Fin 2) : x-unitStep μ-Z = x-Z-unitStep μ := by abel
  simp only [pathCharge, he]
  rw [pathFlow_div]
  have he' : x-Z-(Y-Z) = x-Y := by abel
  simp only [he', sub_eq_zero]

theorem pathCharge_abs (Z Y : Lattice) (f : EdgeOf Lattice) :
    |pathCharge Z Y f| ≤ euclNorm (Y-Z) := by
  have hh := pathFlow_abs_le (Y-Z) (fun z => if z=0 then 1 else 0)
    (M := 1) (fun z => by split_ifs <;> norm_num) (f.1-Z) f.2
  have he : (((Y-Z) f.2).natAbs : ℝ) ≤ euclNorm (Y-Z) := by
    simpa only [Nat.cast_natAbs, Int.cast_abs] using ObsTorus.coord_abs_le (Y-Z) f.2
  exact (hh.trans (by simpa only [mul_one] using he))

/-- A nonzero path coefficient lies within a fixed multiple of the endpoint separation. -/
theorem pathCharge_support (Z Y : Lattice) (f : EdgeOf Lattice)
    (hf : pathCharge Z Y f ≠ 0) : euclNorm (f.1-Z) ≤ 4*euclNorm (Y-Z) := by
  have hb (j : Fin 2) : |(f.1-Z) j| ≤ ((Y-Z) 0).natAbs + ((Y-Z) 1).natAbs := by
    by_contra! h
    apply hf
    unfold pathCharge
    refine pathFlow_outside (Y-Z) _ 0 j (fun x hx => ?_) (f.1-Z) f.2 (by
      simpa only [zero_add] using h)
    have hn : x ≠ 0 := by
      rintro rfl
      simp at hx
    simp [hn]
  have hh (j : Fin 2) : |((f.1-Z) j : ℝ)| ≤ 2*euclNorm (Y-Z) := by
    have h : |((f.1-Z) j : ℝ)| ≤ |((Y-Z) 0 : ℝ)| + |((Y-Z) 1 : ℝ)| := by
      have hc : ((|(f.1-Z) j| : ℤ) : ℝ) ≤
          ↑(((Y-Z) 0).natAbs + ((Y-Z) 1).natAbs : ℤ) := Int.cast_le.mpr (hb j)
      simpa [Int.cast_abs, Int.cast_natCast, Int.cast_add, Nat.cast_add, Nat.cast_natAbs] using hc
    linarith only [h, ObsTorus.coord_abs_le (Y-Z) 0, ObsTorus.coord_abs_le (Y-Z) 1]
  rw [euclNorm, Real.sqrt_le_iff]
  constructor
  · exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  · have h0 := pow_le_pow_left₀ (abs_nonneg _) (hh 0) 2
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hh 1) 2
    rw [sq_abs] at h0 h1
    nlinarith [sq_nonneg (euclNorm (Y-Z))]

/-- The scaled distance of a path edge is controlled by both endpoint distances. -/
theorem pathCharge_distance {g : StepGrid} (hg : g.IsLawful)
    (x Z Y : Lattice) (f : EdgeOf Lattice) (hf : pathCharge Z Y f ≠ 0) :
    g.centreDist x f.1 / g.side ≤
      5 * (g.centreDist x Z / g.side) + 4 * (g.centreDist x Y / g.side) := by
  have h := coarse_triangle hg x Z f.1
  rw [show Z-f.1 = -(f.1-Z) by abel, ObsTorus.euclNorm_neg] at h
  linarith only [h, pathCharge_support Z Y f hf,
    mul_le_mul_of_nonneg_left (coarse_pair_triangle hg x Y Z) (by norm_num : (0:ℝ)≤4)]

/-- A translated path uses the translated edge with the same coefficient. -/
theorem pathCharge_translate (Z Y : Lattice) (f : EdgeOf Lattice) (t : Lattice) :
    pathCharge (Z+t) (Y+t) (f.1+t,f.2) = pathCharge Z Y f := by
  simp only [pathCharge, add_sub_add_right_eq_sub]

/-- The path length factor is absorbed by reducing the exponential rate. -/
theorem pathCharge_majorant {g : StepGrid} (hg : g.IsLawful) {a : ℝ} (ha : 0 < a)
    (x Z Y : Lattice) (f : EdgeOf Lattice) :
    Real.exp (-a*(g.centreDist x Z/g.side + g.centreDist x Y/g.side)) *
      |pathCharge Z Y f| ≤ (4/a) * Real.exp (-(a/10)*(g.centreDist x f.1/g.side)) *
      Real.exp (-(a/4)*(g.centreDist x Z/g.side)) *
      Real.exp (-(a/4)*(g.centreDist x Y/g.side)) := by
  let t := g.centreDist x Z/g.side + g.centreDist x Y/g.side
  have ht : 0 ≤ t := by dsimp [t, StepGrid.centreDist]; positivity
  by_cases hz : pathCharge Z Y f = 0
  · simp only [hz, abs_zero, mul_zero]; positivity
  have hlen : |pathCharge Z Y f| ≤ t :=
    (pathCharge_abs Z Y f).trans (by
      have h := coarse_pair_triangle hg x Y Z
      dsimp [t]; linarith)
  have hdist : g.centreDist x f.1/g.side ≤ 5*t := by
    have h := pathCharge_distance hg x Z Y f hz
    have hh : 0 ≤ g.centreDist x Y/g.side := by dsimp [StepGrid.centreDist]; positivity
    dsimp [t]; linarith
  have hpoly : t ≤ (4/a)*Real.exp ((a/4)*t) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    have he := Real.add_one_le_exp ((a/4)*t)
    nlinarith
  calc
    _ ≤ Real.exp (-a*t) * t := mul_le_mul_of_nonneg_left hlen (Real.exp_nonneg _)
    _ ≤ Real.exp (-a*t) * ((4/a)*Real.exp ((a/4)*t)) :=
      mul_le_mul_of_nonneg_left hpoly (Real.exp_nonneg _)
    _ = (4/a)*Real.exp (-(3*a/4)*t) := by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    _ ≤ _ := by
      simp only [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
      have h := mul_le_mul_of_nonneg_left hdist (show 0 ≤ a/10 by positivity)
      dsimp [t] at h ⊢
      linarith

/-- Sum of signed path flows with a pair-indexed charge. -/
noncomputable def pathSum (w : Lattice → Lattice → ℝ) (f : EdgeOf Lattice) : ℝ :=
  ∑' p : Lattice × Lattice, w p.1 p.2 * pathCharge p.1 p.2 f

/-- Exponential pair weights give an absolutely convergent path sum and a localized entry. -/
theorem pathSum_bound {g : StepGrid} (hg : g.IsLawful) {a M : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (x : Lattice) (w : Lattice → Lattice → ℝ)
    (hw : ∀ Z Y, |w Z Y| ≤
      M*Real.exp (-a*(g.centreDist x Z/g.side+g.centreDist x Y/g.side)))
    (f : EdgeOf Lattice) :
    Summable (fun p : Lattice × Lattice => ‖w p.1 p.2 * pathCharge p.1 p.2 f‖) ∧
    |pathSum w f| ≤ M*(4/a)*(Real.exp (a/4) *
      ∑' z : Lattice, Real.exp (-(a/4)*euclNorm z))^2 *
        Real.exp (-(a/10)*(g.centreDist x f.1/g.side)) := by
  let v (y : Lattice) := Real.exp (-(a/4)*(g.centreDist x y/g.side))
  let K := M*(4/a)*Real.exp (-(a/10)*(g.centreDist x f.1/g.side))
  have hv := coarse_exp_sum hg (a := a/4) (by positivity) x
  have hprod : Summable (fun p : Lattice × Lattice => v p.1 * v p.2) :=
    hv.1.mul_of_nonneg hv.1 (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
  have hle (p : Lattice × Lattice) : ‖w p.1 p.2 * pathCharge p.1 p.2 f‖ ≤
      K * (v p.1 * v p.2) := by
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul_of_nonneg_right (hw p.1 p.2) (abs_nonneg _)).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (pathCharge_majorant hg ha x p.1 p.2 f) hM).trans_eq ?_
    dsimp only [K,v]; ring
  have hsum := (hprod.mul_left K).of_nonneg_of_le (fun _ => norm_nonneg _) hle
  refine ⟨hsum, ?_⟩
  have hh := tsum_of_norm_bounded (hprod.mul_left K).hasSum hle
  rw [Real.norm_eq_abs, tsum_mul_left, hprod.tsum_prod] at hh
  simp only [tsum_mul_left, tsum_mul_right] at hh
  change |pathSum w f| ≤ _ at hh
  refine hh.trans ?_
  have hv0 : 0 ≤ ∑' y, v y := tsum_nonneg fun _ => Real.exp_nonneg _
  have hv' := pow_le_pow_left₀ hv0 hv.2 2
  calc
    _ = K * (∑' y, v y)^2 := by ring
    _ ≤ K * (Real.exp (a/4) * ∑' z : Lattice, Real.exp (-(a/4)*euclNorm z))^2 :=
      mul_le_mul_of_nonneg_left hv' (by dsimp [K]; positivity)
    _ = _ := by dsimp [K]; ring

end SigmaModel.ObsEdgeMap
