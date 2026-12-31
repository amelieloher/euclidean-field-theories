module

public import SigmaModel.Proofs.Exp.Region.Integrand
public import SigmaModel.Proofs.Exp.MarkedValue.Geometry
public import SigmaModel.Proofs.Exp.Region.Scales
public import SigmaModel.Proofs.Exp.IntegralBase.SampleLocal

/-! The output masks in WeightLocal (L1471, L1501). -/

public section

namespace SigmaModel.ExpComponents

open Bg.Polymer ExpMarginals ExpRegion

/-- A mask is determined by the bonds whose threshold can be smaller than two. -/
theorem mask_congr {G : Type} [AddCommGroup G] {n : ℕ} (T : Periods G)
    (V W : Config G n) {R u : ℝ} (hR : 0 < R) (hu : 0 < u) (e : EdgeOf G)
    (h : ∀ f : Bond 0, bondDist (T.liftBond e) f < R * Real.log (2 / u) →
      bondDiff (T.extend V) f = bondDiff (T.extend W) f) :
    T.mask R u V e = T.mask R u W e := by
  classical
  unfold Periods.mask
  congr 1
  apply propext
  apply forall_congr'
  intro f
  by_cases hf : bondDist (T.liftBond e) f < R * Real.log (2 / u)
  · rw [h f hf]
  · have hd : Real.log (2 / u) ≤ bondDist (T.liftBond e) f / R :=
      (le_div_iff₀ hR).mpr (by simpa [mul_comm] using le_of_not_gt hf)
    have htwo : 2 ≤ u * Real.exp (bondDist (T.liftBond e) f / R) := by
      calc
        _ = u * Real.exp (Real.log (2 / u)) := by
          rw [Real.exp_log (by positivity), mul_div_cancel₀ _ hu.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hd) hu.le
    exact iff_of_true ((LocSiteSums.plane_chord_le_two _ _).trans htwo)
      ((LocSiteSums.plane_chord_le_two _ _).trans htwo)

private theorem midpoint_lower (e f : Bond 0) :
    (stepNorm (toLattice f.1 - toLattice e.1) : ℝ) ≤ bondDist e f + 1 := by
  obtain ⟨⟨e₁,e₂⟩,μ⟩ := e
  obtain ⟨⟨f₁,f₂⟩,ν⟩ := f
  let a := ((coordInt e₁ - coordInt f₁ : ℤ) : ℝ)
  let b := ((coordInt e₂ - coordInt f₂ : ℤ) : ℝ)
  have hn : (stepNorm (toLattice (f₁,f₂) - toLattice (e₁,e₂)) : ℝ) = |a| + |b| := by
    change (((coordInt f₁ - coordInt e₁).natAbs +
      (coordInt f₂ - coordInt e₂).natAbs : ℕ) : ℝ) = _
    dsimp only [a,b]
    rw [← neg_sub (coordInt f₁) (coordInt e₁),← neg_sub (coordInt f₂) (coordInt e₂)]
    simp [abs_sub_comm]
  rw [hn]
  have hh (s t : ℝ) : |s| ≤ |s + t| + |t| := by
    simpa only [add_neg_cancel_right,abs_neg] using abs_add_le (s + t) (-t)
  change |a| + |b| ≤ |a + ((if μ = 0 then 1 else 0) - if ν = 0 then 1 else 0) / 2| +
    |b + ((if μ = 1 then 1 else 0) - if ν = 1 then 1 else 0) / 2| + 1
  fin_cases μ <;> fin_cases ν <;> norm_num <;>
    linarith [hh a (1 / 2),hh a (-1 / 2),hh b (1 / 2),hh b (-1 / 2)]

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G]
    [AddCommGroup G'] {X : StepOn 𝕜 n G G'} {C : Finset (StepLabel G G')}
    {V W : Config G' n}

local notation "B" => supportUnion X.supp C

/-- The read scales and agreement of the output on the retained support. -/
structure OutputContext (X : StepOn 𝕜 n G G') (C : Finset (StepLabel G G'))
    (V W : Config G' n) : Prop where
  scales : ReadScales X.toStepData
  coarse : X.T.IsCoarse X.g X.T'
  threshold : 0 < X.u'
  maskRadius : (X.g.side : ℝ) * (X.S.rStar * Real.log (2 / X.u')) ≤ X.M / 8
  agree : ∀ Y ∈ supportUnion X.supp C, V Y = W Y

namespace OutputContext

variable (h : OutputContext X C V W)

include h

theorem parent_eq (x : G) (hx : x ∈ X.sites B) :
    X.parent V x = X.parent W x :=
  h.agree _ ((sites_mem X h.scales.grid h.coarse _ _).mp hx)

theorem diff_eq {e : EdgeOf G'} (he : e ∈ X.T'.bondsIn B) :
    X.T'.diff V e = X.T'.diff W e := by
  classical
  have hm := Finset.mem_filter.mp he
  unfold Periods.diff
  rw [h.agree _ hm.2,h.agree _ (Finset.mem_product.mp hm.1).1]

theorem read (q : Config G n) : ReadContext X B C V q q :=
  ⟨h.scales.grid,h.coarse,h.scales.side,Finset.Subset.rfl,h.scales.avg,fun _ _ => rfl⟩

theorem mask_eq {a : Lattice} (ha : Core X C a) {e : EdgeOf G'}
    (he : Close X.T a (coarsePos X e) (X.M / 2 : ℝ)) :
    X.T'.mask X.S.rStar X.u' V e = X.T'.mask X.S.rStar X.u' W e := by
  apply mask_congr X.T' V W h.scales.radius h.threshold e
  intro f hf
  let y := X.T'.proj (toLattice f.1)
  have hs : (0 : ℝ) < X.g.side := by exact_mod_cast h.scales.grid.side_pos
  have hp : X.T'.proj (toLattice f.1 - toLattice (X.T'.liftBond e).1) = y - e.1 := by
    simp [y,Periods.liftBond,LocSiteSums.toLattice_toPlane,X.T'.proj_lift]
  have hd : X.T'.dist e.1 y ≤ bondDist (X.T'.liftBond e) f + 1 :=
    (ObsTorus.dist_le X.T' hp).trans
      ((ObsLoads.euclNorm_le_stepNorm _).trans (midpoint_lower _ _))
  have hcut : (X.g.side : ℝ) * bondDist (X.T'.liftBond e) f ≤ X.M / 8 :=
    (mul_le_mul_of_nonneg_left hf.le hs.le).trans h.maskRadius
  have hmul := mul_le_mul_of_nonneg_left hd hs.le
  rw [mul_add] at hmul
  have hclose : Close X.T (X.g.blockPlace (X.T'.lift e.1))
      (X.g.blockPlace (X.T'.lift y)) (X.M / 8 + X.g.side : ℝ) := by
    apply Close.of_le
    rw [MarkedValue.centres_dist h.scales.grid h.coarse]
    linarith
  have hb := (he.trans (coarse_base (T := X.T) h.scales.grid e)).trans hclose
  have ht : X.T'.dist y (y + X.T'.step f.2) ≤ 1 := by
    refine (ObsTorus.dist_le X.T' (z := unitStep f.2) (by simp [Periods.step])).trans ?_
    exact (ObsEnergy.unit_length _).le
  have htclose : Close X.T (X.g.blockPlace (X.T'.lift y))
      (X.g.blockPlace (X.T'.lift (y + X.T'.step f.2))) X.g.side := by
    apply Close.of_le
    rw [MarkedValue.centres_dist h.scales.grid h.coarse]
    exact (mul_le_mul_of_nonneg_left ht hs.le).trans_eq (mul_one _)
  have hy : y ∈ B := (read_subset_support X h.scales.grid h.scales.side C)
    (core_block X h.scales.grid h.coarse ha (hb.mono (by linarith [h.scales.side])))
  have hy' : y + X.T'.step f.2 ∈ B :=
    (read_subset_support X h.scales.grid h.scales.side C)
      (core_block X h.scales.grid h.coarse ha
        ((hb.trans htclose).mono (by linarith [h.scales.side])))
  unfold bondDiff Periods.extend
  rw [LocSiteSums.planeTip_proj,h.agree _ hy',h.agree _ hy]

end OutputContext

end SigmaModel.ExpComponents

