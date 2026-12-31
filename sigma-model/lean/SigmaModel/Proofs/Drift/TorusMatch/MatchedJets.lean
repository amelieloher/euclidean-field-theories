module

public import SigmaModel.Proofs.Drift.TorusMatch.MatchedFrame
import all SigmaModel.Proofs.Drift.TorusMatch.FrameOuter
import all SigmaModel.Proofs.Drift.TorusMatch.TowerFrame
import SigmaModel.Proofs.Drift.Finite.PartitionJets
import all SigmaModel.Proofs.Step.LowKernels.Orders
import SigmaModel.Proofs.Step.Orders.Proof
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Exact identification of the matched plane cumulant values and their
moving-chart derivative, L2243
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical Filter LowKernelEstimates FormalContraction DriftFiniteJoint DriftTorus
open scoped Topology

variable {d L s : ℕ} [NeZero L] [NeZero s]
variable {φ : ℝ → ℝ} {𝒞 : StepClass} {𝒯 : FormalTower}
variable {κ : ℕ → Lattice → ℝ} {C : ℕ → Lattice → Lattice → ℝ} {ε : ℕ → EdgeCoef}
variable {σ : ℕ → ℕ → ℝ} {K : ℝ}

/-- The local output polynomial read with the squared common-chart scale. -/
noncomputable def matchedPolyPath (a : PolyCoef) (p : ℕ × ℕ) (v : Site s s → Amb d)
    (o : Site s s) (t : ℝ) : ℝ :=
  anchorPoly (Periods.square s s) Finset.univ a p o
    (scaledTangentGram o t (scaledGram v t))

theorem matchedPolyPath_smooth (a : PolyCoef) (p : ℕ × ℕ) (v : Site s s → Amb d)
    (o : Site s s) {k : ℕ∞} :
    ContDiff ℝ k (matchedPolyPath a p v o) := by
  have hg (x y : Site s s) : ContDiff ℝ k (fun t => scaledGram v t x y) :=
    DriftFinite.scaledChord_smooth.comp (show ContDiff ℝ k
      (fun t : ℝ => ((v x,v y),t)) by fun_prop)
  unfold matchedPolyPath
  apply (anchorPoly_smooth _ _ _ _ _).comp
  refine contDiff_pi.mpr fun x => contDiff_pi.mpr fun y => ?_
  unfold scaledTangentGram
  exact (((hg x y).sub (hg o x)).sub (hg o y)).sub
    ((contDiff_id.mul (hg o x)).mul (hg o y))

private theorem poly_readout_germ (a : PolyCoef) (p : ℕ × ℕ) (v : Site s s → Amb d)
    (o : Site s s) :
    (fun g : ℝ => anchorPoly (Periods.square s s) Finset.univ a p o
      (fun x y => inner ℝ (relativePath v o (g^2) x) (relativePath v o (g^2) y)))
      =ᶠ[𝓝 0] fun g => matchedPolyPath a p v o (g^2) := by
  filter_upwards [Filter.eventually_all.mpr fun x => Filter.eventually_all.mpr fun y =>
    scaled_readout_germ v o x y] with g hg
  unfold matchedPolyPath
  congr 1
  funext x y
  exact hg x y

private theorem poly_readout_second (a : PolyCoef) (p : ℕ × ℕ) (v : Site s s → Amb d)
    (o : Site s s) :
    iteratedDeriv 2 (fun g : ℝ => matchedPolyPath a p v o (g^2)) 0 =
      2*deriv (matchedPolyPath a p v o) 0 := by
  change iteratedDeriv 2 (matchedPolyPath a p v o ∘ fun g : ℝ => g^2) 0 = _
  rw [iteratedDeriv_comp_two (by
    simpa using (matchedPolyPath_smooth a p v o (k := 2)).contDiffAt) (by fun_prop)]
  norm_num [iteratedDeriv_pow,deriv_pow]
  ring

private theorem matched_energy_jets (hreg : 𝒯.IsRegular 𝒞 κ C ε) (hn : 𝒯.n = d+1)
    (hg : 𝒯.grid = fun _ => ordinaryGrid φ L) (hs : 𝒯.sym = Finset.univ)
    (ha : ∀ i, CoefBound (𝒯.poly i) σ K)
    (i : ℕ) (o : Site s s) (v : Site s s → Amb d) (hv : ‖v‖ ≤ 1/4) :
    let J := 𝒯.input i (𝒯.poly i) (Periods.square (L*s) (L*s)) (Periods.square s s)
    let E (j : ℕ) (u : Site s s → Amb d) :=
      driftEvalFormalOuter (PowerSeries.coeff j (J.energyAt o)) u
    E 2 v = E 2 (relativeField v o) ∧
      2*E 4 v = iteratedDeriv 2 (fun g => E 2 (relativePath v o (g^2))) 0 +
        2*E 4 (relativeField v o) := by
  let J := 𝒯.input i (𝒯.poly i) (Periods.square (L*s) (L*s)) (Periods.square s s)
  let e := commonPole d
  let u := pad ∘ v
  have he : inner ℝ e e = 1 := by
    rw [real_inner_self_eq_norm_sq,commonPole_norm]; norm_num
  have ht (y : Site s s) : inner ℝ e (u y) = 0 := pad_tangent_eq _
  have hu (a : Leg (Site (L*s) (L*s)) (Site s s)) :
      ‖legValue e u 0 a‖ ≤ 1 := by
    cases a with
    | pole => exact (commonPole_norm d).le
    | out y => exact (pad_norm_eq _).le.trans (((norm_le_pi_norm v y).trans hv).trans (by norm_num))
    | noise x => simp [legValue]
  have hzero := tower_energy_odd (φ := φ) hreg hn hg hs ha i o (legValue e u 0) he ht hu
  have hzero' : ∀ᶠ g : ℝ in 𝓝 0, ∀ j ∈ ({0,1,3} : Finset ℕ),
      (PowerSeries.coeff j (J.energyAt o)).eval (movingLegs e u 0 o g) = 0 := by
    filter_upwards [moving_readout_small (L := L) v o hv,
      moving_legs_tangent e he u ht (0 : Site (L*s) (L*s) → Amb (d+1)) o] with g hg' ht'
    exact tower_energy_odd (φ := φ) hreg hn hg hs ha i o _ ht'.1 ht'.2 hg'
  have h := energy_frame_jets J e he u ht o o hzero hzero'
  have h₂ := energy_moving_readout J v o o 2 (by decide)
  have h₄ := energy_moving_readout J v o o 4 (by decide)
  rw [h₂.eq_of_nhds,h₄.eq_of_nhds,(h₂.iteratedDeriv 2).eq_of_nhds] at h
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),relativePath_zero] at h
  exact h

private theorem matched_derivative {F A B S : ℝ → ℝ} {d α : ℝ}
    (h : S =ᶠ[𝓝 0] fun g => d+α*F g+A g+B g)
    (hF : ContDiffAt ℝ 2 F 0) (hA : ContDiffAt ℝ 2 A 0) (hB : ContDiffAt ℝ 2 B 0) :
    iteratedDeriv 2 S 0 =
      α*iteratedDeriv 2 F 0+iteratedDeriv 2 A 0+iteratedDeriv 2 B 0 := by
  rw [(h.iteratedDeriv 2).eq_of_nhds]
  have hα : ContDiffAt ℝ 2 (fun g => d+α*F g) 0 :=
    contDiffAt_const.add (contDiffAt_const.mul hF)
  have hl := iteratedDeriv_fun_add (hα.add hA) hB
  rw [hl,iteratedDeriv_fun_add hα hA,iteratedDeriv_const_add (by decide : 0 < (2:ℕ)),
    iteratedDeriv_const_mul_field]

/-- The moved plane cumulants are exactly the output polynomial and
kinetic coefficient expressions in the common chart. -/
theorem matched_plane_jets (hreg : 𝒯.IsRegular 𝒞 κ C ε) (hn : 𝒯.n = d+1)
    (hg : 𝒯.grid = fun _ => ordinaryGrid φ L) (hs : 𝒯.sym = Finset.univ)
    (ha : ∀ i, CoefBound (𝒯.poly i) σ K)
    {h : ℝ} (hh : 0 < h) (hσ : ∀ p ∈ polyOrders, 2*h ≤ σ p.1 p.2)
    (i : ℕ) (y : Lattice) (v : Site s s → Amb d) (hv : ‖v‖ ≤ 1/4) :
    let P := Periods.square s s
    let I := 𝒯.input i (𝒯.poly i) Periods.plane Periods.plane
    let J := 𝒯.input i (𝒯.poly i) (Periods.square (L*s) (L*s)) P
    let o := P.proj y
    let S (v : Site s s → Amb d) := driftEvalFormalOuter (I.second y) (v ∘ P.proj)
    let H (v : Site s s → Amb d) := driftEvalFormalOuter (I.fourth y) (v ∘ P.proj)
    let E (j : ℕ) := driftEvalFormalOuter (PowerSeries.coeff j (J.energyAt o)) v
    let A (j h : ℕ) := matchedPolyPath (𝒯.poly (i+1)) (j,h) v o
    S (relativeField v o) = (𝒯.out i).d₂ + 𝒯.α i * E 2 + A 1 1 0 + A 1 2 0 ∧
      fderiv ℝ S (relativeField v o) (relativeVelocity v o) + H (relativeField v o) =
        (𝒯.out i).d₄ + 𝒯.ζ i * E 2 + 𝒯.α i * E 4 +
          deriv (A 1 1) 0 + deriv (A 1 2) 0 +
          A 2 1 0 + A 2 2 0 + 𝒯.α i * A 1 2 0 + A 2 3 0 := by
  let P := Periods.square s s
  let o := P.proj y
  let I := 𝒯.input i (𝒯.poly i) Periods.plane Periods.plane
  let J := 𝒯.input i (𝒯.poly i) (Periods.square (L*s) (L*s)) P
  let S (u : Site s s → Amb d) := driftEvalFormalOuter (I.second y) (u ∘ P.proj)
  let H (u : Site s s → Amb d) := driftEvalFormalOuter (I.fourth y) (u ∘ P.proj)
  let E (j : ℕ) (u : Site s s → Amb d) :=
    driftEvalFormalOuter (PowerSeries.coeff j (J.energyAt o)) u
  let A (j h : ℕ) := matchedPolyPath (𝒯.poly (i+1)) (j,h) v o
  let R (g : ℝ) := relativePath v o (g^2)
  have he := matched_energy_jets (φ := φ) hreg hn hg hs ha i o v hv
  dsimp only at he
  change E 2 v = E 2 (relativeField v o) ∧
    2*E 4 v = iteratedDeriv 2 (fun g => E 2 (R g)) 0 + 2*E 4 (relativeField v o) at he
  have hmatch : ∀ᶠ g : ℝ in 𝓝 0,
      S (R g) = (𝒯.out i).d₂ + 𝒯.α i * E 2 (R g) + A 1 1 (g^2) + A 1 2 (g^2) ∧
      H (R g) = (𝒯.out i).d₄ + 𝒯.ζ i * E 2 (R g) + 𝒯.α i * E 4 (R g) +
        A 2 1 (g^2) + A 2 2 (g^2) + 𝒯.α i * A 1 2 (g^2) + A 2 3 (g^2) := by
    filter_upwards [relative_path_small v o hv,
      poly_readout_germ (𝒯.poly (i+1)) (1,1) v o,
      poly_readout_germ (𝒯.poly (i+1)) (1,2) v o,
      poly_readout_germ (𝒯.poly (i+1)) (2,1) v o,
      poly_readout_germ (𝒯.poly (i+1)) (2,2) v o,
      poly_readout_germ (𝒯.poly (i+1)) (2,3) v o]
      with g hg' h11 h12 h21 h22 h23
    have hm := matched_readout φ hreg hn hg hs ha i y (R g) hg'
    dsimp only at hm
    change S (R g) = _ ∧ H (R g) = _ at hm
    unfold R at hm
    rw [h11,h12,h21,h22,h23] at hm
    exact hm
  have h0 := hmatch.self_of_nhds
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0), R,relativePath_zero] at h0
  have hS := hmatch.mono fun _ h => h.1
  have hEs : ContDiffAt ℝ 2 (fun g => E 2 (R g)) 0 := by
    have hφ (a : Leg (Site (L*s) (L*s)) (Site s s)) :
        ContDiffAt ℝ 7 (fun g => movingLegs (commonPole d) (pad ∘ v) 0 o g a) 0 := by
      cases a with
      | pole => exact chartSpin_smooth _ _ 7
      | out x => exact anchorField_smooth _ _ _ 7
      | noise x => exact contDiffAt_const
    have hunit : inner ℝ (commonPole d) (commonPole d) = 1 := by
      rw [real_inner_self_eq_norm_sq,commonPole_norm]; norm_num
    have hm := energy_coefficient_smooth J _ hφ
      (moving_legs_tangent (commonPole d) hunit (pad ∘ v) (fun _ => pad_tangent_eq _) 0 o)
      o 2 (by decide)
    exact hm.congr_of_eventuallyEq (energy_moving_readout J v o o 2 (by decide)).symm
  have hA (j h : ℕ) :
      ContDiffAt ℝ 2 (fun g : ℝ => A j h (g^2)) 0 :=
    ((matchedPolyPath_smooth _ _ v o (k := 2)).comp (contDiff_id.pow 2)).contDiffAt
  have hD := matched_derivative hS hEs (hA 1 1) (hA 1 2)
  rw [poly_readout_second,poly_readout_second] at hD
  have hO := hreg.adapted i
  have hOrd := FormalOrders.proof 𝒞 (𝒯.grid i) (𝒯.ops i) 𝒯.sym (κ i) (C i)
    (ε i) (ε (i+1)) hO 𝒯.n (𝒯.poly i) (positiveRates σ) K
    (positiveRates_pos σ) (coef_inBox (ha i)) Lattice Lattice Periods.plane Periods.plane
    (plane_coarse (𝒯.grid i)) y
  rw [← hreg.c₀_eq] at hOrd
  have hF : (I.second y).IsOuterLe 2 := hOrd.2.2.2.2.2.2.2.1
  have hbox (p : ℕ × ℕ) (hp : p ∈ polyOrders) : h ≤ positiveRates σ p := by
    have hs' : 0 < σ p.1 p.2 := by linarith [hσ p hp]
    rw [show positiveRates σ p = σ p.1 p.2 by simp [positiveRates,hs']]
    linarith [hσ p hp]
  have hbox' : InBox (fun _ => h) (fun _ => K) (𝒯.poly i) :=
    fun p hp => bound_rate_mono (coef_inBox (ha i) p hp) (hbox p hp)
  have hsym : 𝒯.sym.Nonempty := hs ▸ Finset.univ_nonempty
  have hsum := plane_second_summable hO hsym 𝒯.n hh (𝒯.poly i) hbox' y
  rw [← hreg.c₀_eq] at hsum
  have hSs := (projected_outer_smooth (d := d) P.proj hF hsum).1
  have hder := relativePath_derivative S v o (hSs.contDiffAt.of_le (by norm_num))
  change iteratedDeriv 2 (fun g => S (R g)) 0 = _ at hder
  rw [hder] at hD
  dsimp only
  change S (relativeField v o) = (𝒯.out i).d₂ + 𝒯.α i*E 2 v + A 1 1 0 + A 1 2 0 ∧
    fderiv ℝ S (relativeField v o) (relativeVelocity v o) + H (relativeField v o) =
      (𝒯.out i).d₄ + 𝒯.ζ i*E 2 v + 𝒯.α i*E 4 v +
        deriv (A 1 1) 0 + deriv (A 1 2) 0 + A 2 1 0 + A 2 2 0 + 𝒯.α i*A 1 2 0 + A 2 3 0
  refine ⟨by rw [h0.1,← he.1],?_⟩
  rw [h0.2,← he.1]
  change 2*fderiv ℝ S (relativeField v o) (relativeVelocity v o) =
    𝒯.α i*iteratedDeriv 2 (fun x => E 2 (R x)) 0 +
      2*deriv (A 1 1) 0 + 2*deriv (A 1 2) 0 at hD
  linarith only [hD,congrArg (fun z : ℝ => 𝒯.α i*z) he.2]

end SigmaModel.DriftTorusMatch
