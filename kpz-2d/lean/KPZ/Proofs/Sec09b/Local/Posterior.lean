module

public import KPZ.Statements.Sec09b.Decomposition
public import KPZ.Proofs.Sec09b.Local.Cells
import KPZ.Proofs.Sec09b.OneInterval
import KPZ.Proofs.Sec09b.OneInterval.Weights
import KPZ.Proofs.Foundations.Split.Gluing
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Sanity
import KPZ.Proofs.Foundations.FeynmanKac.Shift

/-! The local bridge mixture of Step 3 of the proof of Lemma 9.22. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.IntervalLocal

open OneIntervalProof

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {η : Mollifier} {d v a b : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}

public theorem bridge_ends (hab : a < b) (x y : Plane) :
    ∀ᵐ X ∂bridge a b x y, (X a, X b) = (x, y) := by
  have hm : Measurable (bridgePath a b x y) :=
    (Foundations.Measurability.measurable_bridgePath a b).comp
      ((measurable_const (a := (x, y))).prodMk measurable_id)
  have he : MeasurableSet {X : Path | (X a, X b) = (x, y)} :=
    measurableSet_eq_fun ((ContinuousMap.measurable_eval a).prodMk
      (ContinuousMap.measurable_eval b)) measurable_const
  rw [bridge, ae_map_iff hm.aemeasurable he]
  filter_upwards [Foundations.split_bridge_endpoints] with B hB
  have hθ : Set.projIcc (0 : ℝ) 1 zero_le_one ((b - a) / (b - a)) = 1 := by
    apply Subtype.ext
    simp [Set.projIcc, (sub_ne_zero.mpr hab.ne')]
  change ((x + _ • (y - x) + Real.sqrt (b - a) • B _) ,
    (x + _ • (y - x) + Real.sqrt (b - a) • B _)) = _
  rw [hθ, hB.2]
  simp [Set.projIcc, hB.1]

/-- Finiteness of the denominator in the posterior mixture. -/
public theorem prior_mass_finite (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) {s : ℝ} (hs : 4 ≤ s) {n j : ℕ} (hj : j < n) :
    let a : ℝ := j * s
    let b : ℝ := (j + 1) * s
    let t : ℝ := n * s
    ∀ᵐ ω ∂P, (∫⁻ z, twoEndedMass η d v ξ a b z.1 z.2 ω
        ∂intervalPrior η d v ξ t a b ω) ≠ 0 ∧
      (∫⁻ z, twoEndedMass η d v ξ a b z.1 z.2 ω
        ∂intervalPrior η d v ξ t a b ω) ≠ ⊤ := by
  dsimp only
  let a : ℝ := j * s
  let b : ℝ := (j + 1) * s
  let t : ℝ := n * s
  let ν : Kernel Ω (Plane × Plane) := Kernel.const Ω (Measure.dirac (0, 0))
  let M (I : Set ℝ) := mass η d v ξ I 0 t ν
  have ht : 0 < t := mul_pos (by exact_mod_cast (Nat.zero_lt_of_lt hj)) (by linarith)
  have hmass (I : Set ℝ) (hI : MeasurableSet I) (hsub : I ⊆ Icc 0 t) :
      ∀ᵐ ω ∂P, M I ω ≠ 0 ∧ M I ω ≠ ⊤ := by
    have hm : Measurable (M I) := by
      have hW := Foundations.Measurability.measurable_factor η hd hv (by simp : 0 < (⊤ : ℝ≥0∞))
        hξ.measurable_uncurry hI 0 t (G := 1) measurable_const
      have hw : M I = fun ω => ∫⁻ X, ENNReal.ofReal
          (weight η d v ξ (I ∩ Icc 0 t) X ω) ∂bridge 0 t 0 0 := by
        funext ω
        dsimp only [M]
        rw [mass, Kernel.const_apply, lintegral_dirac]
      rw [hw]
      have h := hW.comp (measurable_swap (α := Ω) (β := Path))
      simpa only [Function.comp_def, id_eq, Prod.swap_prod_mk, Pi.one_apply, one_mul] using
        h.lintegral_prod_right'
    obtain ⟨hpos, hexp⟩ := Foundations.massMeanOne η d v ⊤ hd hv le_top
      Ω P ξ hξ.toIsWhiteNoise I hI 0 t ht (Measure.dirac (0, 0)) inferInstance
    filter_upwards [ae_lt_top hm (hexp.trans_ne ENNReal.one_ne_top)] with ω hω
    exact ⟨(hpos ω).ne', hω.ne⟩
  have hm := measurableEndsRemoved t a b
  have hE := hmass (endsRemovedSet t a b) hm endsRemoved_subset
  have hF := hmass (intervalFreeSet t a b) (hm.diff measurableSet_Icc)
    (sdiff_subset.trans endsRemoved_subset)
  have he := (intervalDecomposition η d v hd hv Ω P ξ hξ s hs n j hj).2.1
  filter_upwards [he, hE, hF] with ω hω hEω hFω
  change M (endsRemovedSet t a b) ω = M (intervalFreeSet t a b) ω * _ at hω
  constructor
  · intro hn
    rw [hn, mul_zero] at hω
    exact hEω.1 hω
  · intro hn
    rw [hn, ENNReal.mul_top hFω.1] at hω
    exact hEω.2 hω

@[expose] public def stayInDisk (a b R : ℝ) (o : Plane) : Set Path :=
  {X | ∀ u ∈ Icc (a + 1) (b - 1) ∩ Icc a b, X u ∈ Metric.closedBall o R}

public theorem measurable_stayInDisk (a b R : ℝ) (o : Plane) :
    MeasurableSet (stayInDisk a b R o) := by
  let J := Icc (a + 1) (b - 1) ∩ Icc a b
  have he : stayInDisk a b R o = ⋂ u : (J : Set ℝ), (fun X : Path => X u) ⁻¹' Metric.closedBall o R := by
    ext X
    simp [J, stayInDisk]
  rw [he]
  exact (isClosed_iInter fun u : J => Metric.isClosed_closedBall.preimage
    (show Continuous (fun X : Path => X (u : ℝ)) from continuous_eval_const _)).measurableSet

/-- A path that stays near its starting point lands in one cell and in the
disk for that cell. -/
public theorem stayInDisk_of_displacement {r L R : ℝ} (hr : 0 < r) (hR : L + r ≤ R)
    {X : Path} (hX : ∀ u ∈ Icc a b, ‖X u - X a‖ ≤ L) :
    X ∈ stayInDisk a b R (squareCentre r (squareIndex r (X a))) := by
  intro u hu
  rw [Metric.mem_closedBall, dist_eq_norm]
  have h := norm_add_le (X u - X a) (X a - squareCentre r (squareIndex r (X a)))
  rw [sub_add_sub_cancel] at h
  exact h.trans ((add_le_add (hX u hu.2) (norm_sub_centre_le hr _)).trans hR)

/-- In the local mixture, integrating a test on the endpoints and bridge
amounts to integrating the test with the actual endpoint evaluations. -/
public theorem bridge_test_endpoints {F : (Plane × Plane) → Path → ℝ≥0∞}
    (hab : a < b) (z : Plane × Plane) (W : Path → ℝ≥0∞) :
    (∫⁻ X, F (X a, X b) X * W X ∂bridge a b z.1 z.2) =
      ∫⁻ X, F z X * W X ∂bridge a b z.1 z.2 :=
  lintegral_congr_ae ((bridge_ends hab z.1 z.2).mono fun X hX => by
    change F (X a, X b) X * W X = F z X * W X
    rw [hX])

/-- The probability of a test on the clamped local path can be computed
by its conditional density over the prior and the bridge. -/
public theorem sampled_test {s : ℝ} {n j : ℕ} (hj : j < n) (hs : 4 ≤ s)
    (hξ : IsRegularWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (E : Set (Ω × Path)) (hE : MeasurableSet E)
    (hClamp : ∀ ω X, (ω, Path.clamp (j * s) ((j + 1) * s) X) ∈ E ↔ (ω, X) ∈ E) :
    let a : ℝ := j * s
    let b : ℝ := (j + 1) * s
    let t : ℝ := n * s
    let Q := sampledLaw η d v P ξ (endsRemovedSet t a b) 0 t
      (Kernel.const Ω (Measure.dirac (0, 0)))
    Q E = ∫⁻ ω,
      (∫⁻ z, (∫⁻ X, (E.indicator (fun _ => (1 : ℝ≥0∞)) (ω, X)) *
          ENNReal.ofReal (weight η d v ξ (Icc (a + 1) (b - 1) ∩ Icc a b) X ω)
            ∂bridge a b z.1 z.2) ∂intervalPrior η d v ξ t a b ω) /
        (∫⁻ z, twoEndedMass η d v ξ a b z.1 z.2 ω ∂intervalPrior η d v ξ t a b ω) ∂P := by
  classical
  have h := (intervalDecomposition η d v hd hv Ω P ξ hξ s hs n j hj).2.2
    (E.indicator (fun _ => (1 : ℝ≥0∞))) (measurable_const.indicator hE)
  have he : (fun p : Ω × Path => E.indicator (fun _ => (1 : ℝ≥0∞))
      (p.1, Path.clamp (j * s) ((j + 1) * s) p.2)) = E.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext p
    simp only [indicator, hClamp]
  rw [he, lintegral_indicator hE, lintegral_const, one_mul, Measure.restrict_apply_univ] at h
  exact h

end KPZ.IntervalLocal
