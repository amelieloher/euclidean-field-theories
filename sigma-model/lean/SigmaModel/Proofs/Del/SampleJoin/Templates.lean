module

public import SigmaModel.Proofs.JoinCont.Assembled.Closed.JoinContinuum
public import SigmaModel.Defs.Del.Refinement
public import SigmaModel.Proofs.Del.SampleJoin.FiniteNet
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Continuum templates for DelSampleJoin

At fixed derivative bound the admissible pairs admit a finite net of smooth pairs,
with uniform field and derivative approximation on the buffered disk. Each net point
has a continuum joining chain, as in P2:L4491–4507 and P2:L4517–4519.
-/

public section

namespace SigmaModel.DelSampleJoin

open Del MeasureTheory

structure EndpointPair (rad lstar G B : ℝ) where
  left : JoinContField
  right : JoinContField
  left_regular : JoinContRegular rad left
  right_regular : JoinContRegular rad right
  left_density : JoinContDensityBound rad G left
  right_density : JoinContDensityBound rad G right
  left_deriv : DerivativeBound rad B left
  right_deriv : DerivativeBound rad B right
  exterior : Set.EqOn left right (joinContDisk (lstar + 1))ᶜ

private theorem disk_subset_region (rad : ℝ) :
    joinContDisk (rad + 1) ⊆ joinContRegion rad := by
  intro x hx
  simp only [joinContDisk, Metric.mem_closedBall] at hx
  exact Metric.mem_ball.mpr (by linarith)

private theorem field_dist_le {rad B : ℝ} {u : JoinContField}
    (hu : JoinContRegular rad u) (hB : DerivativeBound rad B u)
    {x y : E2} (hx : x ∈ joinContRegion rad) (hy : y ∈ joinContRegion rad) :
    dist (u x) (u y) ≤ B * dist x y := by
  have hdiff z (hz : z ∈ joinContRegion rad) : DifferentiableAt ℝ u z :=
    ((hu.1 z hz).contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)
  rw [dist_comm (u x) (u y), dist_comm x y, dist_eq_norm, dist_eq_norm]
  exact (convex_ball (0 : E2) (rad + 2)).norm_image_sub_le_of_norm_fderiv_le
    hdiff hB.1 hx hy

private abbrev FieldJetPair := Amb 3 × Amb 3 × (E2 →L[ℝ] Amb 3) × (E2 →L[ℝ] Amb 3)

/-- Each net point is an admissible pair to which the continuum theorem applies. -/
theorem endpointPair_net {rad lstar G B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∃ net : Set (EndpointPair rad lstar G B), net.Finite ∧
      ∀ (u : EndpointPair rad lstar G B), ∃ v ∈ net, ∀ x ∈ joinContDisk (rad + 1),
        ‖u.left x - v.left x‖ < ε ∧ ‖u.right x - v.right x‖ < ε ∧
        ‖fderiv ℝ u.left x - fderiv ℝ v.left x‖ < ε ∧
        ‖fderiv ℝ u.right x - fderiv ℝ v.right x‖ < ε := by
  let X := joinContDisk (rad + 1)
  let f (u : EndpointPair rad lstar G B) (x : X) : FieldJetPair :=
    (u.left x, u.right x, fderiv ℝ u.left x, fderiv ℝ u.right x)
  let : CompactSpace X := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hX : TotallyBounded (Set.univ : Set X) := isCompact_univ.totallyBounded
  let S := Metric.closedBall (0 : FieldJetPair) (max 1 B)
  have hS : TotallyBounded S := (isCompact_closedBall _ _).totallyBounded
  have hrange (u : EndpointPair rad lstar G B) (x : X) : f u x ∈ S := by
    have hx := disk_subset_region rad x.property
    simp only [S, Metric.mem_closedBall, dist_zero_right, f, Prod.norm_def, max_le_iff]
    exact ⟨(u.left_regular.2 x hx).le.trans (le_max_left _ _),
      (u.right_regular.2 x hx).le.trans (le_max_left _ _),
      (u.left_deriv.1 x hx).trans (le_max_right _ _),
      (u.right_deriv.1 x hx).trans (le_max_right _ _)⟩
  have hlip (u : EndpointPair rad lstar G B) (x y : X) :
      dist (f u x) (f u y) ≤ B * dist x y := by
    have hx := disk_subset_region rad x.property
    have hy := disk_subset_region rad y.property
    simp only [f, Prod.dist_eq, max_le_iff]
    exact ⟨field_dist_le u.left_regular u.left_deriv hx hy,
      field_dist_le u.right_regular u.right_deriv hx hy,
      by simpa only [Subtype.dist_eq, dist_eq_norm] using u.left_deriv.2 x hx y hy,
      by simpa only [Subtype.dist_eq, dist_eq_norm] using u.right_deriv.2 x hx y hy⟩
  obtain ⟨net, hfin, hnet⟩ := finite_uniform_net f hX hS hrange (fun e he => by
    refine ⟨e / B, by positivity, fun u x y hxy => (hlip u x y).trans_lt ?_⟩
    exact (lt_div_iff₀' hB).mp hxy) hε
  refine ⟨net, hfin, fun u => ?_⟩
  obtain ⟨v, hv, hdist⟩ := hnet u
  refine ⟨v, hv, fun x hx => ?_⟩
  have h := hdist ⟨x, hx⟩
  simp only [f, Prod.dist_eq, max_lt_iff] at h
  simpa only [dist_eq_norm] using h

private theorem regular_mono {R R' : ℝ} {u : JoinContField}
    (hle : R ≤ R') (hu : JoinContRegular R' u) : JoinContRegular R u := by
  have hs : joinContRegion R ⊆ joinContRegion R' :=
    Metric.ball_subset_ball (add_le_add_left hle _)
  exact ⟨hu.1.mono hs, fun x hx => hu.2 x (hs hx)⟩

theorem paired_energy_extension {R rad l : ℝ} {u v : JoinContField}
    (hl : l ≤ R) (hR : R ≤ rad) (hu : JoinContRegular rad u) (hv : JoinContRegular rad v)
    (he : Set.EqOn v u (joinContDisk l)ᶜ) :
    joinContEnergy v (joinContDisk rad) - joinContEnergy v (joinContDisk R) =
      joinContEnergy u (joinContDisk rad) - joinContEnergy u (joinContDisk R) := by
  have hd : joinContDisk l ⊆ joinContDisk R := Metric.closedBall_subset_closedBall hl
  have hd' : joinContDisk l ⊆ joinContDisk rad :=
    hd.trans (Metric.closedBall_subset_closedBall hR)
  have hb : MeasureTheory.volume (frontier (joinContDisk l)) = 0 :=
    measure_mono_null Metric.frontier_closedBall_subset_sphere
      (MeasureTheory.Measure.addHaar_sphere MeasureTheory.volume (0 : E2) l)
  have common {x : ℝ} (hx : x ≤ rad) (h : joinContDisk l ⊆ joinContDisk x) :
      joinContEnergy v (joinContDisk x) - joinContEnergy u (joinContDisk x) =
        joinContEnergy v (joinContDisk l) - joinContEnergy u (joinContDisk l) := by
    have hT : joinContDisk x ⊆ joinContDisk (rad + 1) :=
      Metric.closedBall_subset_closedBall (by linarith)
    have heq := joinCont_energy_split hu hv (S := joinContDisk l) (T := joinContDisk x)
      Metric.isClosed_closedBall.measurableSet hb he Metric.isClosed_closedBall.measurableSet hT
    rwa [Set.inter_eq_right.mpr h] at heq
  linarith [common hR hd, common le_rfl hd']

/-- The common support radius and jump-count bound come from the continuum theorem.
The template paths can be extended across the entire sampling buffer. -/
theorem continuum_templates {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) {lstar G α : ℝ}
    (hl : 0 < lstar) (hG : 1 ≤ G) (hα : 0 < α) :
    ∃ (R : ℝ) (N : ℕ), lstar + 2 < R ∧
      ∀ (rad ratio B ε : ℝ), R ≤ rad → 1 ≤ ratio → 0 < B → 0 < ε →
      ∃ net : Set (EndpointPair rad lstar G B), net.Finite ∧
        (∀ u ∈ net, ∀ rad' : ℝ, R ≤ rad' → rad' ≤ rad →
          ∃ n ≤ N, JoinContChain ψ ratio rad' (Metric.ball 0 R)
            (max (joinContEnergy u.left (joinContDisk rad'))
              (joinContEnergy u.right (joinContDisk rad')) + α) n u.left u.right) ∧
        ∀ (u : EndpointPair rad lstar G B), ∃ v ∈ net, ∀ x ∈ joinContDisk (rad + 1),
          ‖u.left x - v.left x‖ < ε ∧ ‖u.right x - v.right x‖ < ε ∧
          ‖fderiv ℝ u.left x - fderiv ℝ v.left x‖ < ε ∧
          ‖fderiv ℝ u.right x - fderiv ℝ v.right x‖ < ε := by
  obtain ⟨R, N, hR, hjoin⟩ :=
    JoinContinuum.proof ψ hψ (lstar + 1) G α (by linarith) hG hα
  refine ⟨R, N, by linarith, fun rad ratio B ε hle hr hB hε => ?_⟩
  obtain ⟨net, hfin, hnet⟩ := endpointPair_net (rad := rad) (lstar := lstar) (G := G) hB hε
  refine ⟨net, hfin, ?_, hnet⟩
  intro u _ rad' hrad' hle'
  have hd := Metric.closedBall_subset_closedBall (x := (0 : E2)) hle
  obtain ⟨n, hn, hc⟩ := hjoin ratio hr u.left u.right (regular_mono hle u.left_regular)
    (regular_mono hle u.right_regular) (fun x hx => u.left_density x (hd hx))
    (fun x hx => u.right_density x (hd hx)) u.exterior
  have hlreg := regular_mono hle' u.left_regular
  have hrreg := regular_mono hle' u.right_regular
  have he := paired_energy_extension (by linarith : lstar + 1 ≤ R)
    hrad' hlreg hrreg u.exterior.symm
  have hc' := JoinContChainExtend.proof ψ ratio R rad' (Metric.ball 0 R) _ n
    u.left u.right hrad' (Set.Subset.refl _) hlreg hc
  refine ⟨n, hn, ?_⟩
  convert hc' using 2
  rcases le_total (joinContEnergy u.left (joinContDisk R))
      (joinContEnergy u.right (joinContDisk R)) with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]
    linarith
  · rw [max_eq_left h, max_eq_left (by linarith)]
    linarith

end SigmaModel.DelSampleJoin
