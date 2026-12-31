module

public import SigmaModel.Proofs.Lift.Uncut.PhysicalCoordinates
public import SigmaModel.Proofs.Lift.Velocity.Chart

/-! Smooth chart differential columns with uniform jets on the physical chart,
L4011–L4016 (LiftUncutSmooth). -/

public section

namespace SigmaModel.LiftUncutSmoothProof

open Bg LiftFlatScore LiftVelocity LiftFlatProof
open scoped RealInnerProductSpace

noncomputable section

variable {n L : ℕ} [NeZero L]

@[expose] def physicalTriple (p : Triple n) : Triple n :=
  (p.1, spinProj p.1 p.2.1, physicalInput p)

theorem physicalTriple_smooth (p : Triple n) (hp : -1 < inner ℝ p.2.1 p.1) :
    ContDiffAt ℝ (⊤ : ENat) physicalTriple p :=
  contDiffAt_fst.prodMk ((spinProj_smooth contDiffAt_fst contDiffAt_snd.fst).prodMk
    (physicalInput_smooth p hp))

theorem physicalTriple_jets (n r : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ p : Triple n, ‖p.1‖ = 1 → ‖p.2.1‖ = 1 → ‖p.2.2‖ = 1 →
      0 ≤ inner ℝ p.2.1 p.1 → LiftFlatScore.JetAt r physicalTriple p K := by
  let U := Metric.sphere (0 : Amb n) 1
  let S : Set (Triple n) := (U ×ˢ (U ×ˢ U)) ∩ {p | 0 ≤ inner ℝ p.2.1 p.1}
  have hU : IsCompact U := isCompact_sphere _ _
  have hS : IsCompact S := (hU.prod (hU.prod hU)).inter_right
    (isClosed_le continuous_const (continuous_snd.fst.inner continuous_fst))
  obtain ⟨K, hK, hj⟩ := LiftFlatScore.JetAt.compact hS
    (fun p hp => (physicalTriple_smooth p (lt_of_lt_of_le (by norm_num) hp.2)).of_le
      (by simp : (r : WithTop ENat) ≤ (⊤ : ENat)))
  exact ⟨K, hK, fun p he hv hq hi => hj p
    ⟨⟨mem_sphere_zero_iff_norm.mpr he, mem_sphere_zero_iff_norm.mpr hv,
      mem_sphere_zero_iff_norm.mpr hq⟩, hi⟩⟩

private theorem column_formula (p : Triple n) (τ : RotPlane n) (j : Fin n) :
    chartColumn p τ j =
      -(commonPoint p τ.1.1) * (fderiv ℝ commonPoint p (0, 0, EuclideanSpace.single j 1)) τ.1.2 +
      (commonPoint p τ.1.2) * (fderiv ℝ commonPoint p (0, 0, EuclideanSpace.single j 1)) τ.1.1 := by
  simp [chartColumn, liftPlaneCoord, spinGenerator, spinMatrix, EuclideanSpace.inner_single_right]
  ring

theorem column_smooth (p : Triple n)
    (hp : ContDiffAt ℝ (⊤ : ENat) commonPoint p) (τ : RotPlane n) (j : Fin n) :
    ContDiffAt ℝ (⊤ : ENat) (fun q => chartColumn q τ j) p := by
  simp only [column_formula]
  have hd : ContDiffAt ℝ (⊤ : ENat) (fun q => fderiv ℝ commonPoint q
      (0, 0, EuclideanSpace.single j 1)) p :=
    (hp.fderiv_right (by simp : ((⊤ : ENat) : WithTop ENat) + 1 ≤
      ((⊤ : ENat) : WithTop ENat))).clm_apply contDiffAt_const
  have hcoord (i : Fin n) : ContDiff ℝ (⊤ : ENat) (fun t : Amb n => t i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact (((hcoord _).contDiffAt.comp p hp).neg.mul ((hcoord _).contDiffAt.comp p hd)).add
    (((hcoord _).contDiffAt.comp p hp).mul ((hcoord _).contDiffAt.comp p hd))

/-- Every finite jet of a chart differential column is bounded on a compact physical box. -/
theorem column_jets (n r : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (e : Sph n) (u v : Amb n),
      ‖u‖ ≤ 1 / 2 → ‖v‖ ≤ 1 / 2 → ∀ τ j,
      LiftFlatScore.JetAt r (fun p => chartColumn p τ j) (e, u, v) M := by
  classical
  let S := Metric.sphere (0 : Amb n) 1 ×ˢ
    (Metric.closedBall (0 : Amb n) (1 / 2) ×ˢ Metric.closedBall (0 : Amb n) (1 / 2))
  have hS : IsCompact S := (isCompact_sphere _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hcd (k : RotPlane n × Fin n) : ∀ p ∈ S,
      ContDiffAt ℝ r (fun q => chartColumn q k.1 k.2) p := by
    intro p hp
    refine (column_smooth p ?_ k.1 k.2).of_le (by simp)
    have hu : ‖p.2.1‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp.2.1
    have hv : ‖p.2.2‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp.2.2
    exact commonPoint_contDiffAt ⟨p.1, hp.1⟩ (hu.trans_lt (by norm_num))
      (hv.trans_lt (by norm_num))
  choose M hM hjet using fun k => LiftFlatScore.JetAt.compact hS (hcd k)
  refine ⟨1 + ∑ k, M k, le_add_of_nonneg_right
    (Finset.sum_nonneg fun k _ => by linarith [hM k]), ?_⟩
  intro e u v hu hv τ j
  have hp : ((e : Amb n), u, v) ∈ S :=
    ⟨e.property, by simpa [Metric.mem_closedBall, dist_zero_right] using hu,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hv⟩
  exact (hjet (τ,j) _ hp).mono
    ((Finset.single_le_sum (fun k _ => (zero_le_one.trans (hM k))) (Finset.mem_univ (τ,j))).trans
      (le_add_of_nonneg_left zero_le_one))

@[expose] def ambientColumn (D : LiftStepData n L) (e : Sph n)
    (x : LiftLabel (Fine D) n) (j : Fin n) (u : AmbientPair D) : ℝ :=
  chartColumn (physicalTriple (spinTriple D e x.1 u)) x.2 j

theorem ambientColumn_smooth (D : LiftStepData n L) (e : Sph n)
    (x : LiftLabel (Fine D) n) (j : Fin n) (p : Config (JointSite D) n)
    (hanti : -1 < inner ℝ (p (Sum.inr (D.chart.parent x.1)) : Amb n) (e : Amb n))
    (hu : ‖spinProj (e : Amb n) (p (Sum.inr (D.chart.parent x.1)) : Amb n)‖ < 1)
    (hv : ‖physicalInput (spinTriple D e x.1 (ambientConfig p))‖ < 1) :
    ContDiffAt ℝ (⊤ : ENat) (ambientColumn D e x j) (ambientConfig p) := by
  have ht : ContDiffAt ℝ (⊤ : ENat) (spinTriple D e x.1) (ambientConfig p) :=
    contDiffAt_infty.mpr fun r => (triple_jet D e x.1 r p).smooth
  have hpt := (physicalTriple_smooth (spinTriple D e x.1 (ambientConfig p)) hanti).comp _ ht
  exact (column_smooth _ (commonPoint_contDiffAt e hu hv) x.2 j).comp (ambientConfig p) hpt

theorem ambientColumn_jets (n r : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (L : ℕ) [NeZero L] (D : LiftStepData n L)
      (e : Sph n) (x : LiftLabel (Fine D) n) (j : Fin n) (p : Config (JointSite D) n),
      0 ≤ inner ℝ (p (Sum.inr (D.chart.parent x.1)) : Amb n) (e : Amb n) →
      ‖spinProj (e : Amb n) (p (Sum.inr (D.chart.parent x.1)) : Amb n)‖ ≤ 1/2 →
      ‖physicalInput (spinTriple D e x.1 (ambientConfig p))‖ ≤ 1/2 →
      LiftFlatScore.JetAt r (ambientColumn D e x j) (ambientConfig p) K := by
  obtain ⟨A, hA, ha⟩ := physicalTriple_jets n r
  obtain ⟨B, hB, hb⟩ := column_jets n r
  let T := r.factorial * A
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos r) hA
  refine ⟨r.factorial * B * T^r, one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos r) hB)
    (one_le_pow₀ hT), ?_⟩
  intro L _ D e x j p hanti hu hv
  have h := (triple_jet D e x.1 r p).comp
    (ha (spinTriple D e x.1 (ambientConfig p)) (by simp [spinTriple])
      (by simp [spinTriple, ambientConfig]) (by simp [spinTriple, ambientConfig]) hanti)
  rw [max_self, one_pow, mul_one] at h
  have hh := h.comp (hb e _ _ hu hv x.2 j)
  rw [max_eq_right hT] at hh
  exact hh

end

end SigmaModel.LiftUncutSmoothProof

