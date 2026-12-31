module

public import SigmaModel.Proofs.Step.Tail.MeanPath
public import SigmaModel.Proofs.Exp.FarPrediction.RotationSeries
public import SigmaModel.Proofs.Exp.TransferBound.Transport
public import SigmaModel.Proofs.Tools.Jet.Composition

/-! Coarse polynomial control of the unmarked sample, including its chart
cutoff (L1818–L1823). -/

public section

namespace SigmaModel.StepTail

open LiftFlatScore OrbitDomination GaussianCoordinates
open scoped Topology Matrix

/-- Parent spin derivatives under the weighted output rotation directions. -/
theorem parent_path_budget (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {G : Type} {m : ℕ} (A : Fin m → G → Skew n) (V : Config G n) (y : G) (D u : ℝ),
      m ≤ 8 → 1 ≤ D → 0 ≤ u → u ≤ 1 →
      (∀ i v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        u * D ^ 8 * ‖v‖) →
      LiftFlatScore.JetAt 8 (fun z => (rotateSpins A z V y : Amb n)) 0 (C * D ^ 64) := by
  obtain ⟨C, hC, hspin⟩ := FarPrediction.rotated_spin_bound n 8
  refine ⟨(8 * C) ^ 8, one_le_pow₀ (by linarith), ?_⟩
  intro G m A V y D u hm hD hu hu₁ hA
  refine ⟨(hspin A V y).1.contDiffAt, fun j hj => ?_⟩
  have h := (hspin A V y).2 (u * D ^ 8) (by positivity) hA 0 j hj
  have hm' : (m : ℝ) ≤ 8 := by exact_mod_cast hm
  have hbase : C * (m : ℝ) * (u * D ^ 8) ≤ (8 * C) * D ^ 8 := by
    calc
      _ ≤ C * 8 * (1 * D ^ 8) := by gcongr
      _ = _ := by ring
  refine h.trans ((pow_le_pow_left₀ (by positivity) hbase _).trans ?_)
  have hbase' : 1 ≤ (8 * C) * D ^ 8 :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hD)
  exact (pow_le_pow_right₀ hbase' hj).trans_eq (by rw [mul_pow, ← pow_mul])

/-- The tangent displacement at a site is bounded by the coordinate maximum. -/
private theorem site_noise_bound {I : Type} [Fintype I] {n : ℕ}
    (Z : I × Fin n → ℝ) (y : I) :
    ‖(WithLp.toLp 2 fun i => Z (y, i) : Amb n)‖ ≤ ((n : ℝ) + 1) * ‖Z‖ := by
  have hsq : ‖(WithLp.toLp 2 fun i => Z (y, i) : Amb n)‖ ^ 2 ≤
      (n : ℝ) * ‖Z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin n, ‖Z‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [Real.norm_eq_abs, sq_abs] using
          pow_le_pow_left₀ (norm_nonneg (Z (y, i))) (norm_le_pi_norm Z (y, i)) 2
      _ = _ := by simp
  have hn : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  exact hsq.trans (mul_le_mul_of_nonneg_right hn (sq_nonneg _))

/-- The sampled chart coordinate is a polynomial in the mean, the parent spin,
and the fixed noise vector. -/
theorem coord_path_budget {𝕜 G G' D : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
    [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
    (X : StepOn 𝕜 n G G') (x : G) (Q : Finset G) (V : D → Config G' n) (a : D)
    (y : angleSites X x Q) (Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ) (R : ℝ)
    (hR : 1 ≤ R) (heps : 0 ≤ X.eps) (heps' : X.eps ≤ 1)
    (hparent : LiftFlatScore.JetAt 8 (fun t => (X.parent (V t) y : Amb n)) a R)
    (hmean : LiftFlatScore.JetAt 8 (fun t =>
      X.mu ⟨X.regionOf x Q, ∅, V t, X.parent (V t)⟩ y) a R) :
    LiftFlatScore.JetAt 8 (fun t => movedCoord X x Q (V t) Z y) a
      ((2 + (2 : ℝ) ^ 16) * ((n : ℝ) + 1) * R ^ 2 * (1 + ‖Z‖)) := by
  let e := fun t => (X.parent (V t) y : Amb n)
  let z := (WithLp.toLp 2 fun i => Z (⟨y, angleSites_free X x Q y⟩, i) : Amb n)
  let m := fun t => X.mu ⟨X.regionOf x Q, ∅, V t, X.parent (V t)⟩ y
  have hj := (LiftFlatScore.JetAt.const 8 z a).sub
    ((hparent.inner (LiftFlatScore.JetAt.const 8 z a)).smul_fun hparent)
  have hnoise : LiftFlatScore.JetAt 8 (fun t => tang (e t) z) a
      (‖z‖ + 2 ^ 8 * (2 ^ 8 * R * ‖z‖) * R) := by
    exact hj
  have he : (fun t => movedCoord X x Q (V t) Z y) =
      fun t => m t + X.eps • tang (e t) z := by
    funext t
    unfold movedCoord tangentSample
    dsimp only
    rw [mean_unmarked X]
  rw [he]
  refine (hmean.add (hnoise.smul X.eps)).mono ?_
  have hZ := site_noise_bound Z ⟨y, angleSites_free X x Q y⟩
  have hZ' : ‖z‖ ≤ ((n : ℝ) + 1) * (1 + ‖Z‖) :=
    hZ.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hR2 : R ≤ R ^ 2 := le_self_pow₀ hR (by norm_num)
  have hbase : 0 ≤ ‖z‖ + 2 ^ 8 * (2 ^ 8 * R * ‖z‖) * R := by positivity
  rw [Real.norm_of_nonneg heps]
  calc
    _ ≤ R + 1 * (‖z‖ + 2 ^ 8 * (2 ^ 8 * R * ‖z‖) * R) := by gcongr
    _ ≤ R ^ 2 + ((1 + (2 : ℝ) ^ 16) * R ^ 2) *
        (((n : ℝ) + 1) * (1 + ‖Z‖)) := by
      rw [one_mul]
      apply add_le_add hR2
      calc
        _ ≤ (R ^ 2 * ‖z‖) + 2 ^ 8 * (2 ^ 8 * R * ‖z‖) * R :=
          add_le_add (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hR)) le_rfl
        _ = (1 + (2 : ℝ) ^ 16) * R ^ 2 * ‖z‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hZ' (by positivity)
    _ ≤ _ := by
      have hmul : R ^ 2 ≤ ((n : ℝ) + 1) * R ^ 2 * (1 + ‖Z‖) := by
        calc
          _ ≤ ((n : ℝ) + 1) * R ^ 2 := le_mul_of_one_le_left (by positivity)
            (le_add_of_nonneg_left (Nat.cast_nonneg _))
          _ ≤ _ := le_mul_of_one_le_right (by positivity)
            (le_add_of_nonneg_right (norm_nonneg _))
      nlinarith only [hmul]

/-- Uniform jets for the graph chart on the region where the radial cutoff can be
nonzero. The ambient values and derivatives of the two arguments control the path. -/
theorem chart_path_budget (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
      (e : D → Sph n) (w : D → Amb n) (a : D) (R : ℝ),
      1 ≤ R → ‖w a‖ ≤ 1 / 3 →
      LiftFlatScore.JetAt 8 (fun z => (e z : Amb n)) a R →
      LiftFlatScore.JetAt 8 w a R →
      LiftFlatScore.JetAt 8 (fun z => (chartSpin (e z) (w z) : Amb n)) a (C * R ^ 8) := by
  let S := Metric.sphere (0 : Amb n) 1 ×ˢ Metric.closedBall (0 : Amb n) (1 / 2)
  let F (p : Amb n × Amb n) :=
    √(1 - ‖tang p.1 p.2‖ ^ 2) • p.1 + tang p.1 p.2
  have hS : IsCompact S := (isCompact_sphere _ _).prod (isCompact_closedBall _ _)
  have hF (p : Amb n × Amb n) (hp : p ∈ S) : ContDiffAt ℝ 8 F p := by
    have hnorm : ‖tang p.1 p.2‖ ≤ 1 / 2 :=
      (DensityTransferBound.tang_norm_le (⟨p.1, hp.1⟩ : Sph n) p.2).trans
        (by simpa only [Metric.mem_closedBall, dist_zero_right] using hp.2)
    have hpos : 0 < 1 - ‖tang p.1 p.2‖ ^ 2 := by
      nlinarith [norm_nonneg (tang p.1 p.2)]
    have ht : ContDiffAt ℝ 8 (fun q : Amb n × Amb n => tang q.1 q.2) p := by
      unfold tang
      exact contDiffAt_snd.sub ((contDiffAt_fst.inner ℝ contDiffAt_snd).smul contDiffAt_fst)
    exact (((contDiffAt_const.sub (ht.norm_sq ℝ)).sqrt hpos.ne').smul
      contDiffAt_fst).add ht
  obtain ⟨C, hC, hb⟩ := LiftFlatScore.JetAt.compact hS hF
  refine ⟨((8 : ℕ).factorial : ℝ) * C,
    one_le_mul_of_one_le_of_one_le (by norm_num) hC, ?_⟩
  intro D _ _ e w a R hR hw he hwj
  let p (z : D) := ((e z : Amb n), w z)
  have hp : p a ∈ S := ⟨(e a).property, by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hw.trans (by norm_num)⟩
  have h := (he.pair hwj).comp (hb (p a) hp)
  have hnorm : ‖tang (e a : Amb n) (w a)‖ < 1 :=
    (DensityTransferBound.tang_norm_le (e a) (w a)).trans_lt (hw.trans_lt (by norm_num))
  have ht : ContinuousAt (fun z => tang (e z : Amb n) (w z)) a := by
    unfold tang
    have hi : ContinuousAt (fun z => inner ℝ (e z : Amb n) (w z)) a :=
      he.smooth.continuousAt.inner hwj.smooth.continuousAt
    exact hwj.smooth.continuousAt.sub (hi.smul he.smooth.continuousAt)
  have hgerm : (fun z => (chartSpin (e z) (w z) : Amb n)) =ᶠ[nhds a] F ∘ p := by
    filter_upwards [ht.norm.eventually_lt continuousAt_const hnorm] with z hz
    rw [chartSpin, dite_eq_left hz.le]
    rfl
  refine (h.congr hgerm).mono ?_
  simp only [max_self, max_eq_right hR, le_refl]

end SigmaModel.StepTail

