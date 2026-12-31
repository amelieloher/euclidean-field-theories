module

public import SigmaModel.Statements.Moves.Selection
public import SigmaModel.Proofs.Moves.Caps.Quadratic
public import SigmaModel.Proofs.Bg.Sphere.Polar.Caps

/-!
# CompactDescendingCaps (P2:L1592)

Use a coordinate with diagonal at most the mean trace, the quadratic-form
Lipschitz estimate and the uniform chord-ball area bound from L2844.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal
namespace SigmaModel

open MoveCaps Bg.SpherePolar

private theorem pair_continuous {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun z : Sph n => matrixPair A z z) := by
  unfold matrixPair
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  have hc (k : Fin n) : Continuous (fun z : Sph n => (z : Amb n) k) :=
    (PiLp.continuous_apply _ _ k).comp continuous_subtype_val
  exact ((hc i).mul continuous_const).mul (hc j)

private theorem diagonal_direction {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) (h₀ : ℝ)
    (ht : ∑ i, A i i ≤ -5 * n * h₀) :
    ∃ z : Sph n, matrixPair A z z ≤ -5 * h₀ := by
  have hs : (∑ i : Fin n, A i i) ≤ ∑ _i : Fin n, (-5 * h₀) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using ht
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le hne hs
  let z : Sph n := ⟨EuclideanSpace.single i 1, by simp⟩
  refine ⟨z, ?_⟩
  simpa [z, matrixPair, PiLp.single_apply] using hi

private theorem good_cap_mass {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Amb n) (h₀ r : ℝ) (z₀ : Sph n)
    (hcurv : ∀ z ∈ Metric.ball z₀ r, matrixPair A z z ≤ -4 * h₀) :
    let good : Set (Sph n) := {z | inner ℝ v (z : Amb n) ≤ 0 ∧
      matrixPair A z z ≤ -4 * h₀}
    MeasurableSet good ∧ sphUnif n (Metric.ball z₀ r) ≤
      sphUnif n good + sphUnif n good := by
  dsimp only
  let good : Set (Sph n) := {z | inner ℝ v (z : Amb n) ≤ 0 ∧
      matrixPair A z z ≤ -4 * h₀}
  change MeasurableSet good ∧ _
  have hs : Continuous (fun z : Sph n => inner ℝ v (z : Amb n)) :=
    continuous_const.inner continuous_subtype_val
  have hmeas : MeasurableSet good :=
    (isClosed_le hs continuous_const).measurableSet.inter
      (isClosed_le (pair_continuous A) continuous_const).measurableSet
  let flip := rotSpin (LinearIsometryEquiv.neg ℝ (E := Amb n))
  have hf (z : Sph n) : (flip z : Amb n) = -(z : Amb n) := rfl
  have hp : MeasurePreserving flip (sphUnif n) (sphUnif n) :=
    Bg.SphereUniform.proof n _
  have hsub : Metric.ball z₀ r ⊆ good ∪ flip ⁻¹' good := by
    intro z hz
    have hq := hcurv z hz
    by_cases hh : inner ℝ v (z : Amb n) ≤ 0
    · exact Or.inl ⟨hh, hq⟩
    · right
      change inner ℝ v (flip z : Amb n) ≤ 0 ∧ matrixPair A (flip z) (flip z) ≤ -4*h₀
      rw [hf, inner_neg_right]
      refine ⟨by linarith, ?_⟩
      simpa [matrixPair, PiLp.neg_apply] using hq
  refine ⟨hmeas, (measure_mono hsub).trans ?_⟩
  exact (measure_union_le good (flip ⁻¹' good)).trans_eq
    (congrArg (sphUnif n good + ·) (hp.measure_preimage hmeas.nullMeasurableSet))

theorem CompactDescendingCaps.proof : CompactDescendingCaps.Stmt := by
  intro n hn M h₀ hh hM
  obtain ⟨c, _, hc, _, hl, _⟩ := cap_bounds n (by omega)
  let r := min 1 (h₀ / (4 * M))
  have hr : 0 < r := lt_min one_pos (by positivity)
  let a := c * r ^ (n - 1) / 2
  refine ⟨a, by dsimp [a]; positivity, ?_⟩
  intro A v hA hB ht
  obtain ⟨z₀, hz₀⟩ := diagonal_direction (by omega) A h₀ ht
  have hcurv (z : Sph n) (hz : z ∈ Metric.ball z₀ r) :
      matrixPair A z z ≤ -4 * h₀ := by
    have hd := matrixPair_diag_lipschitz A hA hM.le hB z z₀
    have hrad : dist z z₀ ≤ h₀ / (4*M) :=
      (Metric.mem_ball.mp hz).le.trans (min_le_right _ _)
    have he := (le_div_iff₀ (by positivity : 0 < 4*M)).mp hrad
    linarith [(abs_le.mp hd).2]
  obtain ⟨hm, hsum⟩ := good_cap_mass A v h₀ r z₀ hcurv
  refine ⟨hm, ?_⟩
  have hab := (hl z₀ r hr (min_le_left _ _)).trans hsum
  change ENNReal.ofReal a ≤ _
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have he : ENNReal.ofReal (c * r ^ (n-1)) =
      ENNReal.ofReal a + ENNReal.ofReal a := by
    rw [← ENNReal.ofReal_add ha ha]
    congr 1
    dsimp [a]
    ring
  rw [he] at hab
  exact le_of_not_gt (fun hlt => (not_lt_of_ge hab) (ENNReal.add_lt_add hlt hlt))

end SigmaModel
