module

public import SigmaModel.Proofs.Exp.HolomorphicJets.RotationBounds
public import SigmaModel.Proofs.Exp.HolomorphicJets.RealDerivatives

/-!
# Mixed rotation jets of selected sums (L1729–L1739, L7030–L7037)

The absolute jet budget may vary with the complex parameter. Its uniform
finite-sum bound suffices for Cauchy's estimate and locally uniform convergence.
-/

public section

namespace SigmaModel.HolomorphicJets

open Filter Set Metric
open scoped Topology
open LiftFlatScore (JetAt)

theorem holomorphic_rotation_series {G J : Type} [AddCommGroup G] {n r : ℕ}
    {T : Periods G} {u : ℝ} {o : G} {E : Finset (EdgeOf G)}
    {U : Set ℂ} {f : ℂ → J → Config G n → ℂ}
    (hU : IsOpen U) (hu : 0 < u) (hf : ∀ i p, DifferentiableOn ℂ (fun z => f z i p) U)
    (hl : ∀ z ∈ U, ∀ i, DependsOn (f z i) (T.sites E : Set G))
    (hs : ∀ z ∈ U, ∀ i p, (∀ e ∈ E, ‖T.diff p e‖ < 4 * u) →
      ∀ k (A : Fin k → G → Skew n), ContDiffAt ℝ r (fun v => f z i (rotateSpins A v p)) 0)
    (b : U → J → ℝ) (hb : ∀ z i, 0 ≤ b z i) {B : ℝ} (hB : 0 ≤ B)
    (hbudget : ∀ z : U, ∀ Y : Finset J, ∑ i ∈ Y, b z i ≤ B)
    (hj : ∀ (z : U) i, T.JetLe r u o E (f z i) (b z i))
    (q : Config G n) (hq : ∀ e ∈ E, ‖T.diff q e‖ < 4 * u)
    (m : ℕ) (hm : m ≤ r) (A : Fin m → G → Skew n) :
    let jet := fun (g : Config G n → ℂ) => iteratedFDeriv ℝ m
      (fun v : Fin m → ℝ => g (rotateSpins A v q)) 0 (fun i => Pi.single i 1)
    let output := fun z => jet (fun p => if ∀ e ∈ E, ‖T.diff p e‖ < 4 * u then
      -∑' i, f z i p else 0)
    DifferentiableOn ℂ output U ∧ TendstoLocallyUniformlyOn
      (fun (Y : Finset J) z => -∑ i ∈ Y, jet (f z i)) output atTop U := by
  classical
  dsimp only
  let jet (z : ℂ) (i : J) :=
    iteratedFDeriv ℝ m (fun v : Fin m → ℝ => f z i (rotateSpins A v q)) 0
      (fun i => Pi.single i 1)
  let output (z : ℂ) := iteratedFDeriv ℝ m
    (fun v : Fin m → ℝ => if ∀ e ∈ E, ‖T.diff (rotateSpins A v q) e‖ < 4 * u then
      -∑' i, f z i (rotateSpins A v q) else 0) 0 (fun i => Pi.single i 1)
  change DifferentiableOn ℂ output U ∧
    TendstoLocallyUniformlyOn (fun (Y : Finset J) z => -∑ i ∈ Y, jet z i) output atTop U
  let f' (i : U × J) := f i.1 i.2
  obtain ⟨R, C, hR, hC, hjet⟩ := local_rotation_pullback (f := f')
    (b := fun i => b i.1 i.2) hu (fun i => hb i.1 i.2)
    (fun i => hl i.1 i.1.property i.2) (fun i => hs i.1 i.1.property i.2)
    (fun i => hj i.1 i.2) q hq A
  have hi (i : J) : DifferentiableOn ℂ (fun z => jet z i) U := by
    have h (z : U) : b z i ≤ B := by simpa using hbudget z {i}
    exact holomorphic_iteratedFDeriv hU isOpen_ball
      (fun x _ => hf i (rotateSpins A x q))
      (fun z hz x hx => (hjet (⟨z,hz⟩,i) x hx).smooth)
      (mul_nonneg hC hB)
      (fun z hz x hx k hk => ((hjet (⟨z,hz⟩,i) x hx).norm_le k hk).trans
        (mul_le_mul_of_nonneg_left (h ⟨z,hz⟩) hC))
      m hm 0 (mem_ball_self hR) _
  have hnorm (z : U) (i : J) : ‖jet z i‖ ≤ C * b z i := by
    refine (ContinuousMultilinearMap.unit_le_opNorm _ ?_).trans
      ((hjet (z,i) 0 (mem_ball_self hR)).norm_le m hm)
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro i
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro j
    by_cases he : j = i <;> simp [he]
  have hsum (z : U) : Summable (b z) := summable_of_sum_le (hb z) (hbudget z)
  have hout (z : U) : output z = -∑' i, jet z i := by
    obtain ⟨_, hd, hs⟩ := LogSmooth.series_on_ball (f := fun i v =>
      f z i (rotateSpins A v q)) hR ((hsum z).mul_left C)
      (fun i x hx => (hjet (z,i) x hx).smooth)
      (fun k hk i x hx => (hjet (z,i) x hx).norm_le k hk)
    have he : (fun v : Fin m → ℝ => if ∀ e ∈ E, ‖T.diff (rotateSpins A v q) e‖ < 4 * u then
        -∑' i, f z i (rotateSpins A v q) else 0) =ᶠ[𝓝 0]
        fun v => -∑' i, f z i (rotateSpins A v q) := by
      filter_upwards [LogSmooth.rotate_good hu q hq m A] with v hv
      rw [ite_eq_left hv]
    unfold output
    rw [(he.iteratedFDeriv ℝ m).eq_of_nhds]
    change iteratedFDeriv ℝ m (-(fun v => ∑' i, f z i (rotateSpins A v q))) 0 _ = _
    rw [iteratedFDeriv_neg_apply, hd m hm, neg_apply]
    congr 1
    exact (ContinuousLinearMap.map_tsum
      (ContinuousMultilinearMap.apply ℝ _ ℂ (fun i => Pi.single i 1)) (hs m hm))
  have hfinite (Y : Finset J) : DifferentiableOn ℂ (fun z => -∑ i ∈ Y, jet z i) U :=
    (DifferentiableOn.fun_sum fun i _ => hi i).neg
  have hbound (Y : Finset J) (z : ℂ) (hz : z ∈ U) : ‖-∑ i ∈ Y, jet z i‖ ≤ C * B := by
    rw [norm_neg]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hnorm ⟨z,hz⟩ i).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hbudget ⟨z,hz⟩ Y) hC
  have hpoint (z : ℂ) (hz : z ∈ U) :
      Tendsto (fun Y : Finset J => -∑ i ∈ Y, jet z i) atTop (𝓝 (output z)) := by
    rw [hout ⟨z,hz⟩]
    have hh : Tendsto (fun Y : Finset J => ∑ i ∈ Y, jet z i) atTop
        (𝓝 (∑' i, jet z i)) := (Summable.of_norm_bounded ((hsum ⟨z,hz⟩).mul_left C)
          (hnorm ⟨z,hz⟩)).hasSum
    exact hh.neg
  have hlim := bounded_holomorphic_limit hU hfinite hbound hpoint
  exact ⟨hlim.differentiableOn (Filter.Eventually.of_forall hfinite) hU, hlim⟩

end SigmaModel.HolomorphicJets
