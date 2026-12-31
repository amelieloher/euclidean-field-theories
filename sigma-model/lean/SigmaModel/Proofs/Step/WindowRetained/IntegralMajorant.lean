module

public import SigmaModel.Proofs.Step.WindowRetained.LocalDomination
public import SigmaModel.Proofs.Bg.Gauss.Param.ParamSmooth

/-! Integrate variable pointwise jet majorants on a fixed Gaussian event, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical MeasureTheory Filter Set Metric
open scoped Topology

/-- A fixed-event integral inherits the integrated rotation-jet budget. A common finite
read set yields the local domination required for differentiation under the integral. -/
theorem integral_smoothLe_majorant {Ω G 𝕜 : Type} [MeasurableSpace Ω]
    [AddCommGroup G] [RCLike 𝕜] {n r : ℕ} {T : Periods G} {u : ℝ} {o : G}
    {E : Finset (EdgeOf G)} (S : Finset G) (hS : T.sites E ⊆ S)
    (μ : Measure Ω) (A : Set Ω) (hA : MeasurableSet A) (F : Config G n → Ω → 𝕜)
    (b : Ω → ℝ) (hu : 0 < u) (hb : ∀ z ∈ A, 0 ≤ b z) (hB : IntegrableOn b A μ)
    (hl : ∀ z ∈ A, DependsOn (F · z) (S : Set G))
    (hm : ∀ V, (∀ e ∈ E, ‖T.diff V e‖ < 4 * u) →
      AEStronglyMeasurable (F V) (μ.restrict A))
    (hF : ∀ z ∈ A, T.SmoothLe r u o E (F · z) (b z)) :
    T.SmoothLe r u o E (fun V => ∫ z in A, F V z ∂μ)
      ((r + 1 : ℕ) * ∫ z in A, b z ∂μ) := by
  have hder (V : Config G n) (hV : ∀ e ∈ E, ‖T.diff V e‖ < 4 * u)
      (m : ℕ) (D : Fin m → G → Skew n) :
      let W := fun t z => F (rotateSpins D t V) z
      ContDiffAt ℝ r (fun t => ∫ z in A, W t z ∂μ) 0 ∧
        ∀ j ≤ r, Integrable (fun z => iteratedFDeriv ℝ j (W · z) 0) (μ.restrict A) ∧
          iteratedFDeriv ℝ j (fun t => ∫ z in A, W t z ∂μ) 0 =
            ∫ z in A, iteratedFDeriv ℝ j (W · z) 0 ∂μ := by
    let W := fun t z => F (rotateSpins D t V) z
    obtain ⟨ε, K, hε, hK, hloc⟩ := local_rotation_domination (J := A) S hS
      (fun z : A => fun V => F V z.1) (fun z : A => b z.1) hu
      (fun z => hb z z.property) (fun z => hl z z.property)
      (fun z => hF z z.property) V hV m D
    obtain ⟨δ, hδ, hgood⟩ := Metric.mem_nhds_iff.mp (LogSmooth.rotate_good hu V hV m D)
    let R := min ε δ
    have hR : 0 < R := lt_min hε hδ
    have hε' : ball (0 : Fin m → ℝ) R ⊆ ball 0 ε := ball_subset_ball (min_le_left _ _)
    have hδ' : ball (0 : Fin m → ℝ) R ⊆ ball 0 δ := ball_subset_ball (min_le_right _ _)
    have hd : ∀ᵐ z ∂μ.restrict A, ContDiffOn ℝ r (W · z) (ball 0 R) ∧
        ∀ t ∈ ball 0 R, ∀ j ≤ r, ‖iteratedFDeriv ℝ j (W · z) t‖ ≤ K * b z := by
      filter_upwards [ae_restrict_mem hA] with z hz
      exact ⟨fun t ht => (hloc ⟨z,hz⟩ t (hε' ht)).1.contDiffWithinAt,
        fun t ht => (hloc ⟨z,hz⟩ t (hε' ht)).2⟩
    have hmeas := Bg.IteratedFDerivMeasurable.proof (𝕜 := ℝ) (μ.restrict A) r
      (ball (0 : Fin m → ℝ) R) W isOpen_ball
      (fun t ht => hm (rotateSpins D t V) (hgood (hδ' ht))) (hd.mono fun _ h => h.1)
    have h := Bg.ParametricIntegralJet.proof (𝕜 := ℝ) (μ.restrict A) r
      (ball (0 : Fin m → ℝ) R) W (fun z => K * b z) isOpen_ball
      (hB.const_mul K) hmeas hd
    have h0 := mem_ball_self (x := (0 : Fin m → ℝ)) hR
    exact ⟨h.1.contDiffAt (isOpen_ball.mem_nhds h0), (h.2 0 h0).1⟩
  let N := ∫ z in A, b z ∂μ
  refine ⟨fun V hV m D => (hder V hV m D).1, fun _ => N, by simp [N], ?_⟩
  intro j hj V hV D hD
  obtain ⟨hi, he⟩ := (hder V hV j D).2 j hj
  rw [he]
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Fin j → ℝ) 𝕜
    (fun i => Pi.single i 1)
  change ‖L (∫ z in A, iteratedFDeriv ℝ j (fun t => F (rotateSpins D t V) z) 0 ∂μ)‖ ≤ N
  rw [← L.integral_comp_comm hi]
  have hi' := L.integrable_comp hi
  have hbound : ∀ z ∈ A, ‖L (iteratedFDeriv ℝ j (fun t => F (rotateSpins D t V) z) 0)‖ ≤ b z := by
    intro z hz
    obtain ⟨a, ha, hjets⟩ := (hF z hz).2
    have hpos := Tools.jetLe_coeff_nonneg (r := r) (o := o) (f := fun q => F q z)
      hu.le V hV a hjets
    exact (hjets j hj V hV D hD).trans
      ((Finset.single_le_sum (fun i hi => hpos i (by simpa using hi))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans ha)
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on hi'.norm hB hA hbound)

end SigmaModel.WindowRetained
