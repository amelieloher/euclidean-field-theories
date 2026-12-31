module

public import SigmaModel.Statements.JoinCont.Escape
import SigmaModel.Proofs.JoinCont.HalfSpaceEscape.LipschitzPath

/-! # `JoinContHalfSpaceEscape` (C3, P2:L4094–4127)

Escape from `(0,1)` to a compact set of chart values avoiding the closed null set `Z`, along a
Lipschitz path on which `U` stays below `U (0,1) + α`.

The function `m h - U`, with `m = U (0,1) + α / 2` and `h` the Poisson test, is harmonic. The
maximum principle on the component of `(0,1)` of the sublevel set `{U < U (0,1) + α}`, truncated
by a hemisphere and the height `η`, forces an exit through the bottom near the support of the
test. A polygonal path reaches that point.

The three inputs (Poisson test, Poisson decay, maximum principle) are taken as statements.
-/

public section

open MeasureTheory Set Metric
open scoped Topology

namespace SigmaModel

namespace JoinContHalfSpaceEscape

private theorem isOpen_halfSpace : IsOpen joinHalfSpace :=
  isOpen_lt continuous_const continuous_snd

/-- Harmonic functions on the half-space form a vector space: the combination used here. -/
private theorem harmonic_const_mul_sub {h U : E2 × ℝ → ℝ} (hh : JoinHalfSpaceHarmonic h)
    (hU : JoinHalfSpaceHarmonic U) (c : ℝ) :
    JoinHalfSpaceHarmonic (fun p => c * h p - U p) := by
  have he : (fun p => c * h p - U p) = c • h - U := by
    funext p
    simp
  rw [he]
  refine ⟨(hh.1.const_smul c).sub hU.1, fun p hp => ?_⟩
  have hh2 : ContDiffAt ℝ 2 h p := hh.1.contDiffAt (isOpen_halfSpace.mem_nhds hp)
  have hU2 : ContDiffAt ℝ 2 U p := hU.1.contDiffAt (isOpen_halfSpace.mem_nhds hp)
  have h2 : iteratedFDeriv ℝ 2 (c • h - U) p =
      c • iteratedFDeriv ℝ 2 h p - iteratedFDeriv ℝ 2 U p := by
    have hch : ContDiffAt ℝ 2 (c • h) p := hh2.const_smul c
    rw [iteratedFDeriv_sub_apply hch hU2, iteratedFDeriv_const_smul_apply hh2]
  have h1 : fderiv ℝ (c • h - U) p = c • fderiv ℝ h p - fderiv ℝ U p := by
    have hhd : DifferentiableAt ℝ h p := hh2.differentiableAt (by norm_num)
    have hUd : DifferentiableAt ℝ U p := hU2.differentiableAt (by norm_num)
    rw [fderiv_sub (hhd.const_smul c) hUd, fderiv_const_smul hhd]
  have e1 := hh.2 p hp
  have e2 := hU.2 p hp
  simp only [joinHyperbolicLaplace, Fin.sum_univ_two] at e1 e2 ⊢
  rw [h2, h1]
  simp only [sub_apply, smul_apply, smul_eq_mul]
  linear_combination c * e1 - e2

private theorem continuous_radius : Continuous fun p : E2 × ℝ => ‖p.1‖ ^ 2 + p.2 ^ 2 :=
  (continuous_fst.norm.pow 2).add (continuous_snd.pow 2)

/-- The exit point: on the truncated component the maximum of `m h - U` is found at the
bottom, near the support of the test. -/
private theorem exit_point (hmax : JoinContHalfSpaceMaximum.Stmt) {U h : E2 × ℝ → ℝ}
    (hU : JoinHalfSpaceHarmonic U) (hh : JoinHalfSpaceHarmonic h)
    (hU0 : ∀ p ∈ joinHalfSpace, 0 ≤ U p) (h1 : ∀ p ∈ joinHalfSpace, h p ≤ 1)
    {α : ℝ} (hα : 0 < α) {R η : ℝ} (hR : 1 < R) (hη : 0 < η) (hη1 : η < 1)
    (hstart : 1 - α / (8 * (U (0, 1) + α / 2)) ≤ h (0, 1))
    (hfar : ∀ p ∈ joinHalfSpace, R ≤ ‖p.1‖ ^ 2 + p.2 ^ 2 →
      h p ≤ α / (8 * (U (0, 1) + α / 2))) :
    ∃ q : E2 × ℝ, q.2 = η ∧ U q ≤ U (0, 1) + α / 2 ∧
      α / (8 * (U (0, 1) + α / 2)) < h q ∧
      q ∈ closure (connectedComponentIn
        ({p | η < p.2 ∧ ‖p.1‖ ^ 2 + p.2 ^ 2 < R} ∩
          (joinHalfSpace ∩ U ⁻¹' Iio (U (0, 1) + α))) (0, 1)) := by
  set m := U (0, 1) + α / 2 with hm
  set δ := α / (8 * m) with hδ
  set Ω : Set (E2 × ℝ) := {p | η < p.2 ∧ ‖p.1‖ ^ 2 + p.2 ^ 2 < R} with hΩdef
  set W := Ω ∩ (joinHalfSpace ∩ U ⁻¹' Iio (U (0, 1) + α)) with hWdef
  set O := connectedComponentIn W (0, 1) with hOdef
  have h01 : ((0, 1) : E2 × ℝ) ∈ joinHalfSpace := by
    change (0 : ℝ) < 1
    exact one_pos
  have hm0 : 0 < m := by have := hU0 _ h01; positivity
  have hmδ : m * δ = α / 8 := by
    rw [hδ]
    field_simp
  have hΩ : IsOpen Ω :=
    (isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_radius continuous_const)
  have hWo : IsOpen W :=
    hΩ.inter (hU.1.continuousOn.isOpen_inter_preimage isOpen_halfSpace isOpen_Iio)
  have h0W : ((0, 1) : E2 × ℝ) ∈ W := by
    refine ⟨⟨hη1, ?_⟩, h01, ?_⟩
    · simpa using hR
    · change U (0, 1) < U (0, 1) + α
      linarith
  have hOo : IsOpen O := hWo.connectedComponentIn
  have hOW : O ⊆ W := connectedComponentIn_subset _ _
  have hcl : closure O ⊆ {p | η ≤ p.2 ∧ ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ R} := by
    refine closure_minimal (fun p hp => ?_) ?_
    · exact ⟨(hOW hp).1.1.le, (hOW hp).1.2.le⟩
    · exact (isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_radius continuous_const)
  have hcpt : IsCompact (closure O) := by
    refine ((isCompact_closedBall (0 : E2) (R + 1)).prod
      (isCompact_Icc (a := η) (b := R + 1))).of_isClosed_subset isClosed_closure ?_
    intro p hp
    obtain ⟨hp1, hp2⟩ := hcl hp
    refine ⟨?_, hp1, ?_⟩
    · rw [mem_closedBall_zero_iff]
      nlinarith [norm_nonneg p.1, sq_nonneg p.2, sq_nonneg (‖p.1‖ - 1)]
    · nlinarith [sq_nonneg ‖p.1‖, sq_nonneg (p.2 - 1)]
  have hclH : closure O ⊆ joinHalfSpace := fun p hp => hη.trans_le (hcl hp).1
  obtain ⟨q, hq, hle⟩ := hmax (fun p => m * h p - U p) O
    (harmonic_const_mul_sub hh hU m) hOo hcpt hclH (0, 1) (mem_connectedComponentIn h0W)
  rw [hOo.frontier_eq] at hq
  obtain ⟨hqc, hqO⟩ := hq
  have hqH := hclH hqc
  have hstartV : 3 * α / 8 ≤ m * h q - U q := by
    refine le_trans ?_ hle
    have := mul_le_mul_of_nonneg_left hstart hm0.le
    rw [mul_sub, mul_one, hmδ] at this
    linarith
  have hmh : m * h q ≤ m := mul_le_of_le_one_right hm0.le (h1 q hqH)
  have hlow : U q ≤ m := by linarith
  have hUq : U q < U (0, 1) + α := by linarith
  have hR2 : ‖q.1‖ ^ 2 + q.2 ^ 2 < R := by
    refine lt_of_le_of_ne (hcl hqc).2 fun heq => ?_
    have := mul_le_mul_of_nonneg_left (hfar q hqH heq.ge) hm0.le
    rw [hmδ] at this
    linarith [hU0 q hqH]
  have hq2 : q.2 = η := by
    refine le_antisymm (le_of_not_gt fun hlt => hqO ?_) (hcl hqc).1
    have hqW : q ∈ W := ⟨⟨hlt, hR2⟩, hqH, hUq⟩
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hqc _ hWo.connectedComponentIn
      (mem_connectedComponentIn hqW)
    have e : O = connectedComponentIn W q :=
      (connectedComponentIn_eq hz2).trans (connectedComponentIn_eq hz1).symm
    rw [e]
    exact mem_connectedComponentIn hqW
  refine ⟨q, hq2, hlow, ?_, hqc⟩
  refine lt_of_mul_lt_mul_left ?_ hm0.le
  rw [hmδ]
  linarith [hU0 q hqH]

/-- **`JoinContHalfSpaceEscape`**, from the Poisson test, the Poisson decay and the maximum
principle (P2:L4094–4127). -/
theorem proof_of (htest : JoinContPoissonTest.Stmt) (hdecay : JoinContPoissonDecay.Stmt)
    (hmax : JoinContHalfSpaceMaximum.Stmt) : JoinContHalfSpaceEscape.Stmt := by
  intro U Z hU hU0 hZc hZ α hα
  have h01 : ((0, 1) : E2 × ℝ) ∈ joinHalfSpace := by
    change (0 : ℝ) < 1
    exact one_pos
  set m := U (0, 1) + α / 2 with hm
  have hm0 : 0 < m := by have := hU0 _ h01; positivity
  set δ := α / (8 * m) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨ψ, hψs, hψc, hψZ, hψI, hh, hstart, hhI⟩ := htest Z hZc hZ δ hδ0
  obtain ⟨d, hd, hdZ⟩ := IsCompact.exists_cthickening_subset_open hψc hZc.isOpen_compl hψZ
  obtain ⟨⟨R₁, hR₁, hfar⟩, hlow⟩ := hdecay ψ hψs.continuous hψc hψI δ hδ0
  obtain ⟨η₂, hη₂, hbot⟩ := hlow d hd
  refine ⟨cthickening d (tsupport ψ), min η₂ (1 / 2), hψc.cthickening, hdZ,
    lt_min hη₂ (by norm_num), (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  intro η hη hηle
  have hη1 : η < 1 := (hηle.trans (min_le_right _ _)).trans_lt (by norm_num)
  have hR : 1 < max R₁ 2 := lt_of_lt_of_le one_lt_two (le_max_right _ _)
  obtain ⟨q, hq2, hUq, hhq, hqc⟩ := exit_point hmax hU hh hU0
    (fun p hp => (hhI p hp).2) hα hR hη hη1 hstart
    (fun p hp h => hfar p hp ((le_max_left _ _).trans h))
  have hqH : q ∈ joinHalfSpace := by
    change 0 < q.2
    rw [hq2]
    exact hη
  have hqK : q.1 ∈ cthickening d (tsupport ψ) := by
    by_contra hcon
    refine hhq.not_ge (hbot q hqH (hq2.le.trans (hηle.trans (min_le_left _ _))) ?_)
    intro y hy
    refine le_of_not_gt fun hlt => hcon ?_
    exact mem_cthickening_of_dist_le _ y _ _ hy (by rw [dist_eq_norm]; exact hlt.le)
  -- the sublevel set on the whole half-space, and the component extended by a ball at `q`
  set W' := joinHalfSpace ∩ U ⁻¹' Iio (U (0, 1) + α) with hW'
  have hW'o : IsOpen W' :=
    hU.1.continuousOn.isOpen_inter_preimage isOpen_halfSpace isOpen_Iio
  have hqW' : q ∈ W' := ⟨hqH, by change U q < U (0, 1) + α; linarith⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hW'o q hqW'
  set W := {p : E2 × ℝ | η < p.2 ∧ ‖p.1‖ ^ 2 + p.2 ^ 2 < max R₁ 2} ∩ W' with hW
  have hWo : IsOpen W :=
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_radius continuous_const)).inter hW'o
  have h0W : ((0, 1) : E2 × ℝ) ∈ W := by
    refine ⟨⟨hη1, by simp [hR]⟩, h01, ?_⟩
    change U (0, 1) < U (0, 1) + α
    linarith
  set S := connectedComponentIn W (0, 1) ∪ ball q ρ with hS
  have hSo : IsOpen S := hWo.connectedComponentIn.union isOpen_ball
  have hSc : IsPreconnected S := by
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hqc _ isOpen_ball (mem_ball_self hρ)
    exact isPreconnected_connectedComponentIn.union z hz2 hz1
      (convex_ball q ρ).isPreconnected
  have hSW : S ⊆ W' :=
    union_subset ((connectedComponentIn_subset _ _).trans inter_subset_right) hball
  obtain ⟨p, L, hL, hp0, hp1, hpS, hp⟩ :=
    exists_lipschitz_path_of_isOpen_isPreconnected hSo hSc
      (Or.inl (mem_connectedComponentIn h0W)) (Or.inr (mem_ball_self hρ))
  have hqeq : (q.1, η) = q := Prod.ext rfl hq2.symm
  refine ⟨q.1, p, L, hqK, hL, hp0, ?_, fun t ht => hSW (hpS t ht), hp, ?_⟩
  · rw [hp1, hqeq]
  · rw [hqeq]
    exact hUq

end JoinContHalfSpaceEscape

end SigmaModel
