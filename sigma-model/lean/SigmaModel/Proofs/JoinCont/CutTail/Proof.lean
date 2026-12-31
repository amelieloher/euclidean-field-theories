module

public import SigmaModel.Statements.JoinCont.LinearCut
public import SigmaModel.Statements.JoinCont.PathAssembly
import SigmaModel.Proofs.JoinCont.CutTail.Field
import SigmaModel.Proofs.JoinCont.InverseBounds.Proof
import SigmaModel.Proofs.Geom.Mobius.Geometry
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # `JoinContCutTail`: uniform cut of the reciprocal tails (P2:L4129–4144, C4)
The contracted field is multiplied by zero in the reciprocal chart away from disks of radius
`Q η` about the preimages. The energy changes only outside the disks of radius `Q η`, where
the reciprocal coordinate and its derivative are small; the excess is `O(Q⁻² + η²)`.
The inverse bounds are `JoinContInverseBounds.proof`. The open inputs, taken as hypotheses,
are the reciprocal density bound, the decay of the reciprocal coordinate and the integral of
the inverse fourth power.
-/

public section

open Set MeasureTheory
open scoped Real

namespace SigmaModel

namespace JoinContCutTail

private theorem sum_one_add_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) {M : ℕ}
    (hM : s.card ≤ M) :
    (∑ i ∈ s, a i) * (1 + ∑ i ∈ s, a i) ≤ (M + 1) * (1 + ∑ i ∈ s, a i ^ 2) := by
  have hn : (s.card : ℝ) ≤ M := by exact_mod_cast hM
  have h2 : 0 ≤ ∑ i ∈ s, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 : ∑ i ∈ s, a i ≤ ((s.card : ℝ) + ∑ i ∈ s, a i ^ 2) / 2 := by
    have : ∑ i ∈ s, a i ≤ ∑ i ∈ s, (1 + a i ^ 2) / 2 :=
      Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (a i - 1)]
    rwa [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_one] at this
  have h3 := sq_sum_le_card_mul_sum_sq (s := s) (f := a)
  have h4 := mul_le_mul_of_nonneg_right hn h2
  have h0 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
  nlinarith

private theorem sq_one_add_sum_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) {M : ℕ}
    (hM : s.card ≤ M) :
    (1 + ∑ i ∈ s, a i) ^ 2 ≤ (M + 1) * (1 + ∑ i ∈ s, a i ^ 2) := by
  have hn : (s.card : ℝ) ≤ M := by exact_mod_cast hM
  have h2 : 0 ≤ ∑ i ∈ s, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 : 2 * ∑ i ∈ s, a i ≤ (s.card : ℝ) + ∑ i ∈ s, a i ^ 2 := by
    have : ∑ i ∈ s, 2 * a i ≤ ∑ i ∈ s, (1 + a i ^ 2) :=
      Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (a i - 1)]
    rwa [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_one] at this
  have h3 := sq_sum_le_card_mul_sum_sq (s := s) (f := a)
  have h4 := mul_le_mul_of_nonneg_right hn h2
  nlinarith

/-- The derivative of the cut reciprocal coordinate away from the roots. -/
private theorem norm_fderiv_cut_le {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) {B : ℝ} (hB : 0 ≤ B)
    (hcut : ∀ s : ℝ, 0 < s → ∀ z x : E2, x ≠ z →
      ‖fderiv ℝ (fun w : E2 => ψ (‖w - z‖ / s)) x‖ ≤ B * ‖x - z‖⁻¹)
    {t s C η : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : 0 < s) (hC : 0 ≤ C) (hη : 0 ≤ η)
    {M : ℕ} {roots : Finset E2} (hM : roots.card ≤ M) {x : E2} (hx : ∀ z ∈ roots, x ≠ z)
    {g : E2 → E2} (hg : DifferentiableAt ℝ g x)
    (h0 : ‖g x‖ ≤ C * η * (1 + ∑ z ∈ roots, ‖x - z‖⁻¹))
    (h1 : ‖fderiv ℝ g x‖ ≤ C * η * (1 + ∑ z ∈ roots, (‖x - z‖ ^ 2)⁻¹)) :
    ‖fderiv ℝ (fun w => (1 - t + t * ∑ z ∈ roots, ψ (‖w - z‖ / s)) • g w) x‖ ≤
      C * ((M + 1) * (1 + B)) * η * (1 + ∑ z ∈ roots, (‖x - z‖ ^ 2)⁻¹) := by
  set m : E2 → ℝ := fun w => ∑ z ∈ roots, ψ (‖w - z‖ / s) with hm
  set S₁ := ∑ z ∈ roots, ‖x - z‖⁻¹ with hS₁
  set S₂ := ∑ z ∈ roots, (‖x - z‖ ^ 2)⁻¹ with hS₂
  have hS₁0 : 0 ≤ S₁ := Finset.sum_nonneg fun z _ => by positivity
  have hS₂0 : 0 ≤ S₂ := Finset.sum_nonneg fun z _ => by positivity
  have hsm : ∀ z ∈ roots, DifferentiableAt ℝ (fun w : E2 => ψ (‖w - z‖ / s)) x :=
    fun z _ => (contDiff_cutoff hψ hs z).differentiable (by norm_num) x
  have hmd : DifferentiableAt ℝ m x := DifferentiableAt.fun_sum hsm
  have hld : DifferentiableAt ℝ (fun w => 1 - t + t * m w) x := (hmd.const_mul t).const_add _
  have hl' : ‖fderiv ℝ (fun w => 1 - t + t * m w) x‖ ≤ B * S₁ := by
    rw [fderiv_const_add, fderiv_const_mul hmd, norm_smul, Real.norm_of_nonneg ht.1]
    refine (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans ?_
    rw [hm, fderiv_fun_sum hsm, hS₁, Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun z hz => hcut s hs z x (hx z hz))
  have hm0 : 0 ≤ m x := Finset.sum_nonneg fun z _ => (hψ.2.1 _).1
  have hmM : m x ≤ M := by
    refine (Finset.sum_le_sum fun z _ => (hψ.2.1 _).2).trans ?_
    rw [Finset.sum_const, nsmul_one]
    exact_mod_cast hM
  have hl : ‖1 - t + t * m x‖ ≤ 1 + M := by
    have h2 := mul_nonneg ht.1 hm0
    have h3 := mul_le_of_le_one_left hm0 ht.2
    rw [Real.norm_of_nonneg (by linarith [ht.2])]
    linarith [ht.1]
  have hsum : S₁ * (1 + S₁) ≤ (M + 1) * (1 + S₂) := by
    have := sum_one_add_le roots (fun z => ‖x - z‖⁻¹) hM
    simpa only [inv_pow] using this
  rw [fderiv_fun_smul hld hg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
  have hCη : 0 ≤ C * η := mul_nonneg hC hη
  calc ‖1 - t + t * m x‖ * ‖fderiv ℝ g x‖ + ‖fderiv ℝ (fun w => 1 - t + t * m w) x‖ * ‖g x‖
      ≤ (1 + M) * (C * η * (1 + S₂)) + B * S₁ * (C * η * (1 + S₁)) := by gcongr
    _ = (1 + M) * (C * η * (1 + S₂)) + B * (C * η) * (S₁ * (1 + S₁)) := by ring
    _ ≤ (1 + M) * (C * η * (1 + S₂)) + B * (C * η) * ((M + 1) * (1 + S₂)) := by gcongr
    _ = C * ((M + 1) * (1 + B)) * η * (1 + S₂) := by ring

/-- The energy of a field outside the disks of radius `s` is small if its density is bounded by
inverse fourth powers of the distances to the centres. -/
private theorem setIntegral_tail_le (h4 : JoinContInversePowerTail.Stmt) {r s K : ℝ}
    (hr : 0 ≤ r) (hs : 0 < s) (hK : 0 ≤ K) {M : ℕ} {roots : Finset E2} (hM : roots.card ≤ M)
    {f f₀ : E2 → ℝ} (hf : IntegrableOn f (Metric.ball 0 r))
    (hf₀ : IntegrableOn f₀ (Metric.ball 0 r)) (hf₀n : ∀ x, 0 ≤ f₀ x)
    (hin : ∀ x ∈ Metric.ball (0 : E2) r, ∀ z ∈ roots, x ∈ Metric.ball z s → f x = f₀ x)
    (hout : ∀ x ∈ Metric.ball (0 : E2) r, (∀ z ∈ roots, s ≤ ‖x - z‖) →
      f x ≤ K * (1 + ∑ z ∈ roots, (‖x - z‖ ^ 4)⁻¹)) :
    (∫ x in Metric.ball 0 r, f x) ≤
      (∫ x in Metric.ball 0 r, f₀ x) + K * (π * r ^ 2 + M * (π / s ^ 2)) := by
  set E : Set E2 := Metric.ball 0 r \ ⋃ z ∈ roots, Metric.ball z s with hE
  have hEm : MeasurableSet E := measurableSet_ball.diff
    (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_ball)
  have hEs : E ⊆ Metric.ball 0 r := sdiff_subset
  have hfar : ∀ z ∈ roots, E ⊆ {x | s ≤ ‖x - z‖} := by
    intro z hz x hx
    change s ≤ ‖x - z‖
    refine not_lt.1 fun h => hx.2 (mem_biUnion hz ?_)
    rwa [Metric.mem_ball, dist_eq_norm]
  have hvolb : volume.real (Metric.ball (0 : E2) r) = π * r ^ 2 := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_pos.le,
      mul_comm]
  have hfin : volume E ≠ ⊤ := measure_ne_top_of_subset hEs measure_ball_lt_top.ne
  have hvol : volume.real E ≤ π * r ^ 2 := by
    rw [← hvolb]
    exact measureReal_mono hEs measure_ball_lt_top.ne
  have hone : IntegrableOn (fun _ : E2 => (1 : ℝ)) E := integrableOn_const hfin
  have hterm : ∀ z ∈ roots, IntegrableOn (fun x : E2 => (‖x - z‖ ^ 4)⁻¹) E :=
    fun z hz => (h4 z s hs).1.mono_set (hfar z hz)
  have hsum : IntegrableOn (fun x : E2 => ∑ z ∈ roots, (‖x - z‖ ^ 4)⁻¹) E :=
    integrable_finsetSum _ hterm
  set G : E2 → ℝ := fun x => K * (1 + ∑ z ∈ roots, (‖x - z‖ ^ 4)⁻¹) with hG
  have hGi : IntegrableOn G E := (hone.add hsum).const_mul K
  have hGle : (∫ x in E, G x) ≤ K * (π * r ^ 2 + M * (π / s ^ 2)) := by
    rw [hG, integral_const_mul, integral_add hone hsum, integral_finsetSum _ hterm,
      setIntegral_const, smul_eq_mul, mul_one]
    refine mul_le_mul_of_nonneg_left (add_le_add hvol ?_) hK
    have h : ∀ z ∈ roots, (∫ x in E, (‖x - z‖ ^ 4)⁻¹) ≤ π / s ^ 2 := by
      intro z hz
      rw [← (h4 z s hs).2]
      exact setIntegral_mono_set (h4 z s hs).1 (ae_of_all _ fun x => by positivity)
        (hfar z hz).eventuallyLE
    refine (Finset.sum_le_sum h).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    gcongr
  have hGn : ∀ x, 0 ≤ G x := fun x =>
    mul_nonneg hK (add_nonneg zero_le_one (Finset.sum_nonneg fun z _ => by positivity))
  have hind : IntegrableOn (E.indicator G) (Metric.ball 0 r) :=
    (hGi.integrable_indicator hEm).integrableOn
  have hle : (∫ x in Metric.ball 0 r, f x) ≤
      ∫ x in Metric.ball 0 r, (f₀ x + E.indicator G x) := by
    refine setIntegral_mono_on hf (hf₀.add hind) measurableSet_ball fun x hx => ?_
    by_cases h : x ∈ E
    · rw [indicator_of_mem h]
      refine (hout x hx fun z hz => hfar z hz h).trans ?_
      exact le_add_of_nonneg_left (hf₀n x)
    · rw [indicator_of_notMem h, add_zero]
      have : x ∈ ⋃ z ∈ roots, Metric.ball z s := by
        by_contra h'
        exact h ⟨hx, h'⟩
      obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 this
      exact (hin x hx z hz hxz).le
  rw [integral_add hf₀ hind, setIntegral_indicator hEm, inter_eq_right.2 hEs] at hle
  linarith

/-- `JoinContCutTail` from the three statements on the reciprocal chart and the tails. -/
theorem proof_of (h2 : JoinContReciprocalDensity.Stmt) (h3 : JoinContTailDecay.Stmt)
    (h4 : JoinContInversePowerTail.Stmt) : JoinContCutTail.Stmt := by
  intro ψ hψ R r hr hrR v hv hcol K hK hreg
  obtain ⟨M, ρ, d₁, C₁, hρ, -, -, hroot⟩ :=
    JoinContInverseBounds.proof R r hr hrR v hv hcol K hK hreg
  obtain ⟨C, hC, htail⟩ := h3 R r hr hrR v hv hcol K hK hreg
  obtain ⟨B, hB, hcut⟩ := fderiv_cutoff_le hψ
  obtain ⟨d, hd, hcol⟩ := hcol
  set A : ℝ := C * ((M + 1) * (1 + B)) with hA
  set L : ℝ := 4 * A ^ 2 * (M + 1) with hL
  have hL0 : 0 ≤ L := by positivity
  refine ⟨M, L * π * (r ^ 2 + M) + 1, by positivity, fun Q hQ => ⟨ρ / (3 * Q), by positivity, ?_⟩⟩
  intro η hη hηle y hy
  obtain ⟨roots, hcard, hmem, hnear, hsep, -⟩ := hroot y hy
  have hQ0 : 0 < Q := by linarith
  set s : ℝ := Q * η with hs
  have hs0 : 0 < s := mul_pos hQ0 hη
  have hsρ : 3 * s ≤ ρ := by
    rw [le_div_iff₀ (by positivity)] at hηle
    rw [hs]; linarith
  have h3Q : 3 * Q * η = 3 * s := by rw [hs, mul_assoc]
  have hdisk : JoinContRootDisks v r y η Q roots := by
    refine ⟨hmem, fun z hz => ?_, fun z hz z' hz' hne => ?_⟩
    · rw [h3Q]
      exact (Metric.closedBall_subset_closedBall (by linarith)).trans (hnear z hz).1
    · rw [h3Q]
      exact Metric.closedBall_disjoint_closedBall (by linarith [hsep z hz z' hz' hne])
  set q : E2 → Amb 3 := fun x => halfSpaceMobius y η (v x) with hq
  set m : E2 → ℝ := fun x => joinCutMultiplier ψ Q η roots x with hm
  set p : ℝ → JoinContField := joinCutInterior ψ v r y η Q roots with hp
  -- the multiplier is one near each root
  have hm1 : ∀ z ∈ roots, ∀ x, ‖x - z‖ < s → m x = 1 := by
    intro z hz x hx
    have h1z : ψ (‖x - z‖ / s) = 1 := hψ.2.2.1 _ ((div_le_one hs0).2 hx.le)
    refine (Finset.sum_eq_single z (fun w hw hwz => ?_) (fun h => absurd hz h)).trans h1z
    refine hψ.2.2.2 _ ((le_div_iff₀ hs0).2 ?_)
    have h5 := hsep z hz w hw (Ne.symm hwz)
    have h6 := dist_triangle z x w
    rw [dist_comm z x, dist_eq_norm x z, dist_eq_norm x w] at h6
    linarith
  have hsph : ∀ x ∈ joinContRegion R, ‖v x‖ = 1 := hv.2
  have hreg' : ∀ x ∈ Metric.ball (0 : E2) r, x ∈ joinContRegion R := fun x hx =>
    Metric.ball_subset_ball (by linarith) hx
  have hgeo := (HalfSpaceMobiusGeometry.proof y η hη).2
  have hqn : ∀ x ∈ joinContRegion R, ‖q x‖ = 1 := fun x hx =>
    (hgeo ⟨v x, by simpa using hsph x hx⟩).2.1
  have hqs : ∀ x ∈ joinContRegion R, ContDiffAt ℝ 2 q x := fun x hx =>
    contDiffAt_mobius contDiffAt_const
      (hv.1.contDiffAt (Metric.isOpen_ball.mem_nhds hx))
      (hgeo ⟨v x, by simpa using hsph x hx⟩).1.ne'
  have htl := htail y hy roots hmem η hη
  -- positivity of the denominators on the whole path
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Metric.ball (0 : E2) r,
      0 < halfSpaceMobiusDenom 0 (1 - t + t * m x) (q x) := by
    intro t _ x hx
    refine denom_zero_pos (hqn x (hreg' x hx)) ?_
    by_cases hxr : x ∈ roots
    · right
      rw [hm1 x hxr x (by simpa using hs0)]
      simp
    · exact Or.inl (htl x hx hxr).1
  have hms : ContDiff ℝ 2 m := ContDiff.sum fun z _ => contDiff_cutoff hψ hs0 z
  have hpin : ∀ t, ∀ x : E2, ‖x‖ < r → p t x = halfSpaceMobius 0 (1 - t + t * m x) (q x) :=
    fun t x hx => ite_eq_left hx
  have hpfar : ∀ t, ∀ x : E2, r - d < ‖x‖ → p t x = v x := by
    intro t x hx
    by_cases h : ‖x‖ < r
    · have hn : v x = joinNorth :=
        hcol x (abs_lt.2 ⟨by linarith, by linarith⟩)
      rw [hpin t x h, hq]
      simp only [hn, mobius_north]
    · exact ite_eq_right h
  have hp0 : p 0 = joinMobiusInterior v r (y, η) := by
    funext x
    simp only [hp, joinCutInterior, joinMobiusInterior, sub_zero, zero_mul, add_zero,
      mobius_zero_one]
  -- regularity of the path
  have hat : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ joinContRegion R,
      ContDiffAt ℝ 2 (fun tx : ℝ × E2 => p tx.1 tx.2) (t, x) := by
    intro t ht x hx
    by_cases h : r - d < ‖x‖
    · have hvx : ContDiffAt ℝ 2 (fun tx : ℝ × E2 => v tx.2) (t, x) :=
        (hv.1.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).comp (t, x) contDiffAt_snd
      refine hvx.congr_of_eventuallyEq ?_
      have ho : IsOpen {tx : ℝ × E2 | r - d < ‖tx.2‖} :=
        isOpen_lt continuous_const (continuous_norm.comp continuous_snd)
      filter_upwards [ho.mem_nhds h] with tx htx using hpfar tx.1 tx.2 htx
    · have hxr : ‖x‖ < r := by linarith [not_lt.1 h]
      have hxb : x ∈ Metric.ball (0 : E2) r := by simpa using hxr
      have hl : ContDiffAt ℝ 2 (fun tx : ℝ × E2 => 1 - tx.1 + tx.1 * m tx.2) (t, x) :=
        (contDiffAt_const.sub contDiffAt_fst).add
          (contDiffAt_fst.mul (hms.contDiffAt.comp (t, x) contDiffAt_snd))
      have hqt : ContDiffAt ℝ 2 (fun tx : ℝ × E2 => q tx.2) (t, x) :=
        ContDiffAt.comp (g := q) (f := Prod.snd) (t, x) (hqs x hx) contDiffAt_snd
      have hG := contDiffAt_mobius (y := 0) (w := fun tx : ℝ × E2 => q tx.2) hl hqt
        (hpos t ht x hxb).ne'
      refine hG.congr_of_eventuallyEq ?_
      have ho : IsOpen {tx : ℝ × E2 | ‖tx.2‖ < r} :=
        isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
      filter_upwards [ho.mem_nhds hxr] with tx htx using hpin tx.1 tx.2 htx
  have hunit : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ joinContRegion R, ‖p t x‖ = 1 := by
    intro t ht x hx
    by_cases h : ‖x‖ < r
    · rw [hpin t x h]
      exact norm_mobius_zero (hqn x hx) (hpos t ht x (by simpa using h))
    · rw [show p t x = v x from ite_eq_right h]
      exact hsph x hx
  have hregp : ∀ t ∈ Icc (0 : ℝ) 1, JoinContRegular R (p t) := fun t ht =>
    ⟨fun x hx => ((hat t ht x hx).comp (f := fun z : E2 => (t, z)) x
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt, hunit t ht⟩
  have hout : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (p t) (p 0) (Metric.ball 0 r)ᶜ := by
    intro t _ x hx
    have h : ¬ ‖x‖ < r := by simpa using hx
    rw [show p t x = v x from ite_eq_right h, show p 0 x = v x from ite_eq_right h]
  -- the energy
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hE : ∀ t ∈ Icc (0 : ℝ) 1, joinContEnergy (p t) (joinContDisk R) ≤
      joinContEnergy (p 0) (joinContDisk R) +
        (L * π * (r ^ 2 + M) + 1) * (1 / Q ^ 2 + η ^ 2) := by
    intro t ht
    have hsplit := joinCont_energy_split (hregp 0 h0mem) (hregp t ht) measurableSet_ball
      (joinCont_ball_frontier r) (hout t ht) (T := joinContDisk R) measurableSet_closedBall
      (Metric.closedBall_subset_closedBall (by linarith))
    have hcap : joinContDisk R ∩ Metric.ball 0 r = Metric.ball 0 r :=
      inter_eq_right.2 (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall hrR.le))
    rw [hcap] at hsplit
    have hint : ∀ u ∈ Icc (0 : ℝ) 1,
        IntegrableOn (insertionEnergyDensity (p u)) (Metric.ball 0 r) := fun u hu =>
      joinCont_density_int (ρ := r) (by linarith) (hregp u hu) Metric.ball_subset_closedBall
    have htl' := setIntegral_tail_le h4 (r := r) (s := s) (K := L * η ^ 2) hr.le hs0
      (by positivity) hcard (hint t ht) (hint 0 h0mem) (joinCont_density_nonneg (p 0))
      (by
        intro x hx z hz hxz
        have hU : IsOpen (Metric.ball (0 : E2) r ∩ Metric.ball z s) :=
          Metric.isOpen_ball.inter Metric.isOpen_ball
        refine joinCont_density_congr hU (fun w hw => ?_) ⟨hx, hxz⟩
        have hwr : ‖w‖ < r := by simpa using hw.1
        have h1w : m w = 1 := hm1 z hz w (by simpa [dist_eq_norm] using hw.2)
        rw [hpin t w hwr, hpin 0 w hwr, h1w]
        congr 1; ring)
      (by
        intro x hx hfar
        have hxr : x ∉ roots := fun h => by
          have := hfar x h
          rw [sub_self, norm_zero] at this
          linarith
        obtain ⟨hq2, hrec, hrecd⟩ := htl x hx hxr
        have hx' := hreg' x hx
        have hqd : DifferentiableAt ℝ q x := (hqs x hx').differentiableAt (by norm_num)
        have hld : DifferentiableAt ℝ (fun w => 1 - t + t * m w) x :=
          (((hms.differentiable (by norm_num) x).const_mul t).const_add _)
        have hgd : DifferentiableAt ℝ (fun w => joinReciprocal (q w)) x := by
          have hc : ∀ i, DifferentiableAt ℝ (fun w => q w i) x := fun i =>
            (differentiableAt_euclidean.1 hqd) i
          have hvec : DifferentiableAt ℝ
              (fun w => (WithLp.toLp 2 ![q w 0, -q w 1] : E2)) x := by
            rw [differentiableAt_euclidean]
            intro i
            fin_cases i
            · exact hc 0
            · exact (hc 1).neg
          exact (((hc 2).const_add 1).inv hq2.ne').smul hvec
        have hunitq : ∀ᶠ w in nhds x, ‖q w‖ = 1 := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hx'] with w hw using hqn w hw
        have hden := h2 q (fun w => 1 - t + t * m w) x hqd hld hunitq hq2
        have hcongr : insertionEnergyDensity (p t) x = insertionEnergyDensity
            (fun w => halfSpaceMobius 0 (1 - t + t * m w) (q w)) x :=
          joinCont_density_congr Metric.isOpen_ball
            (fun w hw => hpin t w (by simpa using hw)) hx
        have hD := norm_fderiv_cut_le hψ hB hcut ht hs0 hC.le hη.le hcard
          (fun z hz h => hxr (by rw [h]; exact hz)) hgd hrec hrecd
        rw [← hA] at hD
        have hsq := sq_one_add_sum_le roots (fun z => (‖x - z‖ ^ 2)⁻¹) hcard
        have h4p : ∑ z ∈ roots, ((‖x - z‖ ^ 2)⁻¹) ^ 2 = ∑ z ∈ roots, (‖x - z‖ ^ 4)⁻¹ :=
          Finset.sum_congr rfl fun z _ => by rw [inv_pow, ← pow_mul]
        rw [h4p] at hsq
        rw [hcongr]
        refine hden.trans ?_
        refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hD 2)
          (by norm_num)).trans ?_
        have := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 4 * A ^ 2 * η ^ 2 by positivity)
        calc 4 * (A * η * (1 + ∑ z ∈ roots, (‖x - z‖ ^ 2)⁻¹)) ^ 2
            = 4 * A ^ 2 * η ^ 2 * (1 + ∑ z ∈ roots, (‖x - z‖ ^ 2)⁻¹) ^ 2 := by ring
          _ ≤ _ := this
          _ = L * η ^ 2 * (1 + ∑ z ∈ roots, (‖x - z‖ ^ 4)⁻¹) := by rw [hL]; ring)
    have hfinal : L * η ^ 2 * (π * r ^ 2 + M * (π / s ^ 2)) ≤
        (L * π * (r ^ 2 + M) + 1) * (1 / Q ^ 2 + η ^ 2) := by
      have he : L * η ^ 2 * (π * r ^ 2 + M * (π / s ^ 2)) =
          L * π * (r ^ 2 * η ^ 2 + M * (1 / Q ^ 2)) := by
        rw [hs]
        field_simp
      have hle : r ^ 2 * η ^ 2 + M * (1 / Q ^ 2) ≤ (r ^ 2 + M) * (1 / Q ^ 2 + η ^ 2) := by
        have h5 : 0 ≤ r ^ 2 * (1 / Q ^ 2) := by positivity
        have h6 : 0 ≤ (M : ℝ) * η ^ 2 := by positivity
        linarith
      have h7 : 0 ≤ 1 / Q ^ 2 + η ^ 2 := by positivity
      have h8 := mul_le_mul_of_nonneg_left hle (show 0 ≤ L * π by positivity)
      rw [he]
      linarith
    unfold joinContEnergy at hsplit ⊢
    linarith
  have hH := homotopy_of_contDiffAt (S := Metric.ball 0 r) (ρ := r) hat hunit (by linarith)
    (fun a _ b _ x hx => by
      rw [hpfar a x (by linarith), hpfar b x (by linarith)]) hout hE
  rw [hp0] at hH
  exact ⟨roots, hcard, hdisk, hpos, hH⟩

end JoinContCutTail
end SigmaModel
