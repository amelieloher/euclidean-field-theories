module

public import YMFlow.M2.Proofs.LiftAll.Waves
public import YMFlow.M2.Proofs.LiftAll.Grad
public import YMFlow.M2.Statements.Linear
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import YMFlow.Lib.Taylor.Taylor12

/-!
# LiftAll: the body of l.lift passes to the limit `m → ∞`

`body_lim`: if `J_{m,j} → J_∞^j` entrywise, and the right sides `F_m` of (e.longlift) are bounded on
`[-π,π]⁴ \ {0}` uniformly in `m` and converge there to the right side `F_∞` for `K_∞`, then the body of
l.lift for `K_m, K_{m+j}, J_{m,j}` (all `m`) gives the body for `K_∞, K_∞, J_∞^j`, with the same
constants: `A_∞` is the Fourier coefficient field of `F_∞`, the limit of the `A_m` (dominated
convergence); (ii), (iii) and the orthogonality are limits; `J_∞^j B - A_∞` is a pointwise limit of
gradients; `A_∞ ∈ ℓ²` by Bessel's inequality.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.LiftAll

open YMFlow MeasureTheory Filter Topology

private theorem act_fin (J : Kern) (B : Link ℤ →₀ ℝ) (e : Link ℤ) :
    J.act ⇑B e = ∑ f ∈ B.support, J e f * B f := by
  unfold Kern.act
  rw [tsum_eq_sum (s := B.support)]
  · simp [smul_eq_mul]
  · intro f hf; simp [Finsupp.notMem_support_iff.1 hf]

private theorem l2inner_fin (X : Field ℤ ℝ) (g : Link ℤ →₀ ℝ) :
    l2inner X ⇑g = ∑ e ∈ g.support, X e * g e := by
  unfold l2inner
  refine tsum_eq_sum fun e he => ?_
  simp [Finsupp.notMem_support_iff.1 he]

private theorem coeff_tendsto {F : ℕ → (Dir → ℝ) → Dir → ℂ} {F' : (Dir → ℝ) → Dir → ℂ} {M : ℝ}
    (hmeas : ∀ m i, AEStronglyMeasurable (fun k => F m k i) (volume.restrict kbox))
    (hdom : ∀ m, ∀ᵐ k ∂(volume.restrict kbox), ∀ i, ‖F m k i‖ ≤ M)
    (hlim : ∀ᵐ k ∂(volume.restrict kbox), Tendsto (fun m => F m k) atTop (𝓝 (F' k)))
    (e : Link ℤ) :
    Tendsto (fun m => ((2 * Real.pi) ^ 4)⁻¹ * (∫ k in kbox, ewave k e.1 * F m k e.2).re) atTop
      (𝓝 (((2 * Real.pi) ^ 4)⁻¹ * (∫ k in kbox, ewave k e.1 * F' k e.2).re)) := by
  haveI : IsFiniteMeasure (volume.restrict kbox) := isFiniteMeasure_restrict.2 Lib.Taylor.volume_kbox_lt_top.ne
  have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict kbox)
    (F := fun m k => ewave k e.1 * F m k e.2) (f := fun k => ewave k e.1 * F' k e.2) (fun _ => M)
    (fun m => (continuous_ewave e.1).aestronglyMeasurable.mul (hmeas m e.2)) (integrable_const M)
    (fun m => (hdom m).mono fun k hk => by rw [norm_mul, norm_ewave, one_mul]; exact hk e.2)
    (hlim.mono fun k hk => tendsto_const_nhds.mul (((continuous_apply e.2).tendsto _).comp hk))
  exact ((Complex.continuous_re.tendsto _).comp h).const_mul _

private theorem ae_box : ∀ᵐ k ∂(volume.restrict kbox), k ∈ kbox ∧ k ≠ 0 := by
  have h1 : ∀ᵐ k ∂(volume.restrict kbox), k ∈ kbox :=
    ae_restrict_mem (by unfold kbox; exact measurableSet_Icc)
  have h2 : ∀ᵐ k ∂(volume.restrict kbox), k ≠ 0 :=
    ae_restrict_of_ae ((measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : Dir → ℝ))).mono
      fun k hk h => hk (Set.mem_singleton_iff.2 h))
  exact h1.and h2

/-- **The body of l.lift in the limit `m → ∞`.** -/
theorem body_lim (p : BlockParams) {c C : ℝ} (Kinf : Kern) (j : ℕ)
    (hL : ∀ m, M2.LiftAll.BodyOf p c C (Kseq p m) (Kseq p (m + j)) (Jmulti p m j) j)
    (hJ : ∀ e f, Tendsto (fun m => Jmulti p m j e f) atTop (𝓝 (Jinfj p Kinf j e f)))
    (hF : ∀ B : Link ℤ →₀ ℝ, ∃ M, ∀ m, ∀ k ∈ kbox, k ≠ 0 → ∀ i,
      ‖M2.LiftAll.longliftOf p (Kseq p m) (Kseq p (m + j)) j (⇑B) k i‖ ≤ M)
    (hT : ∀ B : Link ℤ →₀ ℝ, ∀ k ∈ kbox, k ≠ 0 →
      Tendsto (fun m => M2.LiftAll.longliftOf p (Kseq p m) (Kseq p (m + j)) j (⇑B) k) atTop
        (𝓝 (M2.LiftAll.longliftOf p Kinf Kinf j (⇑B) k))) :
    M2.LiftAll.BodyOf p c C Kinf Kinf (Jinfj p Kinf j) j := by
  refine ⟨fun B => ?_, fun e f => le_of_tendsto' (hJ e f).abs fun m => (hL m).2 e f⟩
  obtain ⟨M, hM⟩ := hF B
  choose A ψ hA using fun m => (hL m).1 B
  set F := fun m => M2.LiftAll.longliftOf p (Kseq p m) (Kseq p (m + j)) j (⇑B) with hFdef
  set F' := M2.LiftAll.longliftOf p Kinf Kinf j (⇑B) with hF'def
  have hmeas : ∀ m i, AEStronglyMeasurable (fun k => F m k i) (volume.restrict kbox) :=
    fun m i => ((hA m).2.2.2.1 i).aestronglyMeasurable
  have hdom : ∀ m, ∀ᵐ k ∂(volume.restrict kbox), ∀ i, ‖F m k i‖ ≤ M :=
    fun m => ae_box.mono fun k hk i => hM m k hk.1 hk.2 i
  have hlim : ∀ᵐ k ∂(volume.restrict kbox), Tendsto (fun m => F m k) atTop (𝓝 (F' k)) :=
    ae_box.mono fun k hk => hT B k hk.1 hk.2
  have hlimi : ∀ i, ∀ᵐ k ∂(volume.restrict kbox), Tendsto (fun m => F m k i) atTop (𝓝 (F' k i)) :=
    fun i => hlim.mono fun k hk => ((continuous_apply i).tendsto _).comp hk
  have hmeas' : ∀ i, AEStronglyMeasurable (fun k => F' k i) (volume.restrict kbox) :=
    fun i => aestronglyMeasurable_of_tendsto_ae atTop (fun m => hmeas m i) (hlimi i)
  have hdom' : ∀ i, ∀ᵐ k ∂(volume.restrict kbox), ‖F' k i‖ ≤ M := fun i =>
    ((ae_all_iff.2 hdom).and (hlimi i)).mono fun k hk =>
      le_of_tendsto' ((continuous_norm.tendsto _).comp hk.2) fun m => hk.1 m i
  set A' : Field ℤ ℝ := fun e => ((2 * Real.pi) ^ 4)⁻¹ * (∫ k in kbox, ewave k e.1 * F' k e.2).re
    with hA'def
  have hAc : ∀ e, Tendsto (fun m => A m e) atTop (𝓝 (A' e)) := fun e =>
    (coeff_tendsto hmeas hdom hlim e).congr fun m => ((hA m).2.2.2.2.1 e).symm
  have hact : ∀ e, Tendsto (fun m => (Jmulti p m j).act ⇑B e) atTop
      (𝓝 ((Jinfj p Kinf j).act ⇑B e)) := fun e => by
    simp only [act_fin]
    exact tendsto_finsetSum _ fun f _ => (hJ e f).mul_const _
  have hgr : ∀ e, Tendsto (fun m => grad (ψ m) e) atTop
      (𝓝 (((Jinfj p Kinf j).act ⇑B - A') e)) := fun e => by
    refine ((hact e).sub (hAc e)).congr fun m => ?_
    have := congrFun (hA m).2.2.1 e
    simp only [Pi.add_apply] at this
    linarith
  obtain ⟨φ, hφ⟩ := grad_of_tendsto hgr
  refine ⟨A', φ, memL2_of_bounded hmeas' hdom', fun φ' => ?_, ?_, fun i => ?_, fun e => rfl,
    fun e => ?_, fun x i i' => ?_⟩
  · rw [l2inner_fin]
    have h := tendsto_finsetSum (gradFin φ').support fun e _ => (hAc e).mul_const (gradFin φ' e)
    have h0 : ∀ m, ∑ e ∈ (gradFin φ').support, A m e * gradFin φ' e = 0 := fun m => by
      rw [← l2inner_fin]; exact (hA m).2.1 φ'
    simp_rw [h0] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  · rw [← hφ, add_sub_cancel]
  · exact IntegrableOn.of_bound Lib.Taylor.volume_kbox_lt_top (hmeas' i) M (hdom' i)
  · exact le_of_tendsto' (hAc e).abs fun m => (hA m).2.2.2.2.2.1 e
  · exact le_of_tendsto' ((hAc _).sub (hAc _)).abs fun m => (hA m).2.2.2.2.2.2 x i i'

end YMFlow.M2.Proofs.LiftAll
