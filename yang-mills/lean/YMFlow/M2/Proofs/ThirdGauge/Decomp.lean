module

public import YMFlow.M2.Proofs.ThirdGauge.Near
public import YMFlow.M2.Statements.Linear
import YMFlow.Lib.SUChart.SUChart04

/-!
# x.thirdgauge: the decomposition `X_{m'} = X̃ + ∇φ` (10:296-298)

"By Lemma l.lift (i), (ii) and l.covariance, `X_{m'} = ΠJ_{m',j}B + Z̃_{m',j} + ∇φ`": l.lift for each
component `⟨t_a, B⟩` of `B` (finitely supported), joined in the orthonormal basis; Covariance's `Z̃`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.ThirdGauge

open YMFlow YMFlow.M2

variable {N : ℕ}

theorem tele_zero (p : BlockParams) (m' n : ℕ) (B : Field ℤ (Lie N)) {Ω₀ : Type}
    (Z : ℕ → Ω₀ → Field ℤ (Lie N)) (ω : Ω₀) :
    telescopeField p m' n B Z 0 ω =
      (Jmulti p m' n).act B + _root_.YMFlow.Covariance.Zsum p m' (fun i : Fin n => Z i) ω := by
  unfold telescopeField _root_.YMFlow.Covariance.Zsum
  simp only [Nat.sub_zero, Nat.add_zero, Nat.zero_add]
  congr 1
  funext e
  exact Finset.sum_range (fun i => (Jmulti p m' i).act (Z i ω) e)

theorem grad_add (ψ ψ' : Pt ℤ → Lie N) : grad (ψ + ψ') = grad ψ + grad ψ' := by
  funext e
  simp only [grad, Pi.add_apply]
  abel

/-- The component `⟨t_a, B⟩` of a field supported in `S`, as a finitely supported real field. -/
@[expose] def compF (B : Field ℤ (Lie N)) (S : Finset (Link ℤ)) (hS : ∀ f, f ∉ S → B f = 0)
    (a : LieIdx N) : Link ℤ →₀ ℝ :=
  Finsupp.onFinset S (fun f => inner ℝ (lieBasis N a) (B f)) fun f hf => by
    by_contra h
    exact hf (by rw [hS f h, inner_zero_right])

theorem act_eq_sum (J : Kern) {M : Type} [AddCommGroup M] [Module ℝ M] [TopologicalSpace M]
    (B : Field ℤ M) (S : Finset (Link ℤ)) (hS : ∀ f, f ∉ S → B f = 0) (e : Link ℤ) :
    J.act B e = ∑ g ∈ S, J e g • B g :=
  tsum_eq_sum fun g hg => by rw [hS g hg, smul_zero]

theorem sum_compF_le (B : Field ℤ (Lie N)) (S : Finset (Link ℤ)) (hS : ∀ f, f ∉ S → B f = 0)
    {M : ℝ} (hM : ∀ f, ‖B f‖ ≤ M) (a : LieIdx N) :
    ∑ f ∈ (compF B S hS a).support, |compF B S hS a f| ≤ S.card * M := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_onFinset_subset
    fun _ _ _ => abs_nonneg _).trans ?_
  refine (Finset.sum_le_sum fun f _ => ?_).trans (by rw [Finset.sum_const, nsmul_eq_mul])
  simp only [compF, Finsupp.onFinset_apply]
  exact (abs_real_inner_le_norm _ _).trans (by rw [Lib.SUChart.norm_lieBasis, one_mul]; exact hM f)

/-- **l.lift for a Lie algebra valued field**, componentwise. -/
theorem lift_lie {p : BlockParams} {c CL : ℝ} (hCL : 0 ≤ CL) {Km Kmj J : Kern} {j : ℕ}
    (hBody : _root_.YMFlow.M2.LiftAll.BodyOf p c CL Km Kmj J j)
    (B : Field ℤ (Lie N)) (S : Finset (Link ℤ)) (hS : ∀ f, f ∉ S → B f = 0) {M : ℝ}
    (hM : ∀ f, ‖B f‖ ≤ M) :
    ∃ (A : Field ℤ (Lie N)) (ψ : Pt ℤ → Lie N), J.act B = A + grad ψ ∧
      ∀ e, ‖A e‖ ≤ Fintype.card (LieIdx N) * (CL * ((p.b : ℝ)⁻¹) ^ j * (S.card * M)) := by
  have key : ∀ a : LieIdx N, ∃ (Aa : Field ℤ ℝ) (ψa : Pt ℤ → ℝ),
      J.act ⇑(compF B S hS a) = Aa + grad ψa ∧ ∀ e, |Aa e| ≤ CL * ((p.b : ℝ)⁻¹) ^ j * (S.card * M) :=
    fun a => by
      obtain ⟨Aa, ψa, -, -, hJ, -, -, hb, -⟩ := hBody.1 (compF B S hS a)
      refine ⟨Aa, ψa, hJ, fun e => (hb e).trans ?_⟩
      exact mul_le_mul_of_nonneg_left (sum_compF_le B S hS hM a) (by positivity)
  choose Aa ψa hAa hbd using key
  refine ⟨fun e => ∑ a, Aa a e • lieBasis N a, fun x => ∑ a, ψa a x • lieBasis N a, ?_, fun e => ?_⟩
  · funext e
    have hS' : ∀ a, ∀ f, f ∉ S → (compF B S hS a) f = 0 := fun a f hf => by
      simp only [compF, Finsupp.onFinset_apply, hS f hf, inner_zero_right]
    calc J.act B e = ∑ g ∈ S, J e g • B g := act_eq_sum J B S hS e
      _ = ∑ g ∈ S, J e g • ∑ a, inner ℝ (lieBasis N a) (B g) • lieBasis N a := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [(lieBasis N).sum_repr' (B g)]
      _ = ∑ a, (∑ g ∈ S, J e g * inner ℝ (lieBasis N a) (B g)) • lieBasis N a := by
          simp_rw [Finset.smul_sum, Finset.sum_smul, smul_smul]
          exact Finset.sum_comm
      _ = ∑ a, (J.act ⇑(compF B S hS a) e) • lieBasis N a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [act_eq_sum J _ S (hS' a) e]
          simp [compF, Finsupp.onFinset_apply, smul_eq_mul]
      _ = ∑ a, (Aa a e + grad (ψa a) e) • lieBasis N a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hAa a]; rfl
      _ = _ := by
          simp only [grad, Pi.add_apply, add_smul, sub_smul, Finset.sum_add_distrib,
            Finset.sum_sub_distrib]
  · refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun a _ => ?_).trans (by rw [Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul])
    rw [norm_smul, Lib.SUChart.norm_lieBasis, mul_one, Real.norm_eq_abs]
    exact hbd a e

/-- **The decomposition** `X_{m'} = A + Z̃ + ∇φ` almost surely, with `|A| ≤ dim C b^{-j}|S|M` and
`Z̃` centred Gaussian with variances at most `C`. -/
theorem decomp {p : BlockParams} {c CL Ccov : ℝ} (hCL : 0 ≤ CL) {m' j : ℕ}
    (hLj : _root_.YMFlow.M2.LiftAll.BodyOf p c CL (Kseq p m') (Kseq p (m' + j)) (Jmulti p m' j) j)
    (hCov : ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P : Measure Ω₀) (Z : Fin j → Ω₀ → Field ℤ (Lie N)),
      _root_.YMFlow.Covariance.Realization p m' j P Z → _root_.YMFlow.Covariance.Body p Ccov m' j P Z)
    (B : Field ℤ (Lie N)) (S : Finset (Link ℤ)) (hS : ∀ f, f ∉ S → B f = 0) {M : ℝ}
    (hM : ∀ f, ‖B f‖ ≤ M) {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {Z : ℕ → Ω₀ → Field ℤ (Lie N)} (hZ : IsLevelFamily p m' j P Z) :
    ∃ (A : Field ℤ (Lie N)) (Zt : Ω₀ → Field ℤ (Lie N))
      (Γt : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ),
      (∀ e, ‖A e‖ ≤ Fintype.card (LieIdx N) * (CL * ((p.b : ℝ)⁻¹) ^ j * (S.card * M))) ∧
      IsCentredGaussianField P Zt Γt ∧ (∀ e a, Γt (e, a) (e, a) ≤ Ccov) ∧
      ∀ᵐ ω ∂P, ∃ φ : Pt ℤ → Lie N, telescopeField p m' j B Z 0 ω = A + Zt ω + grad φ := by
  obtain ⟨A, ψ, hJ, hA⟩ := lift_lie hCL hLj B S hS hM
  obtain ⟨-, -, -, Zt, Γt, hZt, -, hae, hΓ, -⟩ := hCov Ω₀ P (fun i : Fin j => Z i) hZ
  refine ⟨A, Zt, Γt, hA, hZt, hΓ, ?_⟩
  filter_upwards [hae] with ω hω
  obtain ⟨ψ', hψ'⟩ := hω
  refine ⟨ψ + ψ', ?_⟩
  rw [tele_zero, hJ, hψ', grad_add]
  abel

end YMFlow.M2.Proofs.ThirdGauge
