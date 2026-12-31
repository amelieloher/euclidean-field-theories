module

public import YMFlow.M2.Proofs.XiSpectral.Spec
public import YMFlow.M2.Proofs.XiSpectral.Exist
public import YMFlow.M2.Proofs.XiSpectral.Xi
public import YMFlow.M2.Proofs.XiSpectral.Nontriv

/-!
# x.xispectral: the transfer operator exists and `e^{-1/ξ}` is the top of its spectrum

A realisation exists (helper `Exist`). For every realisation, the
properties of `T` hold on the dense set `ι(𝒜_c)` (M1 Murp, helper `Alg`) and extend by continuity;
the complement of the constants is not zero (helper `Nontriv`, M1 Marginal); `T` restricts to it,
and `expNegInv ξ` is the greatest element of the spectrum of the restriction (helpers `Xi`, `Spec`).
-/

public section

open MeasureTheory

namespace YMFlow.M2.Proofs.XiSpectral

open YMFlow

variable {N : ℕ} {μ : ProbabilityMeasure (Field ℤ (SU N))}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ι : (Field ℤ (SU N) → ℝ) → E} {T : E →L[ℝ] E}

omit [CompleteSpace E] in
private theorem dense_ind (hR : M2.IsTransferRealisation μ ι T) {P : E → Prop}
    (hc : IsClosed {x | P x}) (h : ∀ Ψ ∈ positiveAlgebra N, P (ι Ψ)) (x : E) : P x :=
  hR.2.1.induction (fun _ ⟨Ψ, hΨ, e⟩ => e ▸ h Ψ hΨ) hc x

omit [CompleteSpace E] in
private theorem T_symm (hP : Murp.Props μ) (hR : M2.IsTransferRealisation μ ι T) (x y : E) :
    inner ℝ (T x) y = inner ℝ x (T y) := by
  refine dense_ind hR (P := fun x => ∀ y, inner ℝ (T x) y = inner ℝ x (T y)) ?_ ?_ x y
  · have : {x : E | ∀ y, inner ℝ (T x) y = inner ℝ x (T y)} =
        ⋂ y, {x : E | inner ℝ (T x) y = inner ℝ x (T y)} := by ext; simp
    rw [this]
    exact isClosed_iInter fun y =>
      isClosed_eq (T.continuous.inner continuous_const) (continuous_id.inner continuous_const)
  · intro Ψ hΨ y
    refine dense_ind hR (P := fun y => inner ℝ (T (ι Ψ)) y = inner ℝ (ι Ψ) (T y))
      (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner T.continuous))
      ?_ y
    intro Ψ' hΨ'
    rw [hR.2.2 Ψ hΨ, hR.2.2 Ψ' hΨ', (hR.1 _ (mem_theta hΨ) _ hΨ' 0).2.2,
      (hR.1 _ hΨ _ (mem_theta hΨ') 0).2.2]
    exact (hP.2.1 Ψ hΨ Ψ' hΨ').2.2.2

omit [CompleteSpace E] in
private theorem norm_sq_iota (hR : M2.IsTransferRealisation μ ι T) {Ψ : Field ℤ (SU N) → ℝ}
    (hΨ : Ψ ∈ positiveAlgebra N) : ‖ι Ψ‖ ^ 2 = Murp.B μ Ψ Ψ := by
  rw [← real_inner_self_eq_norm_sq, (hR.1 Ψ hΨ Ψ hΨ 0).2.2]

omit [CompleteSpace E] in
private theorem rayleigh_iota (hP : Murp.Props μ) (hR : M2.IsTransferRealisation μ ι T)
    {Ψ : Field ℤ (SU N) → ℝ} (hΨ : Ψ ∈ positiveAlgebra N) :
    inner ℝ (T (ι Ψ)) (ι Ψ) = Murp.B1 μ Ψ Ψ := by
  rw [hR.2.2 Ψ hΨ, (hR.1 _ (mem_theta hΨ) _ hΨ 0).2.2, ← (hP.2.1 Ψ hΨ Ψ hΨ).2.2.1]

omit [CompleteSpace E] in
private theorem inner_one_iota (hR : M2.IsTransferRealisation μ ι T)
    {Ψ : Field ℤ (SU N) → ℝ} (hΨ : Ψ ∈ positiveAlgebra N) :
    inner ℝ (ι 1) (ι Ψ) = ∫ U, Ψ U ∂(μ : Measure (Field ℤ (SU N))) := by
  rw [(hR.1 1 one_mem Ψ hΨ 0).2.2]
  simp [Murp.B]

omit [CompleteSpace E] in
private theorem inner_one_one (hR : M2.IsTransferRealisation μ ι T) :
    inner ℝ (ι 1) (ι 1) = 1 := by
  rw [inner_one_iota hR one_mem]
  simp

omit [CompleteSpace E] in
private theorem T_one (hR : M2.IsTransferRealisation μ ι T) : T (ι 1) = ι 1 := by
  rw [hR.2.2 1 one_mem]
  rfl

omit [CompleteSpace E] in
private theorem T_pos (hP : Murp.Props μ) (hR : M2.IsTransferRealisation μ ι T) (x : E) :
    0 ≤ inner ℝ (T x) x := by
  refine dense_ind hR (P := fun x => 0 ≤ inner ℝ (T x) x)
    (isClosed_le continuous_const (T.continuous.inner continuous_id)) (fun Ψ hΨ => ?_) x
  rw [rayleigh_iota hP hR hΨ]
  exact (hP.2.2.2 Ψ hΨ).2

omit [CompleteSpace E] in
private theorem T_contr (hP : Murp.Props μ) (hR : M2.IsTransferRealisation μ ι T) (x : E) :
    ‖T x‖ ≤ ‖x‖ := by
  refine dense_ind hR (P := fun x => ‖T x‖ ≤ ‖x‖)
    (isClosed_le (continuous_norm.comp T.continuous) continuous_norm) (fun Ψ hΨ => ?_) x
  show ‖T (ι Ψ)‖ ≤ ‖ι Ψ‖
  rw [hR.2.2 Ψ hΨ]
  have h : ‖ι (Murp.theta Ψ)‖ ^ 2 ≤ ‖ι Ψ‖ ^ 2 := by
    rw [norm_sq_iota hR (mem_theta hΨ), norm_sq_iota hR hΨ]
    exact B_theta_le hP hΨ
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

omit [CompleteSpace E] in
private theorem T_maps (hP : Murp.Props μ) (hR : M2.IsTransferRealisation μ ι T) {x : E}
    (hx : x ∈ (ℝ ∙ ι 1)ᗮ) : T x ∈ (ℝ ∙ ι 1)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hx ⊢
  rw [← T_symm hP hR, T_one hR, hx]

omit [CompleteSpace E] in
/-- (a) on `K`: `⟨Tx, x⟩ ≤ r‖x‖²`. -/
private theorem T_upper (hP : Murp.Props μ) (hR : M2.IsTransferRealisation μ ι T) {x : E}
    (hx : x ∈ (ℝ ∙ ι 1)ᗮ) :
    inner ℝ (T x) x ≤ M2.expNegInv (correlationLength μ) * ‖x‖ ^ 2 := by
  have key : ∀ v : E, inner ℝ (T (v - inner ℝ (ι 1) v • ι 1)) (v - inner ℝ (ι 1) v • ι 1) ≤
      M2.expNegInv (correlationLength μ) * ‖v - inner ℝ (ι 1) v • ι 1‖ ^ 2 := by
    have hp : Continuous fun v : E => v - inner ℝ (ι 1) v • ι 1 :=
      continuous_id.sub ((continuous_const.inner continuous_id).smul continuous_const)
    refine dense_ind hR (isClosed_le (T.continuous.comp hp |>.inner hp)
      (continuous_const.mul ((continuous_norm.comp hp).pow 2))) fun Ψ hΨ => ?_
    set c := inner ℝ (ι 1) (ι Ψ) with hc
    have hΨ' : Ψ + (-c) • (1 : Field ℤ (SU N) → ℝ) ∈ positiveAlgebra N :=
      mem_add hΨ (mem_smul one_mem _)
    have e : ι Ψ - c • ι 1 = ι (Ψ + (-c) • (1 : Field ℤ (SU N) → ℝ)) := by
      rw [(hR.1 Ψ hΨ _ (mem_smul one_mem (-c)) 0).1, (hR.1 1 one_mem 1 one_mem (-c)).2.1,
        neg_smul, sub_eq_add_neg]
    show inner ℝ (T (ι Ψ - c • ι 1)) (ι Ψ - c • ι 1) ≤ _ * ‖ι Ψ - c • ι 1‖ ^ 2
    rw [e, rayleigh_iota hP hR hΨ', norm_sq_iota hR hΨ']
    refine xi_upper hP hΨ' ?_
    rw [← inner_one_iota hR hΨ', ← e, inner_sub_right, real_inner_smul_right, inner_one_one hR,
      hc]
    ring
  have h := key x
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx, zero_smul, sub_zero] at h
  exact h

omit [CompleteSpace E] in
/-- (b) on `K`: every `a < r` is beaten by some `x ∈ K`, `x ≠ 0`. -/
private theorem T_lower (hP : Murp.Props μ) (hR : M2.IsTransferRealisation μ ι T)
    {x₀ : E} (hx₀ : x₀ ∈ (ℝ ∙ ι 1)ᗮ) (hx₀0 : x₀ ≠ 0) {a : ℝ}
    (ha : a < M2.expNegInv (correlationLength μ)) :
    ∃ x ∈ (ℝ ∙ ι 1)ᗮ, x ≠ 0 ∧ a * ‖x‖ ^ 2 < inner ℝ (T x) x := by
  by_cases hξ : correlationLength μ = 0
  · rw [hξ, M2.expNegInv, if_neg ENNReal.zero_ne_top, if_pos rfl] at ha
    refine ⟨x₀, hx₀, hx₀0, ?_⟩
    have : 0 < ‖x₀‖ ^ 2 := by positivity
    have h := T_pos hP hR x₀
    nlinarith
  · obtain ⟨Ψ, hΨ, hm, hpos, hlt⟩ := xi_lower hξ ha
    refine ⟨ι Ψ, ?_, ?_, ?_⟩
    · rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_one_iota hR hΨ, hm]
    · intro h0
      have := norm_sq_iota hR hΨ
      rw [h0, norm_zero] at this
      linarith [sq_nonneg (0 : ℝ)]
    · rw [norm_sq_iota hR hΨ, rayleigh_iota hP hR hΨ]
      exact hlt

/-- **Every realisation** has the properties of the statement. -/
theorem every_realisation (hP : Murp.Props μ) (hR : M2.IsTransferRealisation μ ι T)
    (hne : ∃ Ψ ∈ positiveAlgebra N, ∫ U, Ψ U ∂(μ : Measure (Field ℤ (SU N))) = 0 ∧
      0 < Murp.B μ Ψ Ψ) :
    IsSelfAdjoint T ∧ (∀ v : E, 0 ≤ inner ℝ (T v) v ∧ ‖T v‖ ≤ ‖v‖) ∧ T (ι 1) = ι 1 ∧
      (ℝ ∙ ι 1)ᗮ ≠ ⊥ ∧
      ∃ T' : (ℝ ∙ ι 1)ᗮ →L[ℝ] (ℝ ∙ ι 1)ᗮ, (∀ w, (T' w : E) = T w) ∧
        IsGreatest (spectrum ℝ T') (M2.expNegInv (correlationLength μ)) := by
  obtain ⟨Ψ₀, hΨ₀, hm₀, hpos₀⟩ := hne
  have hx₀ : ι Ψ₀ ∈ (ℝ ∙ ι 1)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_one_iota hR hΨ₀, hm₀]
  have hx₀0 : ι Ψ₀ ≠ 0 := by
    intro h0
    have := norm_sq_iota hR hΨ₀
    rw [h0, norm_zero] at this
    linarith [sq_nonneg (0 : ℝ)]
  refine ⟨LinearMap.IsSymmetric.isSelfAdjoint fun x y => T_symm hP hR x y,
    fun v => ⟨T_pos hP hR v, T_contr hP hR v⟩, T_one hR,
    (Submodule.ne_bot_iff _).mpr ⟨ι Ψ₀, hx₀, hx₀0⟩, ?_⟩
  set K := (ℝ ∙ ι 1)ᗮ
  let T' : K →L[ℝ] K := (T.comp K.subtypeL).codRestrict K fun w => T_maps hP hR w.2
  refine ⟨T', fun _ => rfl, ?_⟩
  refine isGreatest_spectrum T' (fun x y => ?_) _ (fun x => ?_) (fun a ha => ?_)
  · simp only [Submodule.coe_inner]
    exact T_symm hP hR x y
  · simp only [Submodule.coe_inner, Submodule.coe_norm]
    exact T_upper hP hR x.2
  · obtain ⟨x, hx, hx0, hlt⟩ := T_lower hP hR hx₀ hx₀0 ha
    refine ⟨⟨x, hx⟩, fun h => hx0 (congrArg Subtype.val h), ?_⟩
    simp only [Submodule.coe_inner, Submodule.coe_norm]
    exact hlt

theorem proof : ∀ (N : ℕ), (_root_.YMFlow.LinkRP.Stmt N) → (_root_.YMFlow.Murp.Stmt N) →
    (_root_.YMFlow.Marginal.Stmt N) → _root_.YMFlow.M2.XiSpectral.Stmt N := by
  intro N _ hMurp hMarg hN β hβ L₂ hL₂ μ hμ
  have hP := hMurp β hβ L₂ hL₂ μ hμ
  refine ⟨exists_realisation hP, ?_⟩
  intro E _ _ _ ι T hR
  exact every_realisation hP hR (exists_nontrivial hN hMarg hμ)

end YMFlow.M2.Proofs.XiSpectral
