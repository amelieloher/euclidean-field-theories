module
public import SigmaModel.Proofs.FormCalc.Response.Graph
public import SigmaModel.Proofs.Bg.Forms.HilbertBottom.Closed
public import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphComplex
public import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphClosed
public import SigmaModel.Proofs.Screen.Wave.FormCompression

/-! The graph and its inverse form norm at different constant speeds, L6055–L6066.
The exterior graph scaling argument is adapted from sigma-model,
`Proofs/Screen/SeparatedDual/Graph.lean`. -/

public section
open MeasureTheory
open scoped InnerProductSpace ENat

namespace SigmaModel.ScreenDecrease

open FormCalc Bg Spectrum

theorem extGraph_scale {ι : Type} [Fintype ι] {n d : ℕ}
    {ν : Measure (Config ι n)} (a b : ℝ)
    (P : WithLp 2 (FormSp ℂ ν d × FormSp ℂ ν (d + 1)))
    (hP : P ∈ extGraph ℂ ν (fun _ => b) d) :
    WithLp.toLp 2 (P.fst, (a : ℂ) • P.snd) ∈ extGraph ℂ ν (fun _ => a * b) d := by
  let A : WithLp 2 (FormSp ℂ ν d × FormSp ℂ ν (d + 1)) →ₗ[ℂ]
      WithLp 2 (FormSp ℂ ν d × FormSp ℂ ν (d + 1)) :=
    { toFun := fun P => WithLp.toLp 2 (P.fst, (a : ℂ) • P.snd)
      map_add' := fun P Q => by
        simp only [WithLp.add_fst, WithLp.add_snd, smul_add]
        rfl
      map_smul' := fun c P => by simp [← WithLp.toLp_smul, smul_comm (a : ℂ) c] }
  let G := extGraph ℂ ν (fun _ => a * b) d
  have hA : Continuous A := by
    change Continuous fun P : WithLp 2 (FormSp ℂ ν d × FormSp ℂ ν (d + 1)) =>
      WithLp.toLp 2 (P.fst, (a : ℂ) • P.snd)
    fun_prop
  have hclosed : IsClosed (↑(G.comap A) : Set (WithLp 2 (FormSp ℂ ν d × FormSp ℂ ν (d + 1)))) :=
    (show IsClosed (↑G : Set (WithLp 2 (FormSp ℂ ν d × FormSp ℂ ν (d + 1)))) from
      Submodule.isClosed_topologicalClosure _).preimage hA
  suffices hle : extGraph ℂ ν (fun _ => b) d ≤ G.comap A from hle hP
  apply Submodule.topologicalClosure_minimal _ _ hclosed
  apply Submodule.span_le.mpr
  rintro Q ⟨s, hs, ht⟩
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  refine ⟨s, hs, ?_⟩
  filter_upwards [ht, Lp.coeFn_smul (a : ℂ) Q.snd.val] with q hq hsmul
  change ((a : ℂ) • Q.snd.val) q = arr (s.ext (fun _ => a * b) q)
  rw [hsmul]
  change (a : ℂ) • Q.snd.val q = _
  rw [hq]
  apply PiLp.ext
  intro I
  simp only [PiLp.smul_apply, smul_eq_mul, arr, WithLp.ofLp_toLp, Smooth.ext]
  simp only [Finset.mul_sum, RCLike.ofReal_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  let c : ℂ := (((Real.sqrt ((d + 1).factorial : ℝ))⁻¹ : ℝ) : ℂ)
  let z := (fderiv ℝ s.toFun (ambient q) (frame q (I k))) (fun l => frame q (I (k.succAbove l)))
  change (a : ℂ) * (c * ((-1 : ℂ) ^ (k : ℕ) * (b : ℂ) * z)) =
    c * ((-1 : ℂ) ^ (k : ℕ) * ((a : ℂ) * (b : ℂ)) * z)
  ring


/-- The adjoint scales by the same real constant as the derivative. -/
theorem adjoint_scale {ι : Type} [Fintype ι] {n d : ℕ} {ν : Measure (Config ι n)}
    (a b : ℝ) (ha : a ≠ 0) (T : FormSp ℂ ν (d+1)) (V : FormSp ℂ ν d)
    (h : GraphAdjoint (extGraph ℂ ν (fun _ => b) d) T V) :
    GraphAdjoint (extGraph ℂ ν (fun _ => a*b) d) T ((a : ℂ) • V) := by
  intro R hR
  have hback := extGraph_scale a⁻¹ (a*b) R hR
  rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul] at hback
  have hp := h _ hback
  change ⟪V, R.fst⟫_ℂ = ⟪T, ((a⁻¹ : ℝ) : ℂ) • R.snd⟫_ℂ at hp
  calc
    _ = (starRingEnd ℂ) (a : ℂ) * ⟪V, R.fst⟫_ℂ :=
      inner_smul_left V R.fst (a : ℂ)
    _ = _ := by
      rw [Complex.conj_ofReal, hp, inner_smul_right T R.snd ((a⁻¹ : ℝ) : ℂ),
        ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha, Complex.ofReal_one, one_mul]

/-- Both components of the joint derivative scale with the common speed. -/
theorem hodge_scale {ι : Type} [Fintype ι] {n p : ℕ} {ν : Measure (Config ι n)}
    (a b : ℝ) (ha : a ≠ 0) (V : FormSp ℂ ν (p+1)) (D : PairSp ℂ ν p)
    (h : WithLp.toLp 2 (V,D) ∈ hodgeGraph ℂ ν (fun _ => b) p) :
    WithLp.toLp 2 (V,(a : ℂ) • D) ∈ hodgeGraph ℂ ν (fun _ => a*b) p :=
  ⟨adjoint_scale a b ha V D.fst h.1, extGraph_scale a b _ h.2⟩

/-- The inverse form norm for the joint graph is bounded by that for the derivative. -/
theorem joint_minPair_le {𝕜 E₀ E₁ E₂ : Type} [RCLike 𝕜]
    [NormedAddCommGroup E₀] [InnerProductSpace 𝕜 E₀]
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
    (G₀ : Submodule 𝕜 (WithLp 2 (E₀ × E₁)))
    (G₁ : Submodule 𝕜 (WithLp 2 (E₁ × E₂)))
    [G₁.HasOrthogonalProjection] [(jointGraph 𝕜 G₀ G₁).HasOrthogonalProjection]
    (U : E₁) : ‖minPair (E := E₁) (F := WithLp 2 (E₀ × E₂))
      (jointGraph 𝕜 G₀ G₁) U‖ ≤ ‖minPair G₁ U‖ := by
  let P := minPair (E := E₁) (F := WithLp 2 (E₀ × E₂)) (jointGraph 𝕜 G₀ G₁) U
  let Q := WithLp.toLp 2 (P.fst, P.snd.snd)
  have hP : P ∈ jointGraph 𝕜 G₀ G₁ := (jointGraph 𝕜 G₀ G₁).starProjection_apply_mem _
  have hQ : Q ∈ G₁ := hP.2
  have hnorm : ‖Q‖ ≤ ‖P‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 P,
      WithLp.prod_norm_sq_eq_of_L2 P.snd]
    dsimp [Q]
    linarith [sq_nonneg ‖P.snd.fst‖]
  have hi := G₁.starProjection_inner_eq_zero (WithLp.toLp 2 (U,0)) Q hQ
  rw [inner_sub_left, sub_eq_zero, WithLp.prod_inner_apply] at hi
  change ⟪U, Q.fst⟫_𝕜 + ⟪(0 : E₂), Q.snd⟫_𝕜 = _ at hi
  rw [inner_zero_left, add_zero] at hi
  have h := FormCalc.Response.minPair_norm (E := E₁) (F := WithLp 2 (E₀ × E₂))
    (jointGraph 𝕜 G₀ G₁) U
  change ((‖P‖ ^ 2 : ℝ) : 𝕜) = ⟪U, Q.fst⟫_𝕜 at h
  change ⟪U,Q.fst⟫_𝕜 = ⟪minPair G₁ U,Q⟫_𝕜 at hi
  have hh : ‖P‖ ^ 2 ≤ ‖minPair G₁ U‖ * ‖P‖ := by
    have hcast : ‖((‖P‖ ^ 2 : ℝ) : 𝕜)‖ = ‖P‖ ^ 2 :=
      RCLike.norm_of_nonneg (sq_nonneg _)
    rw [← hcast, h, hi]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
  change ‖P‖ ≤ ‖minPair G₁ U‖
  by_cases hp : ‖P‖ = 0
  · rw [hp]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by simpa [pow_two] using hh)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp))

/-- The exterior graph on a smooth finite-volume law is closed and has dense domain. -/
theorem closed_ext {ι : Type} [Fintype ι] {n : ℕ}
    {U : (ι → Amb n) → ℝ} (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U)
    (w : ι → ℝ) (p : ℕ) : IsClosedGraph (extGraph ℂ (expLaw U) w p) := by
  have h := ExtGraphClosed.proof ℂ ι n p U hU w
  exact ⟨Submodule.isClosed_topologicalClosure _, h.1, h.2.1⟩

/-- The same properties hold for the joint graph in positive degree. -/
theorem closed_hodge {ι : Type} [Fintype ι] {n : ℕ}
    {U : (ι → Amb n) → ℝ} (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U)
    (w : ι → ℝ) (p : ℕ) : IsClosedGraph (hodgeGraph ℂ (expLaw U) w p) := by
  let := Codifferential.finite_expLaw hU.continuous
  exact HilbertComplexClosed.proof _ _ _ _ _ (closed_ext hU w p) (closed_ext hU w (p+1))
    (ExtGraphComplex.proof ℂ ι n p (expLaw U) w).1


/-- Specialization to forms of positive degree. -/
theorem hodge_minPair_le {ι : Type} [Fintype ι] {n p : ℕ}
    {ν : Measure (Config ι n)} (w : ι → ℝ) (U : FormSp ℂ ν (p+1)) :
    ‖minPair (hodgeGraph ℂ ν w p) U‖ ≤ ‖minPair (extGraph ℂ ν w (p+1)) U‖ := by
  let : InnerProductSpace ℂ (PairSp ℂ ν p) := WithLp.instProdInnerProductSpace
  let : InnerProductSpace ℂ (WithLp 2 (FormSp ℂ ν (p+1) × PairSp ℂ ν p)) :=
    WithLp.instProdInnerProductSpace
  let : (jointGraph ℂ (extGraph ℂ ν w p) (extGraph ℂ ν w (p+1))).HasOrthogonalProjection :=
    (inferInstance : (hodgeGraph ℂ ν w p).HasOrthogonalProjection)
  exact joint_minPair_le (𝕜 := ℂ) (E₀ := FormSp ℂ ν p) (E₁ := FormSp ℂ ν (p+1))
    (E₂ := FormSp ℂ ν (p+2)) (extGraph ℂ ν w p) (extGraph ℂ ν w (p+1)) U

end SigmaModel.ScreenDecrease
