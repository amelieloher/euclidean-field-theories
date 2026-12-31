module

public import SigmaModel.Statements.Mob.Response
public import SigmaModel.Proofs.Screen.Decrease.GraphScale
public import SigmaModel.Proofs.FormCalc.Response.Response
public import SigmaModel.Proofs.Bg.Forms.Hodge.Scalar
public import SigmaModel.Proofs.Mass.AngleMoments.MomentsTools

/-! Scalar graph estimates for MobConditionalLower, L5598–L5631. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.MobLower

open FormCalc Bg

section Hilbert

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Scalar resolvent smoothing of an adjoint pair at a constant speed. -/
theorem smooth_adjoint (G Gd : Submodule ℂ (WithLp 2 (E × F)))
    [Gd.HasOrthogonalProjection] (V : F) (S : E) (d : ℝ) (hd : 0 < d)
    (hscale : ∀ P ∈ G, WithLp.toLp 2 (P.fst, (d : ℂ) • P.snd) ∈ Gd)
    (hback : ∀ P ∈ Gd, WithLp.toLp 2 (P.fst, (d⁻¹ : ℝ) • P.snd) ∈ G)
    (h : GraphAdjoint G V S) :
    ∃ Z : F, ∃ T : E, GraphAdjoint G Z T ∧
      ‖Z‖ ^ 2 ≤ ‖V‖ ^ 2 ∧
      ‖T‖ ^ 2 ≤ RCLike.re ⟪S, (minPair Gd S).fst⟫_ℂ ∧
      ‖Z - V‖ ^ 2 ≤ d ^ 2 * RCLike.re ⟪S, (minPair Gd S).fst⟫_ℂ := by
  let P := minPair Gd S
  let Z := V - (d : ℂ) • P.snd
  have hnorm : RCLike.re ⟪S, P.fst⟫_ℂ = ‖P.fst‖ ^ 2 + ‖P.snd‖ ^ 2 := by
    have he := congrArg Complex.re (FormCalc.Response.minPair_norm Gd S)
    change (‖P‖ ^ 2 : ℝ) = (⟪S, P.fst⟫_ℂ).re at he
    rw [WithLp.prod_norm_sq_eq_of_L2] at he
    exact he.symm
  have hP : P ∈ Gd := Gd.starProjection_apply_mem _
  have hadj := FormCalc.Response.minPair_adj Gd S
  have hi := h _ (hback P hP)
  change ⟪S, P.fst⟫_ℂ = ⟪V, (d⁻¹ : ℝ) • P.snd⟫_ℂ at hi
  have hv : RCLike.re ⟪V, (d : ℂ) • P.snd⟫_ℂ =
      d ^ 2 * (‖P.fst‖ ^ 2 + ‖P.snd‖ ^ 2) := by
    rw [inner_smul_right]
    have he := congrArg Complex.re hi
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right] at he
    change (⟪S, P.fst⟫_ℂ).re = ((↑(d⁻¹) : ℂ) * ⟪V, P.snd⟫_ℂ).re at he
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at he
    change (⟪S, P.fst⟫_ℂ).re = _ at hnorm
    rw [hnorm] at he
    change (↑d * ⟪V, P.snd⟫_ℂ).re = _
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    field_simp at he
    rw [← he]
    ring
  refine ⟨Z, P.fst, ?_, ?_, ?_, ?_⟩
  · intro Q hQ
    have hj := hadj _ (hscale Q hQ)
    have hk := h Q hQ
    change ⟪S - P.fst, Q.fst⟫_ℂ = ⟪P.snd, (d : ℂ) • Q.snd⟫_ℂ at hj
    change ⟪P.fst, Q.fst⟫_ℂ = ⟪V - (d : ℂ) • P.snd, Q.snd⟫_ℂ
    rw [inner_sub_left, inner_smul_right] at hj
    rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, ← hk, ← hj]
    ring
  · change ‖V - (d : ℂ) • P.snd‖ ^ 2 ≤ ‖V‖ ^ 2
    rw [norm_sub_sq (𝕜 := ℂ), hv, norm_smul, Complex.norm_real, Real.norm_of_nonneg hd.le]
    nlinarith [sq_nonneg (d * ‖P.fst‖)]
  · rw [hnorm]
    linarith [sq_nonneg ‖P.snd‖]
  · change ‖V - (d : ℂ) • P.snd - V‖ ^ 2 ≤ _
    rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hd.le, hnorm]
    nlinarith [sq_nonneg (d * ‖P.fst‖)]

/-- Adjoint dual bound by completing squares in the scalar response. -/
theorem dual_bound (G : Submodule ℂ (WithLp 2 (E × F))) (X X' : E) (DX DX' W : F)
    (T : E) (z : ℝ) (hz : 0 < z)
    (hX : WithLp.toLp 2 (X, DX) ∈ G) (hX' : WithLp.toLp 2 (X', DX') ∈ G)
    (hW : GraphAdjoint G W T) :
    2 * RCLike.re ⟪W, DX⟫_ℂ - ‖W‖ ^ 2 - z⁻¹ * ‖T‖ ^ 2 ≤
      ‖DX'‖ ^ 2 + z * ‖X - X'‖ ^ 2 := by
  have he := hW _ (G.sub_mem hX hX')
  change ⟪T, X - X'⟫_ℂ = ⟪W, DX - DX'⟫_ℂ at he
  rw [inner_sub_right W] at he
  have he' := congrArg Complex.re he
  change (⟪T, X - X'⟫_ℂ).re = (⟪W, DX⟫_ℂ - ⟪W, DX'⟫_ℂ).re at he'
  rw [Complex.sub_re] at he'
  have h1 := sq_nonneg ‖W - DX'‖
  rw [norm_sub_sq (𝕜 := ℂ)] at h1
  have h2 := mul_nonneg hz.le (sq_nonneg ‖((z⁻¹ : ℝ) : ℂ) • T - (X - X')‖)
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_left, Complex.conj_ofReal, norm_smul,
    Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hz.le)] at h2
  change 0 ≤ z * ((z⁻¹ * ‖T‖) ^ 2 -
    2 * ((↑(z⁻¹) : ℂ) * ⟪T, X - X'⟫_ℂ).re + ‖X - X'‖ ^ 2) at h2
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h2
  change 0 ≤ ‖W‖ ^ 2 - 2 * (⟪W, DX'⟫_ℂ).re + ‖DX'‖ ^ 2 at h1
  change 2 * (⟪W, DX⟫_ℂ).re - ‖W‖ ^ 2 - z⁻¹ * ‖T‖ ^ 2 ≤ _
  have hz' : z * z⁻¹ = 1 := mul_inv_cancel₀ hz.ne'
  calc
    _ = 2 * (⟪W, DX'⟫_ℂ).re - ‖W‖ ^ 2 +
        (2 * (⟪T, X - X'⟫_ℂ).re - z⁻¹ * ‖T‖ ^ 2) := by linarith
    _ ≤ _ := by
      have h3 : 0 ≤ z⁻¹ * ‖T‖ ^ 2 + z * ‖X - X'‖ ^ 2 -
          2 * (⟪T, X - X'⟫_ℂ).re := by
        convert h2 using 1
        linear_combination
          -(z⁻¹ * ‖T‖ ^ 2 - 2 * (⟪T, X - X'⟫_ℂ).re) * hz'
      linarith

/-- Normalized scalar estimate, with errors clipped by the nonnegative response. -/
theorem lower_numeric (V Z DF : F) (T X X' : E) (α u A ε err M : ℝ)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hαeq : α^2*(1+u)=1)
    (hA : 0 ≤ A) (hA4 : A ≤ 4) (hε : 0 ≤ ε) (hE : 0 ≤ err) (hM : 0 ≤ M)
    (hV : ‖V‖^2 ≤ α^2*A+err) (hZ : ‖Z‖^2 ≤ ‖V‖^2)
    (hT : ‖T‖^2 ≤ α^2*u*A+err) (hclose : ‖Z-V‖^2 ≤ ε^2*(α^2*u*A+err))
    (hDF : ‖DF‖^2 ≤ α^2*A+err)
    (hX : ‖X-X'‖ ≤ err) (hpair : α^2*A-err ≤ RCLike.re ⟪V, DF⟫_ℂ)
    (hpair' : ⟪T, X'⟫_ℂ = ⟪Z, DF⟫_ℂ)
    (hdual : 2*RCLike.re ⟪T,X⟫_ℂ - α^2*(‖Z‖^2+‖T‖^2) ≤ M) :
    α^2*A-28*(err+ε) ≤ M := by
  have ha : α^2 ≤ 1 := by
    nlinarith [mul_le_of_le_one_right hα hα1]
  by_cases herr : err ≤ 1
  · have hu' : α^2*u ≤ 1 := by nlinarith [sq_nonneg α]
    have hT' : ‖T‖ ≤ 3 := by
      have hh := mul_le_of_le_one_left hA hu'
      nlinarith
    have hDF' : ‖DF‖ ≤ 3 := by
      have hh := mul_le_of_le_one_left hA ha
      nlinarith
    have hclose' : ‖Z-V‖ ≤ 3*ε := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      have hh := mul_le_of_le_one_left hA hu'
      nlinarith [mul_le_mul_of_nonneg_left (show α^2*u*A+err ≤ 5 by linarith)
        (sq_nonneg ε)]
    have hinner : RCLike.re ⟪V,DF⟫_ℂ - 9*ε ≤ RCLike.re ⟪Z,DF⟫_ℂ := by
      have hx := (Complex.abs_re_le_norm ⟪Z-V, DF⟫_ℂ).trans (norm_inner_le_norm _ _)
      have hh := mul_le_mul hclose' hDF' (norm_nonneg _) (by positivity : 0 ≤ 3*ε)
      rw [inner_sub_left] at hx
      change |(⟪Z,DF⟫_ℂ - ⟪V,DF⟫_ℂ).re| ≤ _ at hx
      rw [Complex.sub_re] at hx
      have := (abs_le.mp (hx.trans hh)).1
      change (⟪V,DF⟫_ℂ).re - 9*ε ≤ (⟪Z,DF⟫_ℂ).re
      linarith
    have hinner' : RCLike.re ⟪Z,DF⟫_ℂ - 3*err ≤ RCLike.re ⟪T,X⟫_ℂ := by
      have hx := (Complex.abs_re_le_norm ⟪T, X-X'⟫_ℂ).trans (norm_inner_le_norm _ _)
      have hh := mul_le_mul hT' hX (norm_nonneg _) (by norm_num : 0 ≤ (3:ℝ))
      rw [inner_sub_right, hpair'] at hx
      change |(⟪T,X⟫_ℂ - ⟪Z,DF⟫_ℂ).re| ≤ _ at hx
      rw [Complex.sub_re] at hx
      have := (abs_le.mp (hx.trans hh)).1
      change (⟪Z,DF⟫_ℂ).re - 3*err ≤ (⟪T,X⟫_ℂ).re
      linarith
    have hcost : α^2*(‖Z‖^2+‖T‖^2) ≤ α^2*A+2*err := by
      calc
        _ ≤ α^2*(α^2*(1+u)*A+2*err) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          linarith only [hV, hZ, hT]
        _ ≤ _ := by rw [hαeq]; nlinarith [mul_le_of_le_one_left (by positivity : 0 ≤ 2*err) ha]
    linarith
  · have hh := mul_le_of_le_one_left hA ha
    linarith

theorem adjoint_smul (G : Submodule ℂ (WithLp 2 (E × F))) {V : F} {S : E}
    (h : GraphAdjoint G V S) (a : ℝ) :
    GraphAdjoint G ((a : ℂ) • V) ((a : ℂ) • S) := by
  intro P hP
  simp only [inner_smul_left, h P hP]

theorem real_inner_scale {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V W : H) (a b : ℝ) :
    ⟪(a : ℂ) • V, (b : ℂ) • W⟫_ℂ = ((a*b : ℝ) : ℂ) * ⟪V,W⟫_ℂ := by
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

theorem real_inner_re_scale {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V W : H) (a b : ℝ) :
    RCLike.re ⟪(a : ℂ) • V, (b : ℂ) • W⟫_ℂ = a*b*RCLike.re ⟪V,W⟫_ℂ := by
  rw [real_inner_scale]
  change ((↑(a*b) : ℂ) * ⟪V,W⟫_ℂ).re = a*b*(⟪V,W⟫_ℂ).re
  simp

/-- Normalized graph estimate with the trial value, gradient, pairing and score. -/
theorem lower_from_graph (G Gd : Submodule ℂ (WithLp 2 (E × F)))
    [Gd.HasOrthogonalProjection] (V : F) (S X F₀ Xhat : E) (DX DF DXhat : F)
    (p q α u A ε err M : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hαeq : α^2*(1+u)=1)
    (hA : 0 ≤ A) (hA4 : A ≤ 4) (hε : 0 < ε) (hE : 0 ≤ err)
    (hscale : ∀ P ∈ G, WithLp.toLp 2 (P.fst, ((ε/p : ℝ) : ℂ) • P.snd) ∈ Gd)
    (hback : ∀ P ∈ Gd, WithLp.toLp 2 (P.fst, ((ε/p)⁻¹ : ℝ) • P.snd) ∈ G)
    (hS : GraphAdjoint G V S) (hX : WithLp.toLp 2 (X,DX) ∈ G)
    (hF : WithLp.toLp 2 (F₀,DF) ∈ G) (hhat : WithLp.toLp 2 (Xhat,DXhat) ∈ G)
    (hM : M = ‖DXhat‖^2+p^2*‖X-Xhat‖^2)
    (hscore : RCLike.re ⟪S,(minPair Gd S).fst⟫_ℂ ≤ p^2*(α^2*u*A+err))
    (hV : ‖V‖^2 ≤ α^2*A+err)
    (hDF : q⁻¹^2*‖DF‖^2 ≤ α^2*A+err)
    (hval : (p/q)*‖(α : ℂ) • X-F₀‖ ≤ err)
    (hpair : α^2*A-err ≤ q⁻¹*RCLike.re ⟪V,DF⟫_ℂ) :
    q^2*(α^2*A-28*(err+ε)) ≤ M := by
  obtain ⟨Z,T,hT,hZ,hTnorm,hclose⟩ :=
    smooth_adjoint G Gd V S (ε/p) (div_pos hε hp) hscale hback hS
  let T' := ((p⁻¹ : ℝ) : ℂ) • T
  let X' := ((p/q*α : ℝ) : ℂ) • X
  let F' := ((p/q : ℝ) : ℂ) • F₀
  let DF' := ((q⁻¹ : ℝ) : ℂ) • DF
  have hT' : ‖T'‖^2 ≤ α^2*u*A+err := by
    dsimp only [T']
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), mul_pow]
    calc
      _ ≤ p⁻¹^2*(p^2*(α^2*u*A+err)) :=
        mul_le_mul_of_nonneg_left (hTnorm.trans hscore) (sq_nonneg _)
      _ = _ := by field_simp
  have hclose' : ‖Z-V‖^2 ≤ ε^2*(α^2*u*A+err) :=
    hclose.trans ((mul_le_mul_of_nonneg_left hscore (sq_nonneg _)).trans_eq
      (by field_simp))
  have hDF' : ‖DF'‖^2 ≤ α^2*A+err := by
    dsimp only [DF']
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hq.le), mul_pow]
    exact hDF
  have hval' : ‖X'-F'‖ ≤ err := by
    have he : X'-F' = ((p/q : ℝ) : ℂ) • ((α : ℂ) • X-F₀) := by
      dsimp [X',F']; rw [smul_sub, smul_smul]
    rw [he, norm_smul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hp.le hq.le)]
    exact hval
  have hpair₁ : α^2*A-err ≤ RCLike.re ⟪V,DF'⟫_ℂ := by
    have he := real_inner_re_scale V DF 1 q⁻¹
    rw [Complex.ofReal_one, one_smul, one_mul] at he
    exact hpair.trans_eq he.symm
  have hpair₂ : ⟪T',F'⟫_ℂ = ⟪Z,DF'⟫_ℂ := by
    dsimp only [T',F',DF']
    rw [real_inner_scale, show p⁻¹*(p/q)=q⁻¹ by field_simp]
    have he := real_inner_scale Z DF 1 q⁻¹
    rw [Complex.ofReal_one, one_smul, one_mul] at he
    have ht : ⟪T,F₀⟫_ℂ = ⟪Z,DF⟫_ℂ := hT _ hF
    rw [he, ht]
  have hdual := dual_bound G X Xhat DX DXhat
    ((↑(α*q) : ℂ) • Z) ((↑(α*q) : ℂ) • T) (p^2) (by positivity) hX hhat
    (adjoint_smul G hT (α*q))
  have hdual' : 2*RCLike.re ⟪T',X'⟫_ℂ - α^2*(‖Z‖^2+‖T'‖^2) ≤ M/q^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
    rw [← hM] at hdual
    have ht : ⟪T,X⟫_ℂ = ⟪Z,DX⟫_ℂ := hT _ hX
    have he := real_inner_re_scale Z DX (α*q) 1
    rw [Complex.ofReal_one, one_smul, mul_one, ← ht] at he
    rw [he, norm_smul, norm_smul] at hdual
    simp only [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hα hq.le)] at hdual
    dsimp only [T',X']
    rw [real_inner_re_scale, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
    convert hdual using 1
    field_simp
    ring
  have hres := lower_numeric V Z DF' T' X' F' α u A ε err (M/q^2)
    hα hα1 hαeq hA hA4 hε.le hE (div_nonneg (by rw [hM]; positivity) (sq_nonneg _))
    hV hZ hT' hclose' hDF' hval' hpair₁ hpair₂ hdual'
  rw [mul_comm]
  exact (le_div_iff₀ (sq_pos_of_pos hq)).mp hres

end Hilbert

variable {ι : Type} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)}

theorem project_adjoint (U : FormSp ℂ ν 1) (S : FormSp ℂ ν 0)
    (h : GraphAdjoint (extGraph ℂ ν (fun _ => 1) 0) U S) :
    GraphAdjoint (extGraph ℂ ν (fun _ => 1) 0) (mobProjectGradient ν U) S := by
  intro P hP
  let G := extGraph ℂ ν (fun _ => 1) 0
  let E := (G.map (WithLp.sndL 2 ℂ _ _).toLinearMap).topologicalClosure
  let : CompleteSpace E := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hm : P.snd ∈ E := Submodule.le_topologicalClosure _
    (Submodule.mem_map_of_mem hP)
  have hi := E.starProjection_inner_eq_zero U P.snd hm
  rw [inner_sub_left, sub_eq_zero] at hi
  exact (h P hP).trans hi

end SigmaModel.MobLower
