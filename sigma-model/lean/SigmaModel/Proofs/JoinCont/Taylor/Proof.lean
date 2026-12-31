module

public import SigmaModel.Statements.JoinCont.Variation
public import SigmaModel.Proofs.Join.StepTaylor.Mean
public import SigmaModel.Proofs.Join.StepTaylor.Curve
public import SigmaModel.Proofs.JoinCont.Taylor.General

/-!
# JoinContTaylor
Uniform Taylor estimates for the spatial energy and trace of the compensated
variations: A5, B and C2, replacing P2:L4162–4171.

The spatial derivative of a step is the derivative of the smooth ambient curve
of JoinStepTaylor in the pair (spin, cutoff), so it is linear in the pair of
their spatial derivatives. The bounds are proved for unit pairs, which form a
compact set, and then rescaled.
-/

public section

namespace SigmaModel.JoinContTaylor

open Set SigmaModel.JoinTaylor
open scoped Topology

noncomputable section

/-- Derivative of the ambient curve in the direction `(0, h)`; here `z = ((c, w, X), h)`. -/
private def slope (a : Fin 3) (q : (Params × (Amb 3 × ℝ)) × ℝ) : Amb 3 :=
  fderiv ℝ (curve a) (q.1.1, q.2) ((0, q.1.2), 0)

private def density (a : Fin 3) (q : (Params × (Amb 3 × ℝ)) × ℝ) : ℝ :=
  ‖slope a q‖ ^ 2

private theorem density_smooth (a : Fin 3) : ContDiff ℝ 3 (density a) := by
  have h : ContDiff ℝ 3 (fderiv ℝ (curve a)) :=
    (curve_smooth a 4).fderiv_right (by norm_num)
  have h₁ : ContDiff ℝ 3 (fun q : (Params × (Amb 3 × ℝ)) × ℝ =>
      fderiv ℝ (curve a) (q.1.1, q.2)) := h.comp (by fun_prop)
  have h₂ : ContDiff ℝ 3 (fun q : (Params × (Amb 3 × ℝ)) × ℝ =>
      (((0 : Amb 3), q.1.2), (0 : ℝ))) := by fun_prop
  exact (h₁.clm_apply h₂).norm_sq (𝕜 := ℝ)

private theorem density_smul (a : Fin 3) (p : Params) (r : ℝ) (h : Amb 3 × ℝ) (t : ℝ) :
    density a ((p, r • h), t) = r ^ 2 * density a ((p, h), t) := by
  have e : (((0 : Amb 3), r • h), (0 : ℝ)) = r • (((0 : Amb 3), h), (0 : ℝ)) := by
    simp only [Prod.smul_mk, smul_zero]
  unfold density slope
  dsimp only
  rw [e, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- At time zero the slope of a tangent pair is its spin component. -/
private theorem slope_zero (a : Fin 3) (c : Sph 3) (w : Amb 3) (hw : ‖w‖ = 1) (X : ℝ)
    (h : Amb 3 × ℝ) (ho : inner ℝ w h.1 = 0) :
    slope a ((((c : Amb 3), w, X), h), 0) = h.1 := by
  let n : ℝ → ℝ := fun t => Real.sqrt (1 + t ^ 2 * ‖h.1‖ ^ 2)
  let γ : ℝ → Amb 3 := fun t => (n t)⁻¹ • (w + t • h.1)
  have hn (t : ℝ) : ‖w + t • h.1‖ = n t := by
    have e : ‖w + t • h.1‖ ^ 2 = 1 + t ^ 2 * ‖h.1‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, ho, norm_smul, hw, mul_pow, Real.norm_eq_abs,
        sq_abs]
      ring
    simp only [n, ← e, Real.sqrt_sq (norm_nonneg _)]
  have hpos (t : ℝ) : 0 < n t := Real.sqrt_pos.mpr (by positivity)
  have hγ (t : ℝ) : ‖γ t‖ = 1 := by
    simp only [γ, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hpos t), hn]
    exact inv_mul_cancel₀ (hpos t).ne'
  have hγ0 : γ 0 = w := by simp [γ, n]
  have hdn : HasDerivAt n 0 0 := by
    have h1 := (((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖h.1‖ ^ 2)).const_add 1).sqrt
      (by norm_num)
    refine h1.congr_deriv ?_
    simp
  have hdγ : HasDerivAt γ h.1 0 := by
    have h1 := (hdn.inv (hpos 0).ne').smul
      (((hasDerivAt_id (0 : ℝ)).smul_const h.1).const_add w)
    refine h1.congr_deriv ?_
    simp [n]
  let path : ℝ → Params × ℝ := fun t => (((c : Amb 3), γ t, X + t * h.2), 0)
  have hpath : HasDerivAt path (((0 : Amb 3), h), 0) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => X + t * h.2) h.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const h.2).const_add X
    exact ((hasDerivAt_const (0 : ℝ) (c : Amb 3)).prodMk (hdγ.prodMk h1)).prodMk
      (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hp0 : path 0 = (((c : Amb 3), w, X), 0) := by simp [path, hγ0]
  have hc : HasDerivAt (curve a ∘ path) (slope a ((((c : Amb 3), w, X), h), 0)) 0 := by
    have hf := ((curve_smooth a 1).differentiable (by norm_num) (path 0)).hasFDerivAt
    have h1 := hf.comp_hasDerivAt (0 : ℝ) hpath
    rw [hp0] at h1
    exact h1
  have he : curve a ∘ path = γ := by
    funext t
    have hs : γ t ∈ Metric.sphere (0 : Amb 3) 1 := by simpa using hγ t
    have h1 := curve_agrees c ⟨γ t, hs⟩ a (X + t * h.2) 0
    rw [curve_zero] at h1
    exact h1
  rw [he] at hc
  exact hc.unique hdγ

/-- Tangent pairs of size at most one, over all parameters. -/
private def unitPairs : Set (Params × (Amb 3 × ℝ)) :=
  ((Metric.sphere 0 1 ×ˢ (Metric.sphere 0 1 ×ˢ Icc 0 1)) ×ˢ Metric.closedBall 0 1) ∩
    {z | inner ℝ z.1.2.1 z.2.1 = 0}

private theorem compact_unitPairs : IsCompact unitPairs :=
  (((isCompact_sphere _ _).prod ((isCompact_sphere _ _).prod isCompact_Icc)).prod
    (isCompact_closedBall _ _)).inter_right (isClosed_eq (by fun_prop) continuous_const)

private theorem density_zero (a : Fin 3) {z : Params × (Amb 3 × ℝ)} (hz : z ∈ unitPairs) :
    density a (z, 0) = ‖z.2.1‖ ^ 2 := by
  obtain ⟨⟨⟨hc, hw, _⟩, _⟩, ho⟩ := hz
  have hw1 : ‖z.1.2.1‖ = 1 := by simpa using hw
  have h := slope_zero a ⟨z.1.1, hc⟩ z.1.2.1 hw1 z.1.2.2 z.2 ho
  exact congrArg (fun y => ‖y‖ ^ 2) h

private theorem mean_identity (f : Fin 3 → ℝ → ℝ) (b ε : ℝ) :
    joinMean f ε - b - ε ^ 2 / 6 * joinSecond f =
      (∑ a, (f a ε + f a (-ε) - 2 * b - ε ^ 2 * deriv (deriv (f a)) 0)) / 6 := by
  simp only [joinMean, joinSecond, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  ring

private theorem mean_const_mul (k ε : ℝ) (f : Fin 3 → ℝ → ℝ) :
    joinMean (fun a t => k * f a t) ε = k * joinMean f ε := by
  simp only [joinMean, ← mul_add, ← Finset.mul_sum, mul_div_assoc]

private theorem second_const_mul (k : ℝ) (f : Fin 3 → ℝ → ℝ) :
    joinSecond (fun a t => k * f a t) = k * joinSecond f := by
  have h (a : Fin 3) : deriv (fun t => k * f a t) = fun t => k * deriv (f a) t :=
    funext fun t => deriv_const_mul_field k
  simp only [joinSecond, h, deriv_const_mul_field, ← Finset.mul_sum]

/-- Uniform bounds for the three density functions on unit pairs. -/
private theorem unit_bounds :
    ∃ A M : ℝ, 0 < A ∧ 0 ≤ M ∧
      (∀ z ∈ unitPairs, ∀ ε ∈ Icc (0 : ℝ) 1,
        let f := fun a t => density a (z, t)
        |joinMean f ε - ‖z.2.1‖ ^ 2 - ε ^ 2 / 6 * joinSecond f| ≤ A * ε ^ 3) ∧
      (∀ a, ∀ j ≤ 3, ∀ z ∈ unitPairs, ∀ t ∈ Icc (-1 : ℝ) 1,
        |iteratedDeriv j (fun s => density a (z, s)) t| ≤ M) ∧
      ∀ a, ∀ z ∈ unitPairs, ∀ t ∈ Icc (-1 : ℝ) 1,
        |density a (z, t) - ‖z.2.1‖ ^ 2| ≤ M * |t| := by
  obtain ⟨A, hA, ha⟩ := mean_bound density density_smooth compact_unitPairs
  have hb (a : Fin 3) := compact_iteratedDeriv_bound (r := 3) (density_smooth a)
    compact_unitPairs
  choose B hB hb using hb
  have hle (a : Fin 3) : B a ≤ ∑ i, B i :=
    Finset.single_le_sum (fun i _ => hB i) (Finset.mem_univ a)
  have hM : ∀ a, ∀ j ≤ 3, ∀ z ∈ unitPairs, ∀ t ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv j (fun s => density a (z, s)) t| ≤ ∑ i, B i :=
    fun a j hj z hz t ht => (hb a j hj z hz t ht).trans (hle a)
  refine ⟨A, ∑ i, B i, hA, Finset.sum_nonneg fun i _ => hB i,
    fun z hz ε hε => ha z hz _ (fun a => density_zero a hz) ε hε, hM, fun a z hz t ht => ?_⟩
  have hd : Differentiable ℝ (fun s => density a (z, s)) :=
    ((density_smooth a).comp (contDiff_prodMk_right z)).differentiable (by norm_num)
  have h := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => hd s) (C := ∑ i, B i)
    (fun s hs => by
      rw [Real.norm_eq_abs, ← iteratedDeriv_one]
      exact hM a 1 (by norm_num) z hz s hs)
    (x := 0) (y := t) (by norm_num) ht
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, density_zero a hz] at h

/-- The spatial derivative of a step is the slope at the spatial derivatives. -/
private theorem fderiv_step {R : ℝ} {v : JoinContField} (hv : JoinContRegular R v)
    (c : Sph 3) {χ : E2 → ℝ} (hχ : ContDiff ℝ 2 χ) {x : E2} (hx : x ∈ joinContRegion R)
    (d : E2) (a : Fin 3) (τ : ℝ) :
    fderiv ℝ (joinContStep v c χ a τ) x d =
      slope a ((((c : Amb 3), v x, χ x), (fderiv ℝ v x d, fderiv ℝ χ x d)), τ) := by
  have hn : joinContRegion R ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds hx
  have he : joinContStep v c χ a τ =ᶠ[𝓝 x]
      fun y => curve a (((c : Amb 3), v y, χ y), τ) := by
    filter_upwards [hn] with y hy
    have h1 := curve_agrees c ⟨v y, by simpa using hv.2 y hy⟩ a (χ y) τ
    unfold joinContStep
    rw [dite_eq_left (hv.2 y hy)]
    exact h1.symm
  have dv : DifferentiableAt ℝ v x := (hv.1.contDiffAt hn).differentiableAt (by norm_num)
  have dχ : DifferentiableAt ℝ χ x := hχ.differentiable (by norm_num) x
  have dpath := ((hasFDerivAt_const (c : Amb 3) x).prodMk
    (dv.hasFDerivAt.prodMk dχ.hasFDerivAt)).prodMk (hasFDerivAt_const τ x)
  have dc := ((curve_smooth a 1).differentiable (by norm_num)
    (((c : Amb 3), v x, χ x), τ)).hasFDerivAt
  have h := dc.comp x dpath
  rw [he.fderiv_eq]
  exact DFunLike.congr_fun h.fderiv d

private theorem spin_tangent {R : ℝ} {v : JoinContField} (hv : JoinContRegular R v)
    {x : E2} (hx : x ∈ joinContRegion R) (d : E2) :
    inner ℝ (v x) (fderiv ℝ v x d) = 0 := by
  have hn : joinContRegion R ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds hx
  have dv : DifferentiableAt ℝ v x := (hv.1.contDiffAt hn).differentiableAt (by norm_num)
  have he : (fun y => ‖v y‖ ^ 2) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [hn] with y hy
    rw [hv.2 y hy, one_pow]
  have h := DFunLike.congr_fun
    (dv.hasFDerivAt.norm_sq.unique ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq he)) d
  simpa using h

/-- The three estimates for the densities at one point, in rescaled form. -/
private theorem taylor : JoinContTaylor.Stmt := by
  obtain ⟨A, M, hA, hM, hmean, hder, hlin⟩ := unit_bounds
  set K := 20 * (M + M ^ 2 + M ^ 3) with hK
  have hK0 : 0 ≤ K := by positivity
  set C := A + M + K + 2 * M + 1 with hC
  have hC0 : 0 < C := by linarith
  refine ⟨C, hC0, fun R v hv c χ hχ hχ01 x hx d => ?_⟩
  intro P κ f
  set w := fderiv ℝ v x d with hw
  set p : Params := ((c : Amb 3), v x, χ x) with hp
  set h : Amb 3 × ℝ := (w, κ) with hh
  set r := ‖h‖ with hr
  set u := r⁻¹ • h with hu
  set z := (p, u) with hz
  have hr0 : 0 ≤ r := norm_nonneg _
  have hru : r • u = h := by
    by_cases h0 : r = 0
    · rw [h0, zero_smul]
      exact (norm_eq_zero.mp h0).symm
    · exact smul_inv_smul₀ h0 h
  have hzS : z ∈ unitPairs := by
    refine ⟨⟨⟨c.property, by simpa using hv.2 x hx, hχ01 x⟩, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff]
      change ‖r⁻¹ • h‖ ≤ 1
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg hr0]
      exact inv_mul_le_one
    · change inner ℝ (v x) (r⁻¹ • w) = 0
      rw [inner_smul_right, spin_tangent hv hx d, mul_zero]
  have hf : f = fun a t => r ^ 2 * density a (z, t) := by
    funext a t
    rw [hz, ← density_smul, hru]
    exact congrArg (fun y => ‖y‖ ^ 2) (fderiv_step hv c hχ hx d a t)
  have hu1 : r • u.1 = w := congrArg Prod.fst hru
  have hP : P = r ^ 2 * ‖u.1‖ ^ 2 := by
    change ‖w‖ ^ 2 = _
    rw [← hu1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hP0 : 0 ≤ P := sq_nonneg _
  have hrP : r ^ 2 ≤ P + κ ^ 2 := by
    have e : r = max ‖w‖ ‖κ‖ := rfl
    change r ^ 2 ≤ ‖w‖ ^ 2 + κ ^ 2
    rcases max_cases ‖w‖ ‖κ‖ with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [e, hm]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [e, hm, Real.norm_eq_abs, sq_abs]
      exact le_add_of_nonneg_left (sq_nonneg _)
  refine ⟨fun ε hε => ?_, fun a τ hτ => ?_, fun hχ1 hκ η hη ε hε => ?_⟩
  · have e : joinMean f ε - P - ε ^ 2 / 6 * joinSecond f =
        r ^ 2 * (joinMean (fun a t => density a (z, t)) ε - ‖u.1‖ ^ 2 -
          ε ^ 2 / 6 * joinSecond (fun a t => density a (z, t))) := by
      rw [hf, mean_const_mul, second_const_mul, hP]
      ring
    rw [e, abs_mul, abs_of_nonneg (sq_nonneg r)]
    have hε3 : 0 ≤ ε ^ 3 := pow_nonneg hε.1 3
    calc
      _ ≤ r ^ 2 * (A * ε ^ 3) :=
        mul_le_mul_of_nonneg_left (hmean z hzS ε hε) (sq_nonneg r)
      _ = A * ε ^ 3 * r ^ 2 := by ring
      _ ≤ C * ε ^ 3 * (P + κ ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hε3) hrP (sq_nonneg r)
          (mul_nonneg hC0.le hε3)
  · have e : f a τ - P = r ^ 2 * (density a (z, τ) - ‖u.1‖ ^ 2) := by
      rw [hf, hP]
      ring
    rw [e, abs_mul, abs_of_nonneg (sq_nonneg r)]
    calc
      _ ≤ r ^ 2 * (M * |τ|) :=
        mul_le_mul_of_nonneg_left (hlin a z hzS τ hτ) (sq_nonneg r)
      _ = M * |τ| * r ^ 2 := by ring
      _ ≤ C * |τ| * (P + κ ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) hrP (sq_nonneg r)
          (mul_nonneg hC0.le (abs_nonneg _))
  · intro g
    have hrw : r = ‖w‖ := by
      change max ‖w‖ ‖κ‖ = ‖w‖
      rw [hκ, norm_zero, max_eq_left (norm_nonneg _)]
    have hsP : Real.sqrt P = r := by
      rw [hrw]
      exact Real.sqrt_sq (norm_nonneg _)
    have hg : g = fun a t => Real.sqrt (r ^ 2 * density a (z, t) + η) := by
      simp only [g, hf]
    by_cases h0 : r = 0
    · have hP00 : P = 0 := by rw [hP, h0]; ring
      have hg0 : g = fun _ _ => Real.sqrt η := by
        rw [hg, h0]
        funext a t
        rw [zero_pow two_ne_zero, zero_mul, zero_add]
      have e : joinMean g ε - Real.sqrt (P + η) - ε ^ 2 / 6 * joinSecond g = 0 := by
        rw [hg0, hP00, zero_add]
        simp [joinMean, joinSecond]
        ring
      rw [e, abs_zero, hsP, h0, mul_zero]
    have hu11 : ‖u.1‖ = 1 := by
      change ‖r⁻¹ • w‖ = 1
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg hr0, ← hrw]
      exact inv_mul_cancel₀ h0
    have hεC : ε * C ≤ 1 := (le_div_iff₀ hC0).mp hε.2
    have hε1 : ε ≤ 1 :=
      (le_mul_of_one_le_right hε.1 (by linarith : (1 : ℝ) ≤ C)).trans hεC
    have hMε : M * ε ≤ 1 / 2 := by
      have h2 : ε * (2 * M) ≤ ε * C :=
        mul_le_mul_of_nonneg_left (by linarith) hε.1
      nlinarith
    have hsub : Icc (-ε) ε ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (neg_le_neg hε1) hε1
    have hsm (a : Fin 3) : ContDiff ℝ 3 (fun t => density a (z, t)) :=
      (density_smooth a).comp (contDiff_prodMk_right z)
    have hrem (a : Fin 3) :
        |g a ε + g a (-ε) - 2 * Real.sqrt (P + η) - ε ^ 2 * deriv (deriv (g a)) 0| ≤
          K * r * ε ^ 3 := by
      have hlow : ∀ t ∈ Icc (-ε) ε, 1 / 2 ≤ density a (z, t) := by
        intro t ht
        have h1 := hlin a z hzS t (hsub ht)
        rw [hu11, one_pow] at h1
        have h2 : M * |t| ≤ M * ε := mul_le_mul_of_nonneg_left (abs_le.mpr ht) hM
        have h3 := (abs_le.mp h1).1
        linarith
      have hb := sqrt_symmetric_bound (hsm a) (fun t => sq_nonneg _) hr0 hη hε.1 hlow
        (M := M) (fun j hj t ht => hder a j hj z hzS t (hsub ht))
      have h00 : g a 0 = Real.sqrt (P + η) := by
        simp only [hg]
        rw [density_zero a hzS, hP]
      have hga : g a = fun t => Real.sqrt (r ^ 2 * density a (z, t) + η) := by
        rw [hg]
      rw [← h00, hga]
      exact hb
    rw [mean_identity, hsP, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have hs := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hrem a)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hε3 : 0 ≤ ε ^ 3 := pow_nonneg hε.1 3
    have hKC : K * r * ε ^ 3 ≤ C * ε ^ 3 * r := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hε3) hr0
    have hnn : 0 ≤ K * r * ε ^ 3 := mul_nonneg (mul_nonneg hK0 hr0) hε3
    refine (div_le_div_of_nonneg_right hs (by norm_num)).trans ?_
    push_cast
    linarith

end

end SigmaModel.JoinContTaylor

namespace SigmaModel

/-- A5, B and C2, replacing P2:L4162–4171. -/
theorem JoinContTaylor.proof : JoinContTaylor.Stmt := JoinContTaylor.taylor

end SigmaModel
