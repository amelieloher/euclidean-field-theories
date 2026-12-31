module

public import YMFlow.M456.Proofs.MovingMoments.Deriv

/-!
# l.movingmoments: the moments from the residual (13:291-295)

At one level, with the rooted variables `Z^{q,a}` of a cube `Y_r` (`Zq`): let `f` be a field of `ℤ⁴` supported
in `Y_r` with `Σ|f_e| ≤ Λ`, `𝖵 = Vf α^{-1/2} z r F` its field (13:264) with a divergence `g`, and
`‖g - Z^{q₀,a₀}‖₂ ≤ δ` (the residual (e.rootresidual), proved elsewhere). With `‖Z‖₆ ≤ B` (e.sixth) and the
bound `D` of (e.rootderivative), the derivative `W_i` of `Z^{(i)}` along `𝖵` is `⟨f_{p_i,ξ_i}, f⟩` up to
`ΛD` in `L³`, and the replacement of `Z^{(0)}` by `g` with the product rule gives the second and fourth
moments up to the errors of `Prob.moment_two`, `Prob.moment_four`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.MovingMoments

open YMFlow YMFlow.M456 YMFlow.Lib.Haar

variable {N : ℕ} {L : ℕ+}

theorem continuous_Zq (α : ℝ) (z : Pt (Torus L)) (r : ℕ) (q : Plaq ℤ) (a : LieIdx N) :
    Continuous (Zq α z r q a) :=
  IsSmooth.continuous (isSmooth_Zq α z r q a)

/-- `‖Z^{q,a}‖₆ ≤ ‖|Z_q|‖₆`. -/
theorem lpLe_Zq {μ : Measure (Field (Torus L) (SU N))} {α B : ℝ} {z : Pt (Torus L)} {r : ℕ} {q : Plaq ℤ}
    (h : LpLe μ 6 (fun U => ‖rootedPlaq α z r U (plaqAt z q)‖) B) (a : LieIdx N) :
    LpLe μ 6 (Zq α z r q a) B := by
  refine YMFlow.Lib.Misc.lpLe_of_le h (continuous_Zq α z r q a).aestronglyMeasurable fun U => ?_
  rw [abs_norm]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [(lieBasis N).orthonormal.1 a, mul_one]

theorem continuous_lieGrad_Fpxi (z : Pt (Torus L)) (r : ℕ) (p : Plaq (Torus L)) (ξ : Lie N)
    (e : Link (Torus L)) :
    Continuous (fun U : Field (Torus L) (SU N) => lieGrad (Fpxi z r p ξ) (rootedField z r U) e) := by
  have h : Continuous (HS.grad (Fpxi z r p ξ)) := continuous_grad (isSmooth_Fpxi z r p ξ)
  exact (continuous_apply e).comp (h.comp (YMFlow.Lib.Graphs.continuous_rootedField z r))

/-- (e.rootderivative) with the `ℓ¹` norm of `f` (13:276-279): `‖W - ⟨f_{q,a}, f⟩‖₃ ≤ Σ_e |f_e| D`. -/
theorem lpLe_Wq_sub {μ : Measure (Field (Torus L) (SU N))} {z : Pt (Torus L)} {r : ℕ} {q : Plaq ℤ}
    {a : LieIdx N} {f : Field ℤ (Lie N)} (hf : ∀ e, ¬ InBox r e → f e = 0) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ e ∈ YMFlow.Lib.Misc.boxLinks r, LpLe μ 3 (fun U => ‖lieGrad (Fpxi z r (plaqAt z q) (lieBasis N a))
      (rootedField z r U) (linkAt z e) - curlTest q e • lieBasis N a‖) D) :
    LpLe μ 3 (fun U => Wq z r q a f U - lieInner (testField q (lieBasis N a)) f)
      (∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ‖f e‖ * D) := by
  have e : (fun U => Wq z r q a f U - lieInner (testField q (lieBasis N a)) f) = fun U =>
      ∑ e ∈ YMFlow.Lib.Misc.boxLinks r, inner ℝ (lieGrad (Fpxi z r (plaqAt z q) (lieBasis N a)) (rootedField z r U)
        (linkAt z e) - curlTest q e • lieBasis N a) (f e) := by
    funext U
    rw [Wq, lieInner_eq_box _ _ hf, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [inner_sub_left]
    rfl
  rw [e]
  refine lpLe_sum (by norm_num) _ (fun e he => ?_) fun e _ => mul_nonneg (norm_nonneg _) hD0
  have hc := YMFlow.Lib.Misc.lpLe_const_mul (hD e he) ‖f e‖
  rw [abs_norm] at hc
  refine YMFlow.Lib.Misc.lpLe_of_le hc (((continuous_lieGrad_Fpxi z r _ _ _).sub continuous_const).inner
    continuous_const).aestronglyMeasurable fun U => ?_
  rw [abs_mul, abs_norm, abs_norm]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [mul_comm]

section Moments

variable {μ : Measure (Field (Torus L) (SU N))} [IsProbabilityMeasure μ]

/-- The data of the replacement at one level: the cube, the variables, the field `f`, a divergence `g` of
its field `𝖵`, and the bounds. -/
structure Repl (μ : Measure (Field (Torus L) (SU N))) (α : ℝ) (z : Pt (Torus L)) (r : ℕ) (q₀ : Plaq ℤ)
    (a₀ : LieIdx N) (f : Field ℤ (Lie N)) (g : Field (Torus L) (SU N) → ℝ) (B Λ D δ : ℝ) : Prop where
  hα : 0 < α
  hr : 1 ≤ r
  hL : 4 * r < (L : ℕ)
  hT : Sixth.TreeClaims N
  hB : 0 ≤ B
  hD0 : 0 ≤ D
  hδ : 0 ≤ δ
  hf : ∀ e, ¬ InBox r e → f e = 0
  hΛ : ∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ‖f e‖ ≤ Λ
  hZ : ∀ q, PlaqWithin (InCube 0 r) q → ∀ a, LpLe μ 6 (Zq α z r q a) B
  hD : ∀ q, PlaqWithin (InCube 0 r) q → ∀ a, ∀ e ∈ YMFlow.Lib.Misc.boxLinks r,
    LpLe μ 3 (fun U => ‖lieGrad (Fpxi z r (plaqAt z q) (lieBasis N a)) (rootedField z r U) (linkAt z e) -
      curlTest q e • lieBasis N a‖) D
  hdiv : HS.IsDivergence μ (Vf (Real.sqrt α)⁻¹ z r (torusF z r f)) g
  hres : LpLe μ 2 (fun U => g U - Zq α z r q₀ a₀ U) δ

theorem Repl.lpLe_W {α : ℝ} {z : Pt (Torus L)} {r : ℕ} {q₀ : Plaq ℤ} {a₀ : LieIdx N}
    {f : Field ℤ (Lie N)} {g : Field (Torus L) (SU N) → ℝ} {B Λ D δ : ℝ}
    (h : Repl μ α z r q₀ a₀ f g B Λ D δ) {q : Plaq ℤ} (hq : PlaqWithin (InCube 0 r) q) (a : LieIdx N)
    {c ε : ℝ} (hc : |lieInner (testField q (lieBasis N a)) f - c| ≤ ε) :
    LpLe μ 3 (fun U => Wq z r q a f U - c) (Λ * D + ε) := by
  have h1 := lpLe_Wq_sub h.hf h.hD0 (h.hD q hq a)
  have h2 : LpLe μ 3 (fun _ => lieInner (testField q (lieBasis N a)) f - c) ε :=
    lpLe_mono (lpLe_const _) hc
  have h3 := lpLe_add (by norm_num) h1 h2 (Finset.sum_nonneg fun e _ => mul_nonneg (norm_nonneg _) h.hD0)
    ((abs_nonneg _).trans hc)
  have e : (fun U => Wq z r q a f U - c) = (fun U => Wq z r q a f U -
      lieInner (testField q (lieBasis N a)) f) + fun _ => lieInner (testField q (lieBasis N a)) f - c := by
    funext U
    simp only [Pi.add_apply]
    ring
  rw [e]
  refine lpLe_mono h3 (add_le_add_left ?_ _)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right h.hΛ h.hD0

omit [IsProbabilityMeasure μ] in
/-- The integration by parts for one factor (13:291). -/
theorem Repl.ibp_one {α : ℝ} {z : Pt (Torus L)} {r : ℕ} {q₀ : Plaq ℤ} {a₀ : LieIdx N}
    {f : Field ℤ (Lie N)} {g : Field (Torus L) (SU N) → ℝ} {B Λ D δ : ℝ}
    (h : Repl μ α z r q₀ a₀ f g B Λ D δ) {q : Plaq ℤ} (hq : PlaqWithin (InCube 0 r) q) (a : LieIdx N) :
    ∫ U, g U * Zq α z r q a U ∂μ = ∫ U, Wq z r q a f U ∂μ := by
  have := integral_mul_div h.hdiv (isSmooth_Zq α z r q a) (fun g' hg' W =>
    Zq_gauge h.hT h.hr h.hL hq α a g' hg' W)
  rw [show (fun U => g U * Zq α z r q a U) = fun U => Zq α z r q a U * g U from
    funext fun U => mul_comm _ _, this]
  congr 1
  funext U
  exact vDeriv_Zq h.hα z r q a f U

omit [IsProbabilityMeasure μ] in
/-- The integration by parts for three factors and the product rule (13:291). -/
theorem Repl.ibp_three {α : ℝ} {z : Pt (Torus L)} {r : ℕ} {q₀ : Plaq ℤ} {a₀ : LieIdx N}
    {f : Field ℤ (Lie N)} {g : Field (Torus L) (SU N) → ℝ} {B Λ D δ : ℝ}
    (h : Repl μ α z r q₀ a₀ f g B Λ D δ) {q : Fin 4 → Plaq ℤ} (hq : ∀ i, PlaqWithin (InCube 0 r) (q i))
    (a : Fin 4 → LieIdx N) :
    ∫ U, g U * (Zq α z r (q 1) (a 1) U * Zq α z r (q 2) (a 2) U * Zq α z r (q 3) (a 3) U) ∂μ =
      ∫ U, (Wq z r (q 1) (a 1) f U * (Zq α z r (q 2) (a 2) U * Zq α z r (q 3) (a 3) U) +
        Wq z r (q 2) (a 2) f U * (Zq α z r (q 1) (a 1) U * Zq α z r (q 3) (a 3) U) +
        Wq z r (q 3) (a 3) f U * (Zq α z r (q 1) (a 1) U * Zq α z r (q 2) (a 2) U)) ∂μ := by
  set Z := fun i => Zq (N := N) α z r (q i) (a i)
  have hs : ∀ i, HS.IsSmooth (Z i) := fun i => isSmooth_Zq α z r (q i) (a i)
  have hinv : ∀ i, ∀ g' : Gauge (Torus L) N, g' z = 1 → ∀ W, Z i (gaugeAct g' W) = Z i W :=
    fun i g' hg' W => Zq_gauge h.hT h.hr h.hL (hq i) α (a i) g' hg' W
  have hs3 : HS.IsSmooth (fun V => Z 1 V * Z 2 V * Z 3 V) :=
    isSmooth_mul (isSmooth_mul (hs 1) (hs 2)) (hs 3)
  have := integral_mul_div h.hdiv hs3 (fun g' hg' W => by simp only [hinv _ g' hg' W])
  rw [show (fun U => g U * (Z 1 U * Z 2 U * Z 3 U)) = fun U => (Z 1 U * Z 2 U * Z 3 U) * g U from
    funext fun U => mul_comm _ _, this]
  congr 1
  funext U
  rw [vDeriv_mul (isSmooth_mul (hs 1) (hs 2)) (hs 3), vDeriv_mul (hs 1) (hs 2)]
  have hW : ∀ i, HS.vDeriv (Z i) (rootedField z r U) ((Real.sqrt α)⁻¹ • torusF z r f) =
      Wq z r (q i) (a i) f U := fun i => vDeriv_Zq h.hα z r (q i) (a i) f U
  have hR : ∀ i, Z i (rootedField z r U) = Z i U := fun i => Zq_rooted h.hT h.hr h.hL (hq i) α (a i) U
  rw [hW, hW, hW, hR, hR, hR]
  ring

/-- The second moment (13:291-295, `l = 2`): `|E[Z^{(0)}Z^{(1)}] - c| ≤ δB + ΛD + ε` if
`|⟨f_{q₁,a₁}, f⟩ - c| ≤ ε`. -/
theorem Repl.moment_two {α : ℝ} {z : Pt (Torus L)} {r : ℕ} {q₀ : Plaq ℤ} {a₀ : LieIdx N}
    {f : Field ℤ (Lie N)} {g : Field (Torus L) (SU N) → ℝ} {B Λ D δ : ℝ}
    (h : Repl μ α z r q₀ a₀ f g B Λ D δ) (hq₀ : PlaqWithin (InCube 0 r) q₀) {q₁ : Plaq ℤ}
    (hq₁ : PlaqWithin (InCube 0 r) q₁) (a₁ : LieIdx N) {c ε : ℝ}
    (hc : |lieInner (testField q₁ (lieBasis N a₁)) f - c| ≤ ε) (hε : 0 ≤ ε) (hΛ : 0 ≤ Λ) :
    |∫ U, Zq α z r q₀ a₀ U * Zq α z r q₁ a₁ U ∂μ - c| ≤ δ * B + (Λ * D + ε) :=
  MovingMoments.moment_two h.hB h.hδ (add_nonneg (mul_nonneg hΛ h.hD0) hε) (h.hZ q₀ hq₀ a₀)
    (h.hZ q₁ hq₁ a₁) h.hres (h.lpLe_W hq₁ a₁ hc) (h.ibp_one hq₁ a₁)

/-- The fourth moment (13:291-295, `l = 4`). -/
theorem Repl.moment_four {α : ℝ} {z : Pt (Torus L)} {r : ℕ} {f : Field ℤ (Lie N)}
    {g : Field (Torus L) (SU N) → ℝ} {B Λ D δ : ℝ} {q : Fin 4 → Plaq ℤ} {a : Fin 4 → LieIdx N}
    (h : Repl μ α z r (q 0) (a 0) f g B Λ D δ) (hq : ∀ i, PlaqWithin (InCube 0 r) (q i)) {c : Fin 4 → ℝ}
    {ε : ℝ} (hc : ∀ i, |lieInner (testField (q i) (lieBasis N (a i))) f - c i| ≤ ε) (hε : 0 ≤ ε)
    (hΛ : 0 ≤ Λ) :
    |∫ U, Zq α z r (q 0) (a 0) U * (Zq α z r (q 1) (a 1) U * Zq α z r (q 2) (a 2) U *
        Zq α z r (q 3) (a 3) U) ∂μ -
      (c 1 * ∫ U, Zq α z r (q 2) (a 2) U * Zq α z r (q 3) (a 3) U ∂μ +
        c 2 * ∫ U, Zq α z r (q 1) (a 1) U * Zq α z r (q 3) (a 3) U ∂μ +
        c 3 * ∫ U, Zq α z r (q 1) (a 1) U * Zq α z r (q 2) (a 2) U ∂μ)| ≤
      δ * B ^ 3 + 3 * ((Λ * D + ε) * B ^ 2) :=
  MovingMoments.moment_four (Z := fun i => Zq α z r (q i) (a i)) (W := fun i => Wq z r (q i) (a i) f)
    h.hB h.hδ (add_nonneg (mul_nonneg hΛ h.hD0) hε) (fun i => h.hZ (q i) (hq i) (a i)) h.hres
    (fun i => h.lpLe_W (hq i) (a i) (hc i)) (h.ibp_three hq a)

end Moments

end YMFlow.M456.Proofs.MovingMoments
