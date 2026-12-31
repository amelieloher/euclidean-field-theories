module

public import SigmaModel.Statements.Compact.MinimumForce
public import SigmaModel.Proofs.Compact.Quartic.Taylor
public import SigmaModel.Proofs.Compact.Force.Decomposition

/-!
# CompactMinimumForce (P2:L1029–1047)

Mixed quadratic cancellation and exponentially localized Hessian bounds in the
moving tangent coordinates of the conditional minimum.
-/

public section

open Filter ContinuousLinearMap
open scoped Matrix Topology

namespace SigmaModel.CompactForce

open Compact Bg.PathGeometry

noncomputable section

private theorem chart_mono {R n : ℕ} {a b : ℝ} (h : a ≤ b)
    {q : Config (Site R R) n} (hq : q ∈ chart a) : q ∈ chart b :=
  fun e => (hq e).trans_le h

private theorem four_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ f₃ f₄ : E → ℝ} {z : E}
    (h₁ : ContDiffAt ℝ 2 f₁ z) (h₂ : ContDiffAt ℝ 2 f₂ z)
    (h₃ : ContDiffAt ℝ 2 f₃ z) (h₄ : ContDiffAt ℝ 2 f₄ z) (c : ℝ) (v : E) :
    fderiv ℝ (fun t => f₁ t + f₂ t + f₃ t + f₄ t + c) z v =
      fderiv ℝ f₁ z v + fderiv ℝ f₂ z v + fderiv ℝ f₃ z v + fderiv ℝ f₄ z v := by
  rw [fderiv_fun_add (((h₁.add h₂).add h₃).add h₄ |>.differentiableAt (by decide))
    (differentiableAt_const c), fderiv_fun_const, Pi.zero_apply, add_zero,
    fderiv_fun_add ((h₁.add h₂).add h₃ |>.differentiableAt (by decide))
      (h₄.differentiableAt (by decide)),
    fderiv_fun_add (h₁.add h₂ |>.differentiableAt (by decide)) (h₃.differentiableAt (by decide)),
    fderiv_fun_add (h₁.differentiableAt (by decide)) (h₂.differentiableAt (by decide))]
  simp

private theorem four_second {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ f₃ f₄ : E → ℝ} {z : E}
    (h₁ : ContDiffAt ℝ 2 f₁ z) (h₂ : ContDiffAt ℝ 2 f₂ z)
    (h₃ : ContDiffAt ℝ 2 f₃ z) (h₄ : ContDiffAt ℝ 2 f₄ z) (c : ℝ) (v w : E) :
    iteratedFDeriv ℝ 2 (fun t => f₁ t + f₂ t + f₃ t + f₄ t + c) z ![v,w] =
      iteratedFDeriv ℝ 2 f₁ z ![v,w] + iteratedFDeriv ℝ 2 f₂ z ![v,w] +
      iteratedFDeriv ℝ 2 f₃ z ![v,w] + iteratedFDeriv ℝ 2 f₄ z ![v,w] := by
  have hs := (((h₁.add h₂).add h₃).add h₄).add (contDiffAt_const (c := c))
  rw [second_apply_eq hs]
  have he : (fun t => fderiv ℝ (fun s => f₁ s + f₂ s + f₃ s + f₄ s + c) t w) =ᶠ[𝓝 z]
      (fun t => fderiv ℝ f₁ t w + fderiv ℝ f₂ t w + fderiv ℝ f₃ t w + fderiv ℝ f₄ t w) := by
    filter_upwards [h₁.eventually (by decide), h₂.eventually (by decide),
      h₃.eventually (by decide), h₄.eventually (by decide)] with t ht₁ ht₂ ht₃ ht₄
    exact four_first ht₁ ht₂ ht₃ ht₄ c w
  rw [he.fderiv_eq]
  have hd₁ := ((h₁.fderiv_right (m := 1) (by decide)).differentiableAt
    (by decide)).clm_apply (differentiableAt_const w)
  have hd₂ := ((h₂.fderiv_right (m := 1) (by decide)).differentiableAt
    (by decide)).clm_apply (differentiableAt_const w)
  have hd₃ := ((h₃.fderiv_right (m := 1) (by decide)).differentiableAt
    (by decide)).clm_apply (differentiableAt_const w)
  have hd₄ := ((h₄.fderiv_right (m := 1) (by decide)).differentiableAt
    (by decide)).clm_apply (differentiableAt_const w)
  have hd := (((hd₁.hasFDerivAt.add hd₂.hasFDerivAt).add
    hd₃.hasFDerivAt).add hd₄.hasFDerivAt).fderiv
  have hd' : fderiv ℝ (fun t => fderiv ℝ f₁ t w + fderiv ℝ f₂ t w +
      fderiv ℝ f₃ t w + fderiv ℝ f₄ t w) z = _ := hd
  rw [hd']
  simp only [add_apply]
  rw [← second_apply_eq h₁, ← second_apply_eq h₂,
    ← second_apply_eq h₃, ← second_apply_eq h₄]

private theorem predict_pole {g : Grid} {n : ℕ} {φ : ℝ → ℝ}
    {K : Matrix g.X g.X ℝ} {V : Config g.Y n} {T : Config g.X n}
    (hT : ∀ x, (T x : Amb n) = g.T φ K V x) (hp : ∀ x, 3 / 4 < ‖g.predict φ K V x‖) :
    ∀ x, g.predict φ K V x = ‖g.predict φ K V x‖ • (T x : Amb n) := by
  intro x
  rw [hT, Grid.T, hat, smul_smul, mul_inv_cancel₀ (by linarith [hp x]), one_smul]

private theorem quartic_first_extract {R n : ℕ} [NeZero R]
    {F : Config (Site R R) n → ℝ} {q : Config (Site R R) n} {D τ η : ℝ}
    (hD : 0 ≤ D) (hτ : 0 ≤ τ) (hη : 0 ≤ η)
    (h : ∀ (I : Fin 1 → Site R R) (v : Fin 1 → Amb n), (∀ j, ‖v j‖ ≤ 1) →
      |jet F q I v| ≤ D * τ ^ 3 * Real.exp (-η * diameter I)) :
    ∀ x v, ‖v‖ ≤ 1 → |jet F q ![x] ![v]| ≤ D * τ ^ 3 := by
  intro x v hv
  refine (h ![x] ![v] (by intro j; fin_cases j; exact hv)).trans ?_
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity)))

private theorem quartic_second_extract {g : Grid} {n : ℕ}
    {F : Config g.X n → ℝ} {q : Config g.X n} {D τ η : ℝ}
    (hD : 0 ≤ D) (hη : 0 ≤ η)
    (h : ∀ (I : Fin 2 → g.X) (v : Fin 2 → Amb n), (∀ j, ‖v j‖ ≤ 1) →
      |jet F q I v| ≤ D * τ ^ 2 * Real.exp (-η * diameter I)) :
    ∀ x y v w, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      |jet F q ![x,y] ![v,w]| ≤ D * τ ^ 2 * Real.exp (-η * siteDist x y) := by
  intro x y v w hv hw
  refine (h ![x,y] ![v,w] (by intro j; fin_cases j <;> assumption)).trans ?_
  have hd : siteDist x y ≤ diameter (![x,y] : Fin 2 → g.X) := by
    simpa using CompactQuartic.dist_le_diameter (![x,y] : Fin 2 → g.X) 0 1
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    exact mul_le_mul_of_nonpos_left (by exact_mod_cast hd) (neg_nonpos.mpr hη))) (by positivity)


private theorem prediction_data {n : ℕ} {g : Grid} {φ : ℝ → ℝ}
    {T : Config g.X n} {V : Config g.Y n} {K : Matrix g.X g.X ℝ}
    {τ Bp Ba η csp : ℝ} (hBp : 0 < Bp) (hBa : 0 < Ba)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hη' : η ≤ csp)
    (hφ : IsBump φ) (hK : K.transpose = K)
    (hV : V ∈ chart (8 * τ)) (hT : ∀ x, (T x : Amb n) = g.T φ K V x)
    (hp : ∀ x, 3 / 4 < ‖g.predict φ K V x‖)
    (hrad : ∀ x, ‖g.predict φ K V x - (V (g.index x) : Amb n)‖ ≤ Bp * (8 * τ) ∧
      |‖g.predict φ K V x‖ - 1| ≤ Bp * (8 * τ) ^ 2)
    (hQ : ∀ Y, ∑ x, g.Q φ Y x = 1)
    (hrow : ∀ x, ∑ y, |g.A φ K x y| * (1 + siteDist (g.index x) (g.index y) : ℝ) ≤ Ba)
    (hentry : ∀ x y, |g.A φ K x y| * (1 + siteDist (g.index x) (g.index y) : ℝ) ≤
      Ba * Real.exp (-csp * siteDist (g.index x) (g.index y))) :
    let B := 1 + Ba + 144 * Bp + 8
    QuadraticData g (g.A φ K) T (g.predict φ K V) τ B η ∧ NoiseData g φ T V τ B := by
  intro B
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hpole := predict_pole hT hp
  have hnear (x : g.X) : ‖(T x : Amb n) - (V (g.index x) : Amb n)‖ ≤ 72 * Bp * τ := by
    have hh : (T x : Amb n) - g.predict φ K V x =
        (1 - ‖g.predict φ K V x‖) • (T x : Amb n) := by
      nth_rw 1 [hpole x]
      simp [sub_smul]
    have hd' := (hrad x).2
    have hlin := (hrad x).1
    calc
      _ ≤ ‖(T x : Amb n) - g.predict φ K V x‖ +
          ‖g.predict φ K V x - (V (g.index x) : Amb n)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by
        rw [hh, norm_smul, Real.norm_eq_abs, abs_sub_comm 1,
          show ‖(T x : Amb n)‖ = 1 by simp, mul_one]
        nlinarith [mul_nonneg (mul_nonneg hBp.le hτ.le) (sub_nonneg.mpr hτ1)]
  have HQ : QuadraticData g (g.A φ K) T (g.predict φ K V) τ B η := by
    refine ⟨hτ, hτ1, hB, precision_symmetric g φ K hK, hpole, ?_, ?_, ?_, ?_⟩
    · intro x
      have h := (hrad x).2
      dsimp [B]
      nlinarith [mul_nonneg hBa.le (sq_nonneg τ), mul_nonneg hBp.le (sq_nonneg τ)]
    · intro x y
      have hch := chord_dist (q := V) (fun e => (hV e).le) (g.index y) (g.index x)
      rw [Bg.PathGeometry.dist_comm (g.index y) (g.index x)] at hch
      have hy := hnear y
      rw [norm_sub_rev] at hy
      calc
        _ ≤ ‖(T x : Amb n) - (V (g.index x) : Amb n)‖ +
            ‖(V (g.index x) : Amb n) - (V (g.index y) : Amb n)‖ +
            ‖(V (g.index y) : Amb n) - (T y : Amb n)‖ := by
          have := norm_sub_le_norm_sub_add_norm_sub (T x : Amb n)
            (V (g.index x) : Amb n) (T y : Amb n)
          have := norm_sub_le_norm_sub_add_norm_sub (V (g.index x) : Amb n)
            (V (g.index y) : Amb n) (T y : Amb n)
          linarith
        _ ≤ _ := by
          have hs' := add_le_add (add_le_add (hnear x) hch) hy
          refine hs'.trans ?_
          dsimp [B]
          nlinarith [mul_nonneg hBa.le hτ.le, mul_nonneg (mul_nonneg hBa.le hτ.le)
            (Nat.cast_nonneg (siteDist (g.index x) (g.index y))),
            mul_nonneg (mul_nonneg hBp.le hτ.le)
              (Nat.cast_nonneg (siteDist (g.index x) (g.index y)))]
    · intro x
      exact (hrow x).trans (by dsimp [B]; linarith)
    · intro x y
      refine (hentry x y).trans ?_
      apply mul_le_mul (by dsimp [B]; linarith) _ (Real.exp_nonneg _) (by positivity)
      exact Real.exp_le_exp.mpr (by
        exact mul_le_mul_of_nonneg_right (neg_le_neg (hη')) (by positivity))
  have HN : NoiseData g φ T V τ B :=
    ⟨hτ, hτ1, hB, hφ, hQ, fun x => (hnear x).trans (by dsimp [B]; nlinarith)⟩
  exact ⟨HQ, HN⟩

private structure ForceData {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (T : Config g.X n)
    (V : Config g.Y n) (K : Matrix g.X g.X ℝ) (U : Config g.X n → ℝ)
    (τ B η ηr Dr : ℝ) : Prop where
  quad : QuadraticData g (g.A φ K) T (g.predict φ K V) τ B η
  noise : NoiseData g φ T V τ B
  small : (B + 1) ^ 2 * τ ^ 2 ≤ 1 / 2
  Ksym : K.transpose = K
  AP : g.A φ K * g.P φ K = (g.Q φ).transpose
  domain : ∀ z : TangentCoords T, (∀ x, ‖z x‖ ≤ τ / 32) →
    ∃ q : Config g.X n, (∀ x, (q x : Amb n) = movingChart z x) ∧ q ∈ chart τ ∧
      ∀ Y, g.mean φ q Y ≠ 0
  smooth : ∀ q : Config g.X n, q ∈ chart τ →
    ContDiffAt ℝ 2 (normalizedExtension (remainder K U)) (fun x => (q x : Amb n))
  first : ∀ q : Config g.X n, q ∈ chart τ →
    ∀ x v, ‖v‖ ≤ 1 → |jet (remainder K U) q ![x] ![v]| ≤ Dr * τ ^ 3
  second : ∀ q : Config g.X n, q ∈ chart τ →
    ∀ x y v w, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      |jet (remainder K U) q ![x,y] ![v,w]| ≤ Dr * τ ^ 2 * Real.exp (-ηr * siteDist x y)

private theorem local_terms {n : ℕ} {g : Grid} {φ : ℝ → ℝ} {T : Config g.X n}
    {V : Config g.Y n} {K : Matrix g.X g.X ℝ} {U : Config g.X n → ℝ}
    {τ B η ηr Dr : ℝ} (H : ForceData g φ T V K U τ B η ηr Dr)
    (b : ℝ) (z : TangentCoords T) (hz : ∀ x, ‖z x‖ ≤ τ / 32) :
    let F := remainder K U
    let R := normalizedExtension F ∘ movingChart (T := T)
    let Q := ambientQuadratic (g.A φ K) ∘ shiftedGraph T (g.predict φ K V)
    let N := noiseRemainder T φ V
    let A := areaTerm T b
    let c := (∑ Y, ‖(V Y : Amb n)‖ ^ 2 / 2) -
      ambientQuadratic (g.A φ K) (g.predict φ K V)
    ∃ q : Config g.X n, (∀ x, (q x : Amb n) = movingChart z x) ∧ q ∈ chart τ ∧
      ContDiffAt ℝ 2 (normalizedExtension F) (movingChart z) ∧
      ContDiffAt ℝ 2 R z ∧ ContDiffAt ℝ 2 Q z ∧ ContDiffAt ℝ 2 N z ∧
      ContDiffAt ℝ 2 A z ∧
      g.W φ b U V (T := T) =ᶠ[𝓝 z] (fun t => R t + Q t + N t + A t + c) := by
  dsimp only
  obtain ⟨q, hq, hchart, hmean⟩ := H.domain z hz
  have he : movingChart z = fun x => (q x : Amb n) := (funext hq).symm
  have hsF : ContDiffAt ℝ 2 (normalizedExtension (remainder K U)) (movingChart z) :=
    he ▸ H.smooth q hchart
  have hzs (i : g.X) : ‖z i‖ < 1 := by linarith [hz i, H.quad.τ_le]
  refine ⟨q, hq, hchart, hsF, hsF.comp z (graph_smooth hzs),
    (ambientQuadratic_smooth _).contDiffAt.comp z (shiftedGraph_smooth z hzs),
    noiseRemainder_smooth H.noise H.small z hz,
    areaTerm_smooth b z (fun i => by linarith [hz i, H.quad.τ_le]), ?_⟩
  apply W_decomposition_germ H.Ksym H.AP z hzs
  intro Y
  rw [graphMean_eq_mean hq]
  exact hmean Y

private theorem combined_force {n : ℕ} {g : Grid} {φ : ℝ → ℝ} {T : Config g.X n}
    {V : Config g.Y n} {K : Matrix g.X g.X ℝ} {U : Config g.X n → ℝ}
    {τ B η ηr Dr : ℝ} (H : ForceData g φ T V K U τ B η ηr Dr)
    {M : ℝ} (hM : 0 < M) (hnoise : ∀ u : ℝ × ℝ, ‖u‖ ≤ 1 / 2 →
      ‖fderiv ℝ noiseCorrection u‖ ≤ M * ‖u‖)
    (b : ℝ) (x : g.X) (v : Bg.SpinTangent (T x)) (hv : ‖v‖ ≤ 1) :
    |fderiv ℝ (g.W φ b U V (T := T)) 0 (Pi.single x v)| ≤
      (Dr + B ^ 3 + M * (B + 1) ^ 2 * (4 * B + 4)) * τ ^ 3 := by
  have ht := H.quad.τ_pos
  have hz0 (i : g.X) : ‖(0 : TangentCoords T) i‖ ≤ τ / 32 := by
    simp only [Pi.zero_apply, norm_zero]
    positivity
  obtain ⟨q, hq, hqc, hsF, hR, hQ, hN, hA, hW⟩ := local_terms H b 0 hz0
  have hqT : q = T := by
    funext i
    apply Subtype.ext
    simpa [movingChart, Bg.spinGraphChart] using hq i
  subst q
  have he : movingChart (T := T) 0 = fun x => (T x : Amb n) := by
    funext i
    simp [movingChart, Bg.spinGraphChart]
  have h₁ := remainder_force (he ▸ hsF) (H.first T hqc) x v hv
  have h₂ := quadratic_force H.quad x v hv
  have h₃ := noiseRemainder_force H.noise H.small hM hnoise 0 hz0 x v hv
  have h₄ := areaTerm_force (T := T) b x v
  rw [hW.fderiv_eq, four_first hR hQ hN hA, h₄, add_zero]
  exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans
    ((add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring)))

private theorem combined_hessian {n : ℕ} {g : Grid} {φ : ℝ → ℝ} {T : Config g.X n}
    {V : Config g.Y n} {K : Matrix g.X g.X ℝ} {U : Config g.X n → ℝ}
    {τ B η ηr Dr : ℝ} (H : ForceData g φ T V K U τ B η ηr Dr)
    (hg : g.Legal) (hη : 0 ≤ η) (hη' : η ≤ ηr) (hDr : 0 ≤ Dr)
    {M Ma : ℝ} (hM : 0 < M) (hnoise : ∀ u : ℝ × ℝ, ‖u‖ ≤ 1 / 2 →
      ‖fderiv ℝ noiseCorrection u‖ ≤ M * ‖u‖ ∧ ‖fderiv ℝ (fderiv ℝ noiseCorrection) u‖ ≤ M)
    (hMa : 0 < Ma) (harea : ∀ u : Amb n, ‖u‖ ≤ 1 / 2 →
      ‖fderiv ℝ (fderiv ℝ areaScalar) u‖ ≤ Ma)
    {b : ℝ} (hb : 0 < b) (z : TangentCoords T) (hz : ∀ x, ‖z x‖ ≤ τ / 32)
    (x y : g.X) (v : Bg.SpinTangent (T x)) (w : Bg.SpinTangent (T y))
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    |iteratedFDeriv ℝ 2 (g.W φ b U V (T := T)) z ![Pi.single x v, Pi.single y w] -
      g.A φ K x y * inner ℝ (v : Amb n) (w : Amb n)| ≤
      ((8 * Dr + 5 * B * (2 * B + 1) + M * ((4 * B + 4) ^ 2 + 16 * (B + 1) ^ 2)) * τ ^ 2 +
        Ma * b⁻¹) * Real.exp (-η * siteDist (g.index x) (g.index y)) := by
  obtain ⟨q, hq, hqc, hsF, hR, hQ, hN, hA, hW⟩ := local_terms H b z hz
  have h₁ := remainder_hessian hq hsF hDr H.quad.τ_pos H.quad.τ_le hz (H.first q hqc)
    (H.second q hqc) x y v w hv hw
  have h₂ := quadratic_hessian H.quad z hz x y v w hv hw
  have h₃ := noiseRemainder_hessian H.noise H.small hM hnoise z hz x y v w hv hw (η := η)
  have h₄ := areaTerm_hessian hMa harea hb z (fun i => by linarith [hz i, H.quad.τ_le])
    x y v w hv hw η
  have hdist := index_dist_le g hg x y
  have hexp : Real.exp (-ηr * siteDist x y) ≤
      Real.exp (-η * siteDist (g.index x) (g.index y)) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul hη' (show
      (siteDist (g.index x) (g.index y) : ℝ) ≤ siteDist x y by exact_mod_cast hdist)
      (Nat.cast_nonneg _) (hη.trans hη')
    linarith
  have h₁' := h₁.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  rw [iteratedFDeriv_two_apply, hW.fderiv.fderiv_eq (𝕜 := ℝ),
    ← iteratedFDeriv_two_apply, four_second hR hQ hN hA]
  rw [show ∀ a b c d e : ℝ, a + b + c + d - e = a + (b - e) + c + d by intros; ring]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans
    ((add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_))
  exact (add_le_add (add_le_add (add_le_add h₁' h₂) h₃) h₄).trans_eq (by ring)

end
end SigmaModel.CompactForce

namespace SigmaModel

open Compact CompactForce

noncomputable section

theorem CompactMinimumForce.proof : CompactMinimumForce.Stmt := by
  intro n hn φ hφ cstar Cstar csp hcstar hCstar hcsp L hL C rate hC hrate
  obtain ⟨Dr, ηr, τr, hDr, hηr, hτr, hτr1, hquartic⟩ :=
    CompactQuarticJets.proof n hn C rate Cstar csp hC hrate hCstar hcsp
  obtain ⟨Bp, hBp, hpred⟩ := predict_radial (n := n) (φ := φ) hcstar hCstar
  obtain ⟨Ba, hBa, hprec⟩ := precision_bounds hφ hCstar hcsp
  obtain ⟨M, hM, hnoise⟩ := noiseCorrection_uniform
  obtain ⟨Ma, hMa, harea⟩ := areaScalar_bound n
  let B := 1 + Ba + 144 * Bp + 8
  have hB : 1 ≤ B := by dsimp [B]; linarith
  let η := min ηr csp
  have hη : 0 < η := lt_min hηr hcsp
  let τ₀ := min τr (min (1 / 2) (2 * (B + 1))⁻¹)
  have hτ₀ : 0 < τ₀ := by dsimp [τ₀]; positivity
  have hτ₀' : τ₀ < 1 := (min_le_left _ _).trans_lt hτr1
  let D := 1 + Dr + B ^ 3 + M * (B + 1) ^ 2 * (4 * B + 4) +
    8 * Dr + 5 * B * (2 * B + 1) + M * ((4 * B + 4) ^ 2 + 16 * (B + 1) ^ 2) + Ma
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, η, τ₀, hD, hη, hτ₀, hτ₀', ?_⟩
  intro τ hτ hτ₀le b hb g I hg hgL hU hK hquad hP hProw hAP hdom V hV T hT
  have hτr' : τ ≤ τr := hτ₀le.trans (min_le_left _ _)
  have hτ1 : τ ≤ 1 := hτ₀le.trans hτ₀'.le
  have hb' : 0 < b := (by positivity : 0 < (τ ^ 2)⁻¹).trans_le hb
  have hs : (B + 1) ^ 2 * τ ^ 2 ≤ 1 / 2 := by
    have hle : τ ≤ (2 * (B + 1))⁻¹ :=
      hτ₀le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h₁ := mul_le_mul_of_nonneg_right hle (show 0 ≤ 2 * (B + 1) by positivity)
    rw [inv_mul_cancel₀ (by positivity : 2 * (B + 1) ≠ 0)] at h₁
    have h₂ : (B + 1) * τ ≤ 1 / 2 := by nlinarith
    have h₃ := pow_le_pow_left₀ (by positivity : 0 ≤ (B + 1) * τ) h₂ 2
    rw [mul_pow] at h₃
    nlinarith
  obtain ⟨hp, hd⟩ := hdom V hV
  have hz0 (x : g.X) : ‖(0 : TangentCoords T) x‖ ≤ τ / 32 := by
    simp only [Pi.zero_apply, norm_zero]
    positivity
  obtain ⟨q₀, hq₀, hq₀chart, hmean₀⟩ := hd T hT 0 hz0
  have hq₀T : q₀ = T := by
    funext x
    apply Subtype.ext
    simpa [movingChart, Bg.spinGraphChart] using hq₀ x
  subst q₀
  have hQ (Y : g.Y) : ∑ x, g.Q φ Y x = 1 :=
    Q_sum_of_mean_ne T Y (norm_ne_zero_iff.mp (by linarith [hmean₀ Y]))
  have hR : 3 ≤ g.fine := by obtain ⟨hco, hL', hle, _, _⟩ := hg; nlinarith
  have hrad := hpred g I.K hProw hP (8 * τ) (by positivity) V (fun e => (hV e).le)
  obtain ⟨hrow, hentry⟩ := hprec g I.K hg hQ hquad.2.2.2
  obtain ⟨HQ, HN⟩ := prediction_data hBp hBa hτ hτ1 (min_le_right ηr csp)
    hφ hquad.1 hV hT hp hrad hQ hrow hentry
  have hjet := (hquartic g.fine hR τ hτ hτr' I.U I.K hU hK hquad.2.2.2).1
  let F := remainder I.K I.U
  have hfirst (q : Config g.X n) (hq : q ∈ chart τ) :
      ∀ x v, ‖v‖ ≤ 1 → |jet F q ![x] ![v]| ≤ Dr * τ ^ 3 :=
    quartic_first_extract hDr.le hτ.le hηr.le
      (by
        intro J v hv
        simpa only [Nat.reduceSub] using (hjet q hq τ hτ.le le_rfl
          (fun e => (hq e).le) 1 (by decide) (by decide) J v hv))
  have hsecond (q : Config g.X n) (hq : q ∈ chart τ) :
      ∀ x y v w, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
        |jet F q ![x,y] ![v,w]| ≤ Dr * τ ^ 2 * Real.exp (-ηr * siteDist x y) :=
    quartic_second_extract hDr.le hηr.le
      (by
        intro J v hv
        simpa only [Nat.reduceSub] using (hjet q hq τ hτ.le le_rfl
          (fun e => (hq e).le) 2 (by decide) (by decide) J v hv))
  have H : ForceData g φ T V I.K I.U τ B η ηr Dr := by
    refine ⟨HQ, HN, hs, hquad.1, hAP, ?_, ?_, hfirst, hsecond⟩
    · intro z hz
      obtain ⟨q, hq, hchart, hm⟩ := hd T hT z hz
      exact ⟨q, hq, chart_mono (by linarith) hchart,
        fun Y => norm_ne_zero_iff.mp (by linarith [hm Y])⟩
    · intro q hq
      exact normalized_remainder_smooth hU hq
  have hDF : Dr + B ^ 3 + M * (B + 1) ^ 2 * (4 * B + 4) ≤ D := by
    have hnon : 0 ≤ 8 * Dr + 5 * B * (2 * B + 1) +
      M * ((4 * B + 4) ^ 2 + 16 * (B + 1) ^ 2) := by positivity
    dsimp [D]
    linarith only [hnon, hMa]
  let Hcoef := 8 * Dr + 5 * B * (2 * B + 1) + M * ((4 * B + 4) ^ 2 + 16 * (B + 1) ^ 2)
  have hHD : Hcoef ≤ D := by
    have hnon : 0 ≤ Dr + B ^ 3 + M * (B + 1) ^ 2 * (4 * B + 4) := by positivity
    dsimp [Hcoef, D]
    linarith only [hnon, hMa]
  have hAD : Ma ≤ D := by
    have hnon : 0 ≤ Dr + B ^ 3 + M * (B + 1) ^ 2 * (4 * B + 4) + Hcoef :=
      by dsimp [Hcoef]; positivity
    dsimp [Hcoef] at hnon
    dsimp [D]
    linarith only [hnon]
  constructor
  · intro x v hv
    exact (combined_force H hM (fun u hu => (hnoise u hu).1) b x v hv).trans
      (mul_le_mul_of_nonneg_right hDF (by positivity))
  · intro z hz x y v w hv hw
    refine (combined_hessian H hg hη.le (min_le_left ηr csp) hDr.le hM hnoise
      hMa harea hb' z hz x y v w hv hw).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    calc
      Hcoef * τ ^ 2 + Ma * b⁻¹ ≤ D * τ ^ 2 + D * b⁻¹ :=
        add_le_add (mul_le_mul_of_nonneg_right hHD (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hAD (by positivity))
      _ = _ := by ring

end
end SigmaModel

