module

public import Phi44.Statements.S8a.Interp
import Phi44.Proofs.S8a.StepA.Error
import Phi44.Proofs.S8a.StepA.ExpClass
import Phi44.Proofs.S8a.StepA.Smooth
import Phi44.Proofs.S8a.StepA.Quadratic
public import Phi44.Proofs.S8a.StepA.Transport

/-!
# The one-step error from the interpolation and cumulant lemmas

This proves the error bound of Step 1, paper lines 2031–2039, by applying
Lemma 8.8 to two mixed covariances and the interpolated third cumulant.
-/

open Filter MeasureTheory Topology
open scoped ContDiff

namespace Phi44.Proofs

private theorem interpolation_add_bound {N k : ℕ} [NeZero N] {r a b : ℝ} {F G : TorusField N → ℝ}
    (hF : ContDiff ℝ k F) (hG : ContDiff ℝ k G)
    (hf : DerivBound r k F a) (hg : DerivBound r k G b) :
    DerivBound r k (F + G) (a + b) := by
  intro φ xs
  rw [derivEntry, iteratedFDeriv_add_apply hF.contDiffAt hG.contDiffAt, add_apply, add_mul]
  exact (abs_add_le ..).trans (add_le_add (hf φ xs) (hg φ xs))

private theorem interpolation_bound_mono {N k : ℕ} [NeZero N] {r a b : ℝ} {F : TorusField N → ℝ}
    (hF : DerivBound r k F a) (hab : a ≤ b) : DerivBound r k F b := by
  intro φ xs
  refine (hF φ xs).trans (mul_le_mul_of_nonneg_right hab ?_)
  unfold envGrowth
  exact Finset.sum_nonneg fun _ _ => by simp only [Pi.one_apply, one_mul]; positivity

private theorem stepA_error_constant {C D K g r a : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hK : 1 ≤ K) (hg : 0 ≤ g) (ha : 0 ≤ a)
    (hr : |r| ≤ K * g^2 + a) :
    (C * (C * (|r| + K * g^2)) * (D * g) + C * (C * g) * (C * (|r| + K * g^2))) / 2 +
      C * (D * g)^3 ≤ (C^2 * (D + C) + C * D^3 + 1) * (K * g^3 + a * g) := by
  have hx : 0 ≤ K * g^3 + a * g := by positivity
  have h₁ : (|r| + K * g^2) * g ≤ 2 * (K * g^3 + a * g) := by
    have hh := mul_le_mul_of_nonneg_right hr hg
    nlinarith only [hh, mul_nonneg ha hg]
  have h₂ : g^3 ≤ K * g^3 + a * g :=
    (le_mul_of_one_le_left (pow_nonneg hg _) hK).trans (le_add_of_nonneg_right (mul_nonneg ha hg))
  have hh₁ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ C^2 * (D + C) / 2 by positivity)
  have hh₂ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ C * D^3 by positivity)
  nlinarith only [hh₁, hh₂, hx]

/-- Step 1's interpolation error, including the existence of the
conditional means and moments in its formula. -/
public theorem stepA_interpolationError_of (h1 : InterpolatedStep.Stmt)
    (h2 : PerturbationCumulants.Stmt) :
    ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∀ᶠ Λ in atTop, ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ),
    ∀ᶠ b : ℕ in atTop, ∀ [NeZero b], Odd b →
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ' in atTop, ∀ᶠ ς in 𝓝[>] (0 : ℝ),
    ∀ (Q : ℕ) [NeZero Q], IsDepthRatio b θ Q →
    ∃ C_V > (0 : ℝ), ∀ K : ℝ, 0 < K → ∀ A : ℝ, 1 ≤ A → ∃ C_A > (0 : ℝ), ∀ᶠ K' in atTop, ∀ᶠ g in 𝓝[>] (0 : ℝ),
    ∀ (M : ℕ) (s : Stop b θ M) (m : ℕ), m < s.n →
    ∀ (H : TorusField (b * levelSide Q b M (m + 1)) → ℝ) (ν r gm a : ℝ), 0 ≤ a → a ≤ A * gm →
      InWindow b m (b * levelSide Q b M (m + 1)) ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ (s.sched m) K K' g a H ν r gm →
      let N' := levelSide Q b M (m + 1)
      let t := s.sched m
      let H' := rgStep b N' H
      let μ₀ := fun φ' : TorusField N' => conditionalLaw b (refQuad b m (b * N') ν t) φ'
      let V := stepV b m (b * N') ν t H
      let V₄ := quarticPart b m (b * N') ν t gm
      let E := fun φ' : TorusField N' =>
        H' φ' - refQuad b (m + 1) N' ν ((b : ℝ)^2 * t) φ' - (∫ φ, V φ ∂μ₀ φ') +
          1 / 2 * jointCumulant (μ₀ φ') ![V₄, V₄]
      StepDomain b N' H ∧ ContDiff ℝ ∞ H' ∧ ContDiff ℝ 8 E ∧
        (∀ φ', HasGibbsDensity (conditionalPotential b (refQuad b m (b * N') ν t) φ') ∧
          Integrable V (μ₀ φ') ∧ HasJointMoments (μ₀ φ') ![V₄, V₄]) ∧
        (∀ k, 1 ≤ k → k ≤ 8 → DerivBound (2 * ϱ') k E (C_A * (K' * gm^3 + a * gm))) ∧
        ContDiff ℝ 8 (fun φ => jointCumulant (μ₀ φ) ![V₄, V₄]) ∧
        (∀ k, 1 ≤ k → k ≤ 8 → DerivBound (2 * ϱ') k
          (fun φ => jointCumulant (μ₀ φ) ![V₄, V₄]) (C_V * gm^2)) ∧
        (∀ φ', Integrable (fun φ => ν * r * massQuad b m (b * N') ν t φ) (μ₀ φ') ∧
          Integrable V₄ (μ₀ φ')) ∧
        ∀ k (F : TorusField (b * N') → ℝ), HasExpGrowthDerivsThrough k F →
          StepAMeanIdentity (m := m) (t := t) (ν := ν) k F μ₀ := by
  filter_upwards [h1, h2] with ϱ hi hc
  filter_upwards [hi, hc] with κ hi hc
  filter_upwards [hi, hc] with δ hi hc
  filter_upwards [hi, hc] with Λ hi hc
  filter_upwards [hi, hc, self_mem_nhdsWithin] with ϱ' hi hc hϱ'
  have hr' : 0 ≤ ϱ' := hϱ'.le
  filter_upwards [hi, hc] with b hi hc
  intro _ hodd
  filter_upwards [hi hodd, hc hodd] with θ hi hc
  filter_upwards [hi, hc] with Λ' hi hc
  filter_upwards [hi, hc] with ς hi hc
  intro Q _ hQ
  obtain ⟨C, hC, hc⟩ := hc Q hQ
  refine ⟨C^3, by positivity, ?_⟩
  intro K hK A hA
  obtain ⟨D, hD, hc⟩ := hc A hA
  let C_A := C^2 * (D + C) + C * D^3 + 1
  refine ⟨C_A, by dsimp [C_A]; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with K' hK'
  have hK'₀ : 0 < K' := zero_lt_one.trans_le hK'
  filter_upwards [hi Q hQ K hK A hA K' hK'₀, hc K hK K' hK'₀] with g hi hc
  intro M s m hm H ν r gm a ha hag hw
  dsimp only
  let N' := levelSide Q b M (m + 1)
  let N := b * N'
  let t := s.sched m
  let V := stepV b m N ν t H
  let V₄ := quarticPart b m N ν t gm
  let V₂ := fun φ => ν * r * massQuad b m N ν t φ
  let Vᵣ := stepVr b m N ν t r gm H
  let W := V₂ + Vᵣ
  let H' := rgStep b N' H
  let μ (u : ℝ) (φ' : TorusField N') := conditionalLaw b (interpEnergy b m N ν t H u) φ'
  let E := fun φ' : TorusField N' =>
    H' φ' - refQuad b (m + 1) N' ν ((b : ℝ)^2 * t) φ' - (∫ φ, V φ ∂μ 0 φ') +
      1 / 2 * jointCumulant (μ 0 φ') ![V₄, V₄]
  have hμ : interpEnergy b m N ν t H 0 = refQuad b m N ν t := by
    funext φ
    simp only [interpEnergy, zero_mul, add_zero]
  have hsplit (φ : TorusField N) : V φ = V₄ φ + W φ :=
    congrFun (stepA_stepV_split ν t r gm H) φ
  have hInterp := hi M s m hm H ν r gm a ha hag hw
  obtain ⟨hdomain, _, _, hμd⟩ := hInterp.1
  have hS : ContDiff ℝ ∞ H' :=
    stepA_rgStep_smooth ((stepDomain_iff_hasGibbsDensity b H).mp hdomain)
  have hHi : ContDiff ℝ ∞ H := hw.2.1.2.1.1
  have hQ₀ : ContDiff ℝ ∞ (refQuad b m N ν t) := stepA_quad_smooth _
  have hQ₁ : ContDiff ℝ ∞ (refQuad b (m + 1) N' ν ((b : ℝ)^2 * t)) := stepA_quad_smooth _
  have hM : ContDiff ℝ ∞ (massQuad b m N ν t) := stepA_quad_smooth _
  have hV : ContDiff ℝ ∞ V := (hHi.sub contDiff_const).sub hQ₀
  have hV₄ : ContDiff ℝ ∞ V₄ := by
    unfold V₄ quarticPart
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hV₂ : ContDiff ℝ ∞ V₂ := hM.const_smul (ν * r)
  have hVᵣ : ContDiff ℝ ∞ Vᵣ := by
    have hh : ContDiff ℝ ∞ (fun φ => H φ - V₂ φ) := hHi.sub hV₂
    exact (((hh.sub contDiff_const).sub hQ₀).sub hV₄)
  have hW : ContDiff ℝ ∞ W := hV₂.add hVᵣ
  have hg : 0 < gm := hw.2.2.2.2.1
  have hR : |r| ≤ K' * gm ^ 2 + a := hw.2.2.2.2.2.2.2
  obtain ⟨hcum, hpot⟩ := hc M s m hm H ν r gm a ha hag hw
  let R := C * (|r| + K' * gm^2)
  have hkW (i : ℕ) (hi : i ∈ ({1, 2} : Finset ℕ)) : DerivBound ϱ' i W R := by
    have ⟨_, h₂, _, hᵣ, _⟩ := hpot i hi
    have hh := interpolation_add_bound (hV₂.of_le (by simp)) (hVᵣ.of_le (by simp)) h₂ hᵣ
    simpa only [R, mul_add, mul_assoc] using hh
  have hc₂ (F G : TorusField N → ℝ) (X Y : ℝ)
      (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
      (hf : ∀ i ∈ ({1, 2} : Finset ℕ), DerivBound ϱ' i F X)
      (hg' : ∀ i ∈ ({1, 2} : Finset ℕ), DerivBound ϱ' i G Y) :
      (∀ φ, HasJointMoments (μ 0 φ) ![F, G]) ∧ ContDiff ℝ 8 (fun φ => jointCumulant (μ 0 φ) ![F, G]) ∧
      ∀ k, 1 ≤ k → k ≤ 8 → DerivBound (2 * ϱ') k (fun φ => jointCumulant (μ 0 φ) ![F, G]) (C * X * Y) := by
    have Hc (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 8) :=
      hcum 2 (by simp) k hk hk' 0 (by norm_num) ![F, G] ![X, Y]
        (by intro j; fin_cases j <;> first | exact ⟨hF.differentiable (by simp),
          (hF.fderiv_right (m := 1) (by simp)).differentiable (by simp)⟩ | exact ⟨hG.differentiable (by simp),
          (hG.fderiv_right (m := 1) (by simp)).differentiable (by simp)⟩)
        (by intro j; fin_cases j; exact hf 1 (by simp); exact hg' 1 (by simp))
        (by intro j; fin_cases j; exact hf 2 (by simp); exact hg' 2 (by simp))
    exact ⟨fun φ => ((Hc 1 (by decide) (by decide)).1 φ).2, (Hc 1 (by decide) (by decide)).2.1,
      fun k hk hk' φ xs => by
        simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_assoc]
          using (Hc k hk hk').2.2 φ xs⟩
  have hVk (i : ℕ) (hi : i ∈ ({1, 2} : Finset ℕ)) := (hpot i hi).2.2.2.2
  have hV₄k (i : ℕ) (hi : i ∈ ({1, 2} : Finset ℕ)) := (hpot i hi).2.2.1
  obtain ⟨hWV, hWVsm, hWVb⟩ := hc₂ W V R (D * gm) hW hV hkW hVk
  obtain ⟨hQW, hQWsm, hQWb⟩ := hc₂ V₄ W (C * gm) R hV₄ hW hV₄k hkW
  obtain ⟨hQQ, hQQsm, hQQb⟩ := hc₂ V₄ V₄ (C * gm) (C * gm) hV₄ hV₄ hV₄k hV₄k
  have hc₃ (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 8) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :=
    hcum 3 (by simp) k hk hk' u hu (fun _ => V) (fun _ => D * gm)
      (fun _ => ⟨hV.differentiable (by simp), (hV.fderiv_right (m := 1) (by simp)).differentiable (by simp)⟩)
      (fun _ => hVk 1 (by simp)) (fun _ => hVk 2 (by simp))
  have hInterval := hInterp.2.2.1.1
  obtain ⟨c, htaylor⟩ := hInterp.2.2.1.2.1
  have hfclass := stepA_hasExpGrowth_value (hV.of_le (by simp)) hr' (mul_nonneg hD.le hg.le) (hVk 1 (by simp))
  have ⟨hVint, hMean, _⟩ := hInterp.2.2.2 0 V hfclass
  have hE : ContDiff ℝ 8 E := by
    have hh := (hS.of_le (by simp : (8 : ℕ∞ω) ≤ ∞)).sub (hQ₁.of_le (by simp))
    exact (hh.sub (hMean.of_le (by simp))).add (hQQsm.const_smul (1 / 2 : ℝ))
  have hEval (φ : TorusField N') :
      E φ = -(1 / 2) * (jointCumulant (μ 0 φ) ![V, V] -
        jointCumulant (μ 0 φ) ![V₄, V₄]) +
        (∫ u in (0 : ℝ)..1, (1 - u)^2 / 2 * jointCumulant (μ u φ) ![V, V, V]) + c := by
    unfold E H'
    rw [htaylor φ]
    ring
  have hVVV : (fun _ : Fin 3 => V) = ![V, V, V] := by
    funext j
    fin_cases j <;> rfl
  have hc₃sm (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      ContDiff ℝ 8 (fun φ => jointCumulant (μ u φ) ![V, V, V]) := by
    simpa only [hVVV] using (hc₃ 1 (by decide) (by decide) u hu).2.1
  have hc₃b (k : ℕ) (hk : 1 ≤ k) (hn : k ≤ 8) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      DerivBound (2 * ϱ') k (fun φ => jointCumulant (μ u φ) ![V, V, V]) (C * (D * gm)^3) := by
    intro φ xs
    simpa only [hVVV, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (hc₃ k hk hn u hu).2.2 φ xs
  have he : ∀ k, 1 ≤ k → k ≤ 8 → DerivBound (2 * ϱ') k E
      ((C * R * (D * gm) + C * (C * gm) * R) / 2 + C * (D * gm)^3) :=
    stepA_errorBounds (by positivity) V V₄ W hsplit μ E hE c hEval hWV hQW hQQ
      hWVsm hQWsm hc₃sm hInterval hWVb hQWb hc₃b
  have hre : (C * R * (D * gm) + C * (C * gm) * R) / 2 + C * (D * gm)^3 ≤
      C_A * (K' * gm^3 + a * gm) := stepA_error_constant hC.le hD.le hK' hg.le ha hR
  let μ₀ (φ : TorusField N') := conditionalLaw b (refQuad b m N ν t) φ
  have hμeq (φ : TorusField N') : μ 0 φ = μ₀ φ := by
    dsimp only [μ, μ₀]; rw [hμ]
  have hden (φ : TorusField N') : HasGibbsDensity
      (conditionalPotential b (interpEnergy b m N ν t H 0) φ) :=
    (hμd 0 ⟨le_rfl, zero_le_one⟩ φ).1
  have hden' (φ : TorusField N') : HasGibbsDensity
      (conditionalPotential b (refQuad b m N ν t) φ) := hμ ▸ hden φ
  have hInt (φ : TorusField N') : Integrable V (μ 0 φ) := hVint φ
  have heq : E = fun φ' => H' φ' - refQuad b (m + 1) N' ν ((b : ℝ)^2 * t) φ' -
      (∫ φ, V φ ∂μ₀ φ') + 1 / 2 * jointCumulant (μ₀ φ') ![V₄, V₄] :=
    funext fun φ' => by dsimp only [E]; rw [hμeq]
  have hErr (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 8) :
      DerivBound (2 * ϱ') k E (C_A * (K' * gm^3 + a * gm)) :=
    interpolation_bound_mono (he k hk hk') hre
  rw [heq] at hE hErr
  have hDoms (φ : TorusField N') :
      HasGibbsDensity (conditionalPotential b (refQuad b m N ν t) φ) ∧
        Integrable V (μ₀ φ) ∧ HasJointMoments (μ₀ φ) ![V₄, V₄] :=
    ⟨hden' φ, hμeq φ ▸ hInt φ, hμeq φ ▸ hQQ φ⟩
  have hQclass := stepA_hasExpGrowth_value (hV₂.of_le (by simp)) hr'
    (mul_nonneg hC.le (abs_nonneg r)) (hpot 1 (by simp)).2.1
  have hPclass := stepA_hasExpGrowth_value (hV₄.of_le (by simp)) hr'
    (mul_nonneg hC.le hg.le) (hV₄k 1 (by simp))
  have hW : (fun φ => jointCumulant (μ 0 φ) ![V₄, V₄]) =
      fun φ => jointCumulant (μ₀ φ) ![V₄, V₄] :=
    funext fun φ => congrArg (fun μ => jointCumulant μ ![V₄, V₄]) (hμeq φ)
  rw [hW] at hQQsm hQQb
  have hBV : C * (C * gm) * (C * gm) = C^3 * gm^2 := by ring
  rw [hBV] at hQQb
  have hInt₂ (φ : TorusField N') : Integrable V₂ (μ₀ φ) := by
    rw [← hμeq]
    exact (hInterp.2.2.2 0 V₂ hQclass).1 φ
  have hInt₄ (φ : TorusField N') : Integrable V₄ (μ₀ φ) := by
    rw [← hμeq]
    exact (hInterp.2.2.2 0 V₄ hPclass).1 φ
  have hMeanId (k : ℕ) (F : TorusField N → ℝ) (hF : HasExpGrowthDerivsThrough k F) :
      StepAMeanIdentity (m := m) (t := t) (ν := ν) k F μ₀ := by
    have hh : StepAMeanIdentity (m := m) (t := t) (ν := ν) k F (μ 0) := hInterp.2.2.2 k F hF
    rwa [funext hμeq] at hh
  exact ⟨hdomain, hS, hE, hDoms, hErr, hQQsm, hQQb, (fun φ => ⟨hInt₂ φ, hInt₄ φ⟩), hMeanId⟩

end Phi44.Proofs
