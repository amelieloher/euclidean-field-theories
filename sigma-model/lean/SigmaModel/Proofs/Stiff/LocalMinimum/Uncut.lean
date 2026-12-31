module

public import SigmaModel.Proofs.Stiff.LocalMinimum.Remainder
public import SigmaModel.Proofs.Compact.Force.Decomposition

/-!
# Hessian before applying the coordinate cutoff
ConditionalLocalMinimum, P2:L2527–2536 and L3122.
-/

public section

namespace SigmaModel.ConditionalLocalMinimum

open Compact CompactForce ContinuousLinearMap
open scoped Matrix Topology

noncomputable section

structure UncutData {g : Grid} {n : ℕ} (φ : ℝ → ℝ) (T : Config g.X n)
    (V : Config g.Y n) (K : Matrix g.X g.X ℝ) (U : Config g.X n → ℝ)
    (τ B r D : ℝ) : Prop where
  quad : QuadraticData g (g.A φ K) T (g.predict φ K V) (2*τ) B r
  noise : NoiseData g φ T V (2*τ) B
  small : (B + 1)^2*(2*τ)^2 ≤ 1/2
  symm : K.transpose = K
  complete : g.A φ K * g.P φ K = (g.Q φ).transpose
  chart : ∀ z : TangentCoords T, (∀ x, ‖z x‖ ≤ τ/16) →
    ∃ q : Config g.X n, (∀ x, (q x : Amb n) = movingChart z x) ∧ q ∈ Compact.chart τ ∧
      ∀ Y, g.mean φ q Y ≠ 0
  smooth : ∀ q : Config g.X n, q ∈ Compact.chart τ →
    ContDiffAt ℝ 2 (normalizedExtension (remainder K U)) (fun x => (q x : Amb n))
  jets : ∀ q : Config g.X n, q ∈ Compact.chart τ →
    (∀ x (v : Amb n), ‖v‖ ≤ 1 → |jet (remainder K U) q ![x] ![v]| ≤ D*τ^3) ∧
    ∀ x y (v w : Amb n), ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      |jet (remainder K U) q ![x,y] ![v,w]| ≤ D*τ^2*Real.exp (-r*siteDist x y)

@[expose] def tangentQuad {g : Grid} {n : ℕ} (T : Config g.X n) (A : Matrix g.X g.X ℝ) :
    TangentCoords T → ℝ :=
  fun z => ambientQuadratic A (fun x => (z x : Amb n))

theorem tangentQuad_smooth {g : Grid} {n : ℕ} (T : Config g.X n) (A : Matrix g.X g.X ℝ) :
    ContDiff ℝ 2 (tangentQuad T A) := by
  let L : TangentCoords T →L[ℝ] (g.X → Amb n) :=
    ContinuousLinearMap.pi fun x => (Bg.SpinTangent (T x)).subtypeL.comp (proj x)
  exact (ambientQuadratic_smooth A).comp L.contDiff

theorem tangentQuad_hessian {g : Grid} {n : ℕ} (T : Config g.X n) (A : Matrix g.X g.X ℝ)
    (hA : A.transpose = A) (z : TangentCoords T) (x y : g.X)
    (v : Bg.SpinTangent (T x)) (w : Bg.SpinTangent (T y)) :
    iteratedFDeriv ℝ 2 (tangentQuad T A) z ![Pi.single x v, Pi.single y w] =
      A x y * inner ℝ (v : Amb n) (w : Amb n) := by
  classical
  let L : TangentCoords T →L[ℝ] (g.X → Amb n) :=
    ContinuousLinearMap.pi fun x => (Bg.SpinTangent (T x)).subtypeL.comp (proj x)
  change iteratedFDeriv ℝ 2 (ambientQuadratic A ∘ L) z _ = _
  rw [L.iteratedFDeriv_comp_right (ambientQuadratic_smooth A) z (by decide)]
  have h (a : g.X) (u : Bg.SpinTangent (T a)) :
      L (Pi.single a u) = Pi.single a (u : Amb n) := by
    funext j
    by_cases hj : j = a <;> simp [L, hj]
  have he : (fun i => L ((![Pi.single x v, Pi.single y w] : Fin 2 → TangentCoords T) i)) =
      ![Pi.single x (v : Amb n), Pi.single y (w : Amb n)] := by
    funext i
    fin_cases i <;> simp [h]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [he, quadratic_second_symm A hA]
  simp only [Pi.single_apply, apply_ite, inner_zero_right, mul_zero]
  rw [Finset.sum_eq_single x]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem tangentQuad_fderiv_hess {g : Grid} {n : ℕ} (T : Config g.X n)
    (A : Matrix g.X g.X ℝ) (hA : A.transpose = A) (z v : TangentCoords T) :
    fderiv ℝ (tangentQuad T A) z v = fderiv ℝ (fderiv ℝ (tangentQuad T A)) z z v := by
  let L : TangentCoords T →L[ℝ] (g.X → Amb n) :=
    ContinuousLinearMap.pi fun x => (Bg.SpinTangent (T x)).subtypeL.comp (proj x)
  have hh : iteratedFDeriv ℝ 2 (tangentQuad T A) z ![z,v] =
      fderiv ℝ (fderiv ℝ (tangentQuad T A)) z z v := by
    rw [iteratedFDeriv_two_apply]
    rfl
  rw [← hh]
  change fderiv ℝ (ambientQuadratic A ∘ L) z v =
    iteratedFDeriv ℝ 2 (ambientQuadratic A ∘ L) z ![z,v]
  rw [L.iteratedFDeriv_comp_right (ambientQuadratic_smooth A) z (by decide),
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    fderiv_comp z ((ambientQuadratic_smooth A).differentiable (by decide) _)
      L.differentiableAt, L.fderiv, comp_apply, quadratic_first A hA]
  rw [show (fun i => L (![z,v] i)) = ![L z, L v] by
    funext i; fin_cases i <;> rfl, quadratic_second A hA]

variable {g : Grid} {n : ℕ} {φ : ℝ → ℝ} {T : Config g.X n} {V : Config g.Y n}
  {K : Matrix g.X g.X ℝ} {U : Config g.X n → ℝ} {τ B r D : ℝ}

private theorem uncut_decomposition (H : UncutData φ T V K U τ B r D)
    (b : ℝ) (z : TangentCoords T) (hz : ∀ x, ‖z x‖ ≤ τ/16) :
    let R := normalizedExtension (remainder K U) ∘ movingChart (T := T)
    let Q := ambientQuadratic (g.A φ K) ∘ shiftedGraph T (g.predict φ K V)
    let N := noiseRemainder T φ V
    let A := areaTerm T b
    let k := (∑ Y, ‖(V Y : Amb n)‖ ^ 2 / 2) -
        ambientQuadratic (g.A φ K) (g.predict φ K V)
    ContDiffAt ℝ 2 R z ∧ ContDiffAt ℝ 2 Q z ∧ ContDiffAt ℝ 2 N z ∧ ContDiffAt ℝ 2 A z ∧
    g.W φ b U V (T := T) =ᶠ[𝓝 z] (fun u => R u + Q u + N u + A u + k) := by
  dsimp only
  obtain ⟨q, hq, hc, hm⟩ := H.chart z hz
  have he : movingChart z = fun x => (q x : Amb n) := (funext hq).symm
  have h₁ (x : g.X) : ‖z x‖ < 1 := by linarith [hz x, H.quad.τ_le]
  have h₂ (x : g.X) : ‖z x‖ ≤ (2*τ)/32 := by linarith [hz x]
  have hs := H.smooth q hc
  rw [← he] at hs
  refine ⟨hs.comp z (graph_smooth h₁), (ambientQuadratic_smooth _).contDiffAt.comp z
    (shiftedGraph_smooth z h₁), noiseRemainder_smooth H.noise H.small z h₂,
    areaTerm_smooth b z (fun x => by linarith [hz x, H.quad.τ_le]), ?_⟩
  exact W_decomposition_germ H.symm H.complete z h₁ (fun Y => by
    rw [graphMean_eq_mean hq]
    exact hm Y)

theorem uncut_smooth (H : UncutData φ T V K U τ B r D) (b : ℝ)
    (z : TangentCoords T) (hz : ∀ x, ‖z x‖ ≤ τ/16) :
    ContDiffAt ℝ 2 (g.W φ b U V (T := T)) z := by
  obtain ⟨hR, hQ, hN, hA, he⟩ := uncut_decomposition H b z hz
  exact ((((hR.add hQ).add hN).add hA).add contDiffAt_const).congr_of_eventuallyEq he

private theorem second_four {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {R Q N A : X → ℝ} {x : X}
    (hR : ContDiffAt ℝ 2 R x) (hQ : ContDiffAt ℝ 2 Q x)
    (hN : ContDiffAt ℝ 2 N x) (hA : ContDiffAt ℝ 2 A x) (k : ℝ) (d : Fin 2 → X) :
    iteratedFDeriv ℝ 2 (fun x => R x + Q x + N x + A x + k) x d =
      iteratedFDeriv ℝ 2 R x d + iteratedFDeriv ℝ 2 Q x d +
      iteratedFDeriv ℝ 2 N x d + iteratedFDeriv ℝ 2 A x d := by
  have he : (fun y => R y + Q y + N y + A y + k) = R + Q + N + A + Function.const X k :=
    rfl
  rw [he, iteratedFDeriv_add_apply (f := R + Q + N + A) (g := Function.const X k)
    (((hR.add hQ).add hN).add hA) contDiffAt_const,
    iteratedFDeriv_add_apply (f := R + Q + N) (g := A) ((hR.add hQ).add hN) hA,
    iteratedFDeriv_add_apply (f := R + Q) (g := N) (hR.add hQ) hN,
    iteratedFDeriv_add_apply hR hQ]
  have hz : iteratedFDeriv ℝ 2 (Function.const X k) = 0 :=
    iteratedFDeriv_const_of_ne (by decide : 2 ≠ 0) k
  rw [hz, Pi.zero_apply, add_zero]
  rfl

private theorem uncut_hessian_split (H : UncutData φ T V K U τ B r D)
    (b : ℝ) (z : TangentCoords T) (hz : ∀ x, ‖z x‖ ≤ τ/16) (x y : g.X)
    (v : Bg.SpinTangent (T x)) (w : Bg.SpinTangent (T y)) :
    let a := ![Pi.single x v, Pi.single y w]
    iteratedFDeriv ℝ 2 (g.W φ b U V (T := T) - tangentQuad T (g.A φ K)) z a =
      iteratedFDeriv ℝ 2 (normalizedExtension (remainder K U) ∘ movingChart (T := T)) z a +
      (iteratedFDeriv ℝ 2 (ambientQuadratic (g.A φ K) ∘ shiftedGraph T (g.predict φ K V)) z a -
        g.A φ K x y * inner ℝ (v : Amb n) (w : Amb n)) +
      iteratedFDeriv ℝ 2 (noiseRemainder T φ V) z a +
      iteratedFDeriv ℝ 2 (areaTerm T b) z a := by
  dsimp only
  obtain ⟨hR, hQ, hN, hA, he⟩ := uncut_decomposition H b z hz
  let H₁ := iteratedFDeriv ℝ 2 (g.W φ b U V (T := T)) z
  let m : Fin 2 → TangentCoords T := ![Pi.single x v, Pi.single y w]
  have hj := congrArg (fun q : (TangentCoords T [×2]→L[ℝ] ℝ) => q m)
    ((he.iteratedFDeriv ℝ 2).eq_of_nhds)
  have hf := hj.trans (second_four hR hQ hN hA _ m)
  have hq := tangentQuad_hessian T _ H.quad.symmetric z x y v w
  rw [iteratedFDeriv_sub_apply (uncut_smooth H b z hz) (tangentQuad_smooth T _).contDiffAt,
    sub_apply]
  change H₁ m - _ = _
  rw [show H₁ m = _ from hf, hq]
  ring

theorem uncut_hessian (H : UncutData φ T V K U τ B r D)
    (hg : g.Legal) (hr : 0 ≤ r) (hD : 0 ≤ D)
    {M Ma : ℝ} (hM : 0 < M)
    (hnoise : ∀ u : ℝ × ℝ, ‖u‖ ≤ 1/2 →
      ‖fderiv ℝ noiseCorrection u‖ ≤ M*‖u‖ ∧ ‖fderiv ℝ (fderiv ℝ noiseCorrection) u‖ ≤ M)
    (hMa : 0 < Ma) (harea : ∀ u : Amb n, ‖u‖ ≤ 1/2 →
      ‖fderiv ℝ (fderiv ℝ areaScalar) u‖ ≤ Ma)
    {b : ℝ} (hb : 0 < b) (hb' : b⁻¹ ≤ τ^2) (z : TangentCoords T)
    (hz : ∀ x, ‖z x‖ ≤ τ/16) (x y : g.X)
    (v : Bg.SpinTangent (T x)) (w : Bg.SpinTangent (T y)) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    |iteratedFDeriv ℝ 2
      (g.W φ b U V (T := T) - tangentQuad T (g.A φ K)) z ![Pi.single x v, Pi.single y w]| ≤
      (32*D + 20*B*(2*B+1) + 4*M*((4*B+4)^2 + 16*(B+1)^2)+ Ma) *
        τ^2 * Real.exp (-r*siteDist (g.index x) (g.index y)) := by
  obtain ⟨q, hq, hqc, _⟩ := H.chart z hz
  have h₂ (x : g.X) : ‖z x‖ ≤ (2*τ)/32 := by linarith [hz x]
  have h₁ (x : g.X) : ‖z x‖ ≤ 1/2 := by linarith [hz x, H.quad.τ_le]
  have hτ : 0 < τ := by linarith [H.quad.τ_pos]
  have hsm := H.smooth q hqc
  have h₀ := (funext hq).symm ▸ hsm
  have hj := H.jets q hqc
  have hr' := remainder_hessian hq h₀ hD H.quad.τ_pos H.quad.τ_le h₂
    (fun i u hu => (hj.1 i u hu).trans (by gcongr; linarith))
    (fun i j u u' hu hu' => (hj.2 i j u u' hu hu').trans (by gcongr; linarith))
    x y v w hv hw
  have hq' := quadratic_hessian H.quad z h₂ x y v w hv hw
  have hn := noiseRemainder_hessian H.noise H.small hM hnoise z h₂ x y v w hv hw (η := r)
  have ha := areaTerm_hessian hMa harea hb z h₁ x y v w hv hw r
  have hexp : Real.exp (-r * siteDist x y) ≤
      Real.exp (-r * siteDist (g.index x) (g.index y)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (by exact_mod_cast index_dist_le g hg x y) (neg_nonpos.mpr hr))
  have hr'' := hr'.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  rw [uncut_hessian_split H b z hz x y v w]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans
    ((add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_))
  refine (add_le_add (add_le_add (add_le_add hr'' hq') hn) ha).trans ?_
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb' hMa.le)
    (Real.exp_nonneg (-r * siteDist (g.index x) (g.index y)))
  linear_combination hh

end

end SigmaModel.ConditionalLocalMinimum


