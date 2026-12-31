module

public import SigmaModel.Proofs.FieldLimit.KineticScore.Folded
public import SigmaModel.Proofs.FieldLimit.KineticScore.Scales

/-! The one-level score estimate, L8036–L8049. -/

public section

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace SigmaModel.FieldKinetic

open Bg SpinDivergence
noncomputable section

theorem form_absolute_budget {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) :
    Summable (fun z => |κ z|) ∧ ∑' z, |κ z| ≤ F.upper := by
  have h (S : Finset Lattice) : ∑ z ∈ S, |κ z| ≤ F.upper := by
    refine (Finset.sum_le_sum fun z _ => ?_).trans (hκ.decay S)
    exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp
      (mul_nonneg F.rate_pos.le (ObsTorus.euclNorm_nonneg z)))
  exact ⟨summable_of_sum_le (fun _ => abs_nonneg _) h,
    Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) h⟩

open Classical in
theorem level_fixed_score {n i : ℕ} (X : TorusChain) (K : StepRules) (b : ℕ → ℝ)
    (β : ℝ) (μ : Measure (Config (X.Grp i) n)) [IsProbabilityMeasure μ]
    (hμ : μ = X.locMarginal K.grid b β i) (p : ℝ≥0) (hp : 1 ≤ p)
    {σ : ℝ} (hσ : 3 ≤ σ) {κ : Lattice → ℝ} {τ : ℕ → ℕ → ℝ} {A C : ℝ}
    (hA : 0 ≤ A) (ha : CoefBound (K.poly i) τ A) (hC : 1 ≤ C) (hb : 1 ≤ b i)
    (hT : (X.per i).Long (4 * (⌈σ^6⌉₊ : ℝ) + 1))
    (U : (X.Grp i → Amb n) → ℝ) (hU : ContDiff ℝ (⊤ : ENat) U)
    (htrace : ∀ q, U (ambientConfig q) = X.locAction K.grid b β i q)
    (R : (spinActionPatch σ 0 → Amb n) → ℝ) (hR : ContDiff ℝ (⊤ : ENat) R)
    {E J : ℝ} (hE : 0 ≤ E)
    (hrem : ∀ w : LocWord (spinActionPatch σ 0) n, ∀ q : Config (spinActionPatch σ 0) n,
      w.IsUnit → w.length = 1 → |rotWord w R (ambientConfig q)| ≤ J)
    (hscore : SpinScoreLe K X β b i (fun a q => spinActionMain K i σ (b i) κ a q +
      spinActionTranslate R a q) p E)
    (hch : ∀ (y z : Lattice) (m : ℕ), 1 ≤ m → m ≤ 5 →
      eLpNorm (fun q : Config (X.Grp i) n =>
        (q ((X.per i).proj (y + z)) : Amb n) - q ((X.per i).proj y))
        ((m * p : ℝ≥0) : ℝ≥0∞) μ ≤ ENNReal.ofReal (C * euclNorm z * spinNoise (b i)))
    (hpoly : let r := ⌈σ^6⌉₊
      (2 * (r : ℝ) + 1)^2 * (120 * A *
        (1 + (2 * (r : ℝ) + 1)^2 * (2 * r * C))^5 * spinNoise (b i)) ≤ 1)
    (hremBound : (2 * (⌈σ^6⌉₊ : ℝ) + 1)^2 * J ≤ 1)
    (x : X.Grp i) (Ro : Amb n →L[ℝ] Amb n) (hRo : SpinSkew Ro) (hRo₁ : ‖Ro‖ ≤ 1) :
    eLpNorm (fun q => rotDeriv x Ro
      (fun w => U w - kineticAmbient (X.per i) (b i) σ κ w) (ambientConfig q))
      (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (E + 2) := by
  let T := X.per i
  let r := ⌈σ^6⌉₊
  let Q := kineticAmbient (n := n) T (b i) σ κ
  let P := localPolynomial (n := n) (K.poly i) (b i) σ K.sym (patchRead σ ∘ toLattice)
  let P₀ := foldedPatchAction T r hT P
  let R₀ := foldedPatchAction T r hT R
  let V := fun w => Q w + P₀ w + R₀ w
  have hQ := kineticAmbient_smooth (n := n) T (b i) σ κ
  have hP₀ := folded_patch_smooth T r hT P
    (localPolynomial_smooth (K.poly i) (b i) σ K.sym (patchRead σ ∘ toLattice))
  have hR₀ := folded_patch_smooth T r hT R hR
  have hV : ContDiff ℝ (⊤ : ENat) V := (hQ.add hP₀).add hR₀
  have hVtrace : ∀ q, V (ambientConfig q) =
      spinActionFold T (fun a q => spinActionMain K i σ (b i) κ a q +
        spinActionTranslate R a q) q :=
    folded_action_decomposition T K i hσ (b i) κ hT R
  have hh := approx_error_lp hp μ hμ hU hV htrace _ hVtrace hscore x Ro hRo hRo₁
  let f (q : Config (X.Grp i) n) := rotDeriv x Ro (fun w => U w - V w) (ambientConfig q)
  let g (q : Config (X.Grp i) n) := rotDeriv x Ro P₀ (ambientConfig q)
  let h (q : Config (X.Grp i) n) := rotDeriv x Ro R₀ (ambientConfig q)
  have hp' : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp
  have hg : eLpNorm g (p : ℝ≥0∞) μ ≤ ENNReal.ofReal 1 := by
    have hg' := patch_polynomial_lp T (by linarith : 1 ≤ σ) hT μ p hp hA ha hb
      K.sym x Ro hRo hC hch
    refine hg'.trans (ENNReal.ofReal_le_ofReal ?_)
    refine le_trans ?_ hpoly
    have hn : 0 ≤ spinNoise (b i) := by unfold spinNoise; positivity
    gcongr
    linarith
  have hnorm (q : Config (X.Grp i) n) : ‖h q‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact (remainder_score_bound T hT R hR J hrem q x Ro hRo hRo₁).trans hremBound
  have hm : StronglyMeasurable h := fixed_rotation_measurable
    (hR₀.of_le (by simp) : ContDiff ℝ 1 R₀) x Ro
  have hhLp : eLpNorm h (p : ℝ≥0∞) μ ≤ ENNReal.ofReal 1 := by
    refine (eLpNorm_mono_real hm.aestronglyMeasurable (g := fun _ => 1) hnorm).trans ?_
    rw [eLpNorm_const _ (ne_of_gt (zero_lt_one.trans_le hp')) (NeZero.ne μ),
      measure_univ, ENNReal.one_rpow, mul_one, Real.enorm_of_nonneg zero_le_one]
  have he : (fun q => rotDeriv x Ro (fun w => U w - Q w) (ambientConfig q)) = f + g + h := by
    funext q
    dsimp only [f, g, h, Pi.add_apply]
    have hUd := hU.differentiable (by simp)
    have hQd := hQ.differentiable (by simp)
    have hPd := hP₀.differentiable (by simp)
    have hRd := hR₀.differentiable (by simp)
    rw [rotDeriv_sub x Ro U Q hUd hQd, rotDeriv_sub x Ro U V hUd (hV.differentiable (by simp))]
    dsimp only [V]
    rw [rotDeriv_add x Ro (fun w => Q w + P₀ w) R₀ (hQd.add hPd) hRd,
      rotDeriv_add x Ro Q P₀ hQd hPd]
    ring
  change eLpNorm (fun q => rotDeriv x Ro (fun w => U w - Q w) (ambientConfig q)) _ _ ≤ _
  rw [he]
  refine ((eLpNorm_add_le hp').trans (add_le_add ((eLpNorm_add_le hp').trans
    (add_le_add hh hg)) hhLp)).trans_eq ?_
  rw [← ENNReal.ofReal_add hE zero_le_one, ← ENNReal.ofReal_add (by positivity) zero_le_one]
  congr 1
  ring

end
end SigmaModel.FieldKinetic
