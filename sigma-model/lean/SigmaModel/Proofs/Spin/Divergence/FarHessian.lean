module

public import SigmaModel.Proofs.Spin.Divergence.LocalHessian
public import SigmaModel.Proofs.Spin.Auxiliary.PotentialIdentity

/-!
# Exponential far part of the auxiliary Hessian

L3349–L3353. Beyond the diameter of either local patch, the full folded
form in the subtracted quadratic is the only contribution.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace SigmaModel.SpinDivergence

open Bg SpinAuxPotential LiftFlatScore

noncomputable section

theorem far_potential_hessian (n : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {L r : ℕ} [NeZero L] (D : SpinAuxiliary L r n) (g : StepGrid) (A : ℕ → ℝ)
      (_hn : 0 < n) (_hg : g.IsRegular A) (_hb : 0 < D.b) (_hσ : 1 ≤ D.σ)
      (_hsmall : 2*spinNoise D.b*D.σ^20 ≤ 1/64)
      (e : Sph n) (w : (spinAux L r).Grp 1 × Fin n → ℝ)
      (K : (spinAux L r).Grp 0 → (spinAux L r).Grp 0 → ℝ)
      (_hQ : D.ops.avg = foldKernel ((spinAux L r).per 1).lift ((spinAux L r).per 0).proj g.avg)
      (_hH : D.ops.gram ((spinAux L r).per 0).step D.c₀ =
        fun x y => K x y + kerMul (kerT D.ops.avg) D.ops.avg x y)
      (R : ℕ) (F : (spinWindow 0 R → Amb n) → ℝ) (_hF : ContDiff ℝ 2 F)
      (_ha : ∀ q, D.action q = ∑ a : (spinAux L r).Grp 0,
        F (fun k : spinWindow 0 R => (q (a+((spinAux L r).per 0).proj k.1) : Amb n)))
      (d : ℝ) (_hdiam : ∀ k l : g.block, euclNorm (l.1-k.1) ≤ d)
      (z : (spinAux L r).Grp 0 × Fin n → ℝ) (i j : (spinAux L r).Grp 0 × Fin n),
      4*(R : ℝ) < ((spinAux L r).per 0).dist i.1 j.1 →
      d < ((spinAux L r).per 0).dist i.1 j.1 →
      |coordDeriv j (coordDeriv i (D.potential g (D.outputAt e w))) z| ≤
        C*D.σ^40*(|K i.1 j.1| + |K j.1 i.1|) := by
  obtain ⟨C,hC,hpair⟩ := clipped_pair_hessian n
  refine ⟨2*C,by positivity,?_⟩
  intro L r _ D g A hn hg hb hσ hsmall e w K hQ hH R F hF ha d hdiam z i j hdist hdist'
  let X := spinAux L r
  let T := X.per 0
  let σ := D.σ
  let γ := spinNoise D.b
  let τ := 2*γ*σ^20
  let S := 2*σ^20
  let v := fun y : X.Grp 1 => outputClip e σ w y
  let U := fun z : X.Grp 0 × Fin n → ℝ => D.action (spinChartReadAmbient e γ σ z)
  let f := fun z : X.Grp 0 × Fin n → ℝ =>
    ∑ x : X.Grp 0, ∑ y : X.Grp 0, K x y *
      inner ℝ (clipCoord e (σ^20) x z) (clipCoord e (σ^20) y z)
  let B := fun z : X.Grp 0 × Fin n → ℝ =>
    ∑ Y : X.Grp 1, transitionBlockError X g e (τ^2)
      (fun x => clipCoord e (σ^20) x z) v Y
  let J := fun z : X.Grp 0 × Fin n → ℝ =>
    ∑ x : X.Grp 0, Real.log (1-τ^2*‖clipCoord e (σ^20) x z‖^2)
  let c := (∑ _ : X.Grp 1, (-Real.log (LocDerivative.noiseScale D.b e) - D.b)) +
    S^2/2 * (∑ y, ‖v y‖^2)
  have hγ : 0 ≤ γ := by dsimp [γ,spinNoise]; positivity
  have hτ : 0 ≤ τ := by dsimp only [τ]; positivity
  have hτ' : τ ≤ 1/64 := hsmall
  have hτ₂ : τ^2 ≤ 1/4096 := by nlinarith only [hτ,hτ',mul_nonneg hτ (sub_nonneg.mpr hτ')]
  have hσ₀ : 0 < σ := zero_lt_one.trans_le hσ
  have hsm : γ*(2*σ^20) < 1 := by
    have h : γ*(2*σ^20) = τ := by dsimp [τ]; ring
    rw [h]
    exact hτ'.trans_lt (by norm_num)
  have hij : i.1 ≠ j.1 := by
    intro he
    have hproj : T.proj 0 = j.1-j.1 := by simp
    have hd := ObsTorus.dist_le T hproj
    have hzero : T.dist j.1 j.1 = 0 := le_antisymm
      (by simpa [euclNorm] using hd) (Tools.dist_nonneg _ _ _)
    change 4*(R : ℝ) < T.dist i.1 j.1 at hdist
    rw [he, hzero] at hdist
    have : 0 ≤ 4*(R : ℝ) := by positivity
    linarith
  have hU : ContDiff ℝ 2 U ∧ coordDeriv j (coordDeriv i U) z = 0 := by
    simp only [U,ha]
    exact local_patch_smooth_mixed_zero T R F hF e γ σ hγ hσ₀ hsm i j hdist z
  have hB : ContDiff ℝ 2 B ∧ coordDeriv j (coordDeriv i B) z = 0 :=
    block_error_smooth_mixed_zero X g A hg e σ (τ^2) hσ
      (by rw [abs_of_nonneg (sq_nonneg τ)]; exact hτ₂)
      v (fun y => (output_clip_properties e σ w y).1) d hdiam i j hdist' z
  have hJ : ContDiff ℝ 2 J ∧ coordDeriv j (coordDeriv i J) z = 0 :=
    chart_area_smooth_mixed_zero e σ τ hσ (hτ₂.trans_lt (by norm_num)) i j hij z
  have hf : ContDiff ℝ 2 f := clipped_pair_sum_smooth e σ hσ K
  have hW : D.potential g (D.outputAt e w) = fun z =>
      U z - (S^2/2)*f z + (D.b*τ^4)*B z + (1/2)*J z + c := by
    funext z
    have he := potential_identity hn D g hg e K hQ hH hb hσ₀ hsmall z w
    change D.potential g (D.outputAt e w) z =
      (U z - S^2/2*f z) + D.b*τ^4*B z + J z/2 + c at he
    rw [he]
    ring
  rw [hW,
    mixed_coordDeriv_add_const,
    mixed_coordDeriv_add _ _ ((hU.1.sub (contDiff_const.mul hf)).add (contDiff_const.mul hB.1))
      (contDiff_const.mul hJ.1),
    mixed_coordDeriv_add _ _ (hU.1.sub (contDiff_const.mul hf)) (contDiff_const.mul hB.1),
    mixed_coordDeriv_sub _ _ hU.1 (contDiff_const.mul hf),
    mixed_coordDeriv_const_mul J hJ.1, mixed_coordDeriv_const_mul B hB.1,
    mixed_coordDeriv_const_mul f hf, hU.2,hB.2,hJ.2]
  simp only [mul_zero,add_zero,zero_sub,abs_neg,abs_mul,abs_of_nonneg (by positivity : 0 ≤ S^2/2)]
  have hp := hpair e σ hσ K z i j hij
  refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ S^2/2)).trans_eq ?_
  dsimp only [S,σ]
  ring

end

end SigmaModel.SpinDivergence
