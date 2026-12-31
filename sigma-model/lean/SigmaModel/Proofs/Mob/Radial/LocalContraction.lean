module

public import SigmaModel.Proofs.Mob.Radial.Step
public import SigmaModel.Proofs.Mob.Radial.Regularity
public import SigmaModel.Proofs.Spin.Prediction.Scales

/-!
# Uniform centered contraction against a normalized reference
L5244–L5252. The reference derivative bound is uniform in the radius.
-/

public section

namespace SigmaModel.MobRadialBounds

open Bg SpinContraction SpinPredictionBounds SpinLinearBounds
open scoped ENNReal

/-- A common large-stiffness threshold controls every change of reference. -/
theorem local_contraction (hCon : SpinCentredContraction.Stmt)
    (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ) (hφ : IsBump φ)
    (Ag : ℕ → ℝ) (F : FormClass) (c C : ℝ) (hc : 0 < c) (hC : 1 ≤ C) :
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∃ J : ℝ, 1 ≤ J ∧
      ∀ (σpoly : ℕ → ℕ → ℝ) (C_L A₀ : ℝ) (d : ℕ), 0 < C_L → 0 < A₀ →
      ∀ (K A : ℝ), 0 < K → 0 ≤ A →
      ∃ C' b₀ : ℝ, 0 < C' ∧ 1 < b₀ ∧
      ∀ (b b' : ℝ), b₀ ≤ b → b₀ ≤ b' → |b'-b| ≤ K →
      ∀ (D : SpinAuxiliary L (spinRadius 1 b) n) (O : StepOps Lattice Lattice),
        SpinStepChart φ Ag F c C b σpoly C_L A₀ d D O →
      let g := ordinaryGrid φ L
      ∀ o : Lattice,
        let S := spinWindow o (spinRadius 1 b)
        let S' := spinWindow (g.index o) (spinRadius 1 b')
        ∀ (x : S) (Y : S'), x.1 = o → Y.1 = g.index o →
        ∀ (N : ℝ), 0 ≤ N →
        ∀ (R : CenteredTest (n := n) (l := 1) x b J N)
          (V : ReferenceTest (n := n) (l := 1) A
            (fun y => A * spinDecay (euclNorm (y.1-Y.1)))),
        let Q := D.predictOn g o Y
          (fun q => spinChordCutoff (descendingCutoff 1 2) b q • R.val q)
        ∃ (a : ℝ) (R' : CenteredTest (n := n) (l := 1) Y b' J (N/2)),
          |a| ≤ C' * N ∧ ∀ q : Config S' n, spinGood b' 3 q →
            Q q = a • V.val (ambientConfig q) + R'.val (ambientConfig q) := by
  have hCpos : 0 < C := by linarith
  obtain ⟨L₀,hL₀,h⟩ := hCon n hn φ hφ Ag F c C hc hCpos
  obtain ⟨G,bG,hG,hbG,hGd⟩ := spinLinear_weighted_derivative n 1 hn le_rfl c C hc hCpos
  obtain ⟨V,hV,hVd⟩ := reference_derivative
  refine ⟨L₀,hL₀,fun L _ hL => ?_⟩
  obtain ⟨J,hJ,h⟩ := h L hL
  refine ⟨J,hJ,?_⟩
  intro σpoly C_L A₀ d hCL hA₀ K A hK hA
  obtain ⟨C',bC,hC',hbC,hcon⟩ := h σpoly C_L A₀ d hCL hA₀ 1 K le_rfl hK
  let H := G + V*A
  let δ := (6*(C' + 2*C'*H + 1))⁻¹
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := by
    dsimp [δ]
    apply inv_le_one_of_one_le₀
    nlinarith [mul_nonneg hC'.le hH]
  let b₀ := max (max bC bG) ((δ⁻¹)^2 + 1)
  have hb₀ : 1 < b₀ := hbC.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have hnoise (b : ℝ) (hb : b₀ ≤ b) : spinNoise b ≤ δ := by
    unfold spinNoise
    have h₁ : 0 < b := by linarith
    rw [inv_le_comm₀ (Real.sqrt_pos.mpr h₁) hδ]
    apply (Real.le_sqrt (by positivity) h₁.le).2
    linarith only [hb, le_max_right (max bC bG) ((δ⁻¹)^2 + 1)]
  refine ⟨2*C',b₀,by positivity,hb₀,?_⟩
  intro b b' hb hb' hdiff D O hD g o S S' x Y hx hY N hN R V' Q
  let p := kerOne (g.index o)
  have hp : StarLe c (g.index o) p C := by
    exact ObsTrace.star_mono (ObsTrace.star_delta c (g.index o)) hC
  have hm : HasSum p 1 := ObsTrace.delta_mass (g.index o)
  let G' := spinLinear (n := n) 1 (spinSharp Y (spinRadius 1 b') p)
  have hG' : ContDiff ℝ 1 G' := spinLinear_smooth (by omega) _
  have heG' : SpinEquivariant G' := spinLinear_equivariant (by omega) _
  have haG' : ∀ e : Sph n, G' (fun _ => e) = harmonic 1 e :=
    aligned_linear _ (sharp_mass Y (spinRadius 1 b') hm)
  have hdG := hGd b' ((le_max_right _ _).trans ((le_max_left _ _).trans hb')) _ p hp hm Y hY
  have hdV := hVd Y (noise_pos (by linarith : 0 < b')).le hA V'
  have hsmall : C'*δ + 2*C'*H*δ ≤ 1/6 := by
    dsimp [δ]
    rw [show (6*(C'+2*C'*H+1))⁻¹ = (6*(C'+2*C'*H+1))⁻¹ from rfl]
    field_simp
    nlinarith only [mul_nonneg hC'.le hH]
  have hcon' := hcon b b' ((le_max_left _ _).trans ((le_max_left _ _).trans hb))
    ((le_max_left _ _).trans ((le_max_left _ _).trans hb')) hdiff D O hD
    o x Y hx hY p hp hm R.val R.near R.equiv R.aligned
  obtain ⟨a,R',ha,hR'⟩ := center_step (by omega) hN hδ.le hδ₁ hC'.le hH
    (hnoise b hb) hsmall x Y R V' G' hG' heG' haG'
    (fun q hq u hu => (add_le_add (hdG q u hu) (hdV q u hu)).trans (by
      dsimp [H]
      nlinarith only [mul_le_mul_of_nonneg_left (hnoise b' hb') hG.le,
        mul_le_mul_of_nonneg_left (hnoise b' hb') (mul_nonneg hV hA)])) Q hcon'
  exact ⟨a,R',ha.trans (by
    nlinarith only [mul_le_mul_of_nonneg_right hδ₁ (mul_nonneg hC'.le hN)]),hR'⟩

end SigmaModel.MobRadialBounds
