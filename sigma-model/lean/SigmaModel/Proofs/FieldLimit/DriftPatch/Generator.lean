module

public import SigmaModel.Statements.FieldLimit.DriftPatch
public import SigmaModel.Proofs.FieldLimit.Coupling.RealGenerator
public import SigmaModel.Proofs.Spin.Smoothing.Patch
public import SigmaModel.Proofs.Mass.AngleMoments.MomentsTools
import all SigmaModel.Proofs.Bg.Process.Torus.Existence

/-! # Local spin generator and its L² representatives (L7974, L8056, L8082). -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.FieldDriftPatchAux

open Bg SpinSmoothing TorusProcessExists

noncomputable section

/-- Ambient extension of the microscopic nearest-neighbour energy. -/
@[expose] def torusPotential (β : ℝ) (R n : ℕ) [NeZero R]
    (v : Site R R → Amb n) : ℝ :=
  ∑ i : Fin 2, ∑ x : Site R R, β / 2 * ‖v x - v (x + step R R i)‖ ^ 2


/-- The ambient torus energy has its literal value on the spins. -/
theorem torusPotential_eq {n R : ℕ} [NeZero R] (β : ℝ)
    (q : Config (Site R R) n) :
    torusPotential β R n (ambient q) = torusEnergy β q := by
  simp [torusPotential, torusEnergy, energyOn, bondsMeeting_univ, bondEnergy, ambient]

private theorem bond_deriv {ι : Type} [Fintype ι] {n : ℕ} (β : ℝ)
    (x y : ι) (v w : ι → Amb n) :
    fderiv ℝ (fun u : ι → Amb n => β / 2 * ‖u x - u y‖ ^ 2) v w =
      β * ⟪v x - v y, w x - w y⟫_ℝ := by
  let D : (ι → Amb n) →L[ℝ] Amb n := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => Amb n) x -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => Amb n) y
  have hd := (D.hasFDerivAt (x := v)).norm_sq.const_mul (β / 2)
  change HasFDerivAt (fun u : ι → Amb n => β / 2 * ‖u x - u y‖ ^ 2) _ v at hd
  rw [hd.fderiv]
  simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, D, sub_apply, ContinuousLinearMap.proj_apply]
  ring

/-- The single-site rotation derivative of the nearest-neighbour torus energy
reads exactly the neighbouring spins. -/
theorem torusPotential_score {n R : ℕ} [NeZero R] (β : ℝ)
    (x : Site R R) (A : Amb n →L[ℝ] Amb n) (v : Site R R → Amb n) :
    rotDeriv x A (torusPotential β R n) v =
      ∑ i : Fin 2, β * (⟪v x - v (x + step R R i), A (v x)⟫_ℝ +
        ⟪v x - v (x - step R R i), A (v x)⟫_ℝ) := by
  let F (i : Fin 2) (y : Site R R) (u : Site R R → Amb n) :=
    β / 2 * ‖u y - u (y + step R R i)‖ ^ 2
  have hF (i : Fin 2) (y : Site R R) : Differentiable ℝ (F i y) := by
    apply ContDiff.differentiable (n := (1 : ℕ))
    · unfold F
      exact contDiff_const.mul (((contDiff_apply ℝ (Amb n) y).sub
        (contDiff_apply ℝ (Amb n) (y + step R R i))).norm_sq ℝ)
    · norm_num
  have hsum (i : Fin 2) : Differentiable ℝ (fun u => ∑ y, F i y u) :=
    Differentiable.fun_sum fun y _ => hF i y
  unfold rotDeriv torusPotential
  change fderiv ℝ (fun u => ∑ i, ∑ y, F i y u) v _ = _
  rw [fderiv_fun_sum (fun i _ => hsum i v), sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_fun_sum (fun y _ => hF i y v), sum_apply]
  let w := siteGenerator x A v
  change (∑ y, fderiv ℝ (F i y) v w) = _
  simp only [F, bond_deriv, inner_sub_right]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  have hw (y : Site R R) : w y = if y = x then A (v x) else 0 := by
    simp [w, siteGenerator, ContinuousLinearMap.single_apply, Pi.single_apply]
  have h₁ : (∑ y : Site R R, ⟪v y - v (y + step R R i), w y⟫_ℝ) =
      ⟪v x - v (x + step R R i), A (v x)⟫_ℝ := by
    simp only [hw]
    simp only [apply_ite, inner_zero_right, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h₂ : (∑ y : Site R R, ⟪v y - v (y + step R R i), w (y + step R R i)⟫_ℝ) =
      -⟪v x - v (x - step R R i), A (v x)⟫_ℝ := by
    rw [← Equiv.sum_comp (Equiv.addRight (-step R R i))]
    change (∑ y : Site R R, ⟪v (y + -step R R i) -
      v (y + -step R R i + step R R i), w (y + -step R R i + step R R i)⟫_ℝ) = _
    simp only [← sub_eq_add_neg, sub_add_cancel, hw, apply_ite, inner_zero_right,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← inner_neg_left, neg_sub]
  rw [h₁, h₂]
  ring

/-- The ambient energy is smooth at every configuration. -/
theorem torusPotential_smooth (β : ℝ) (R n : ℕ) [NeZero R] :
    ContDiff ℝ (⊤ : ℕ∞) (torusPotential β R n) := by
  exact TorusProcessExists.torusAmbientEnergy_smooth β R n

private theorem sum_embedding {ι J : Type} [Fintype ι] [Fintype J] [DecidableEq ι]
    (e : J ↪ ι) (f : ι → ℝ) (hf : ∀ x ∉ Set.range e, f x = 0) :
    ∑ x, f x = ∑ j, f (e j) := by
  classical
  rw [← Finset.sum_image (s := Finset.univ) e.injective.injOn]
  symm
  exact Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => hf x (by simpa using hx))

/-- The generator of a smooth cylinder function sums only over the embedded
sites, with the full potential's rotation derivatives at those sites. -/
theorem spinGen_restrict {ι J : Type} [Fintype ι] [Fintype J] [DecidableEq ι]
    [DecidableEq J] {n : ℕ} (e : J ↪ ι)
    (V : (ι → Amb n) → ℝ) (F : (J → Amb n) → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (v : ι → Amb n) :
    spinDiffusionGen V (F ∘ patchRestriction e) v =
      (∑ j, ∑ a : RotPlane n,
        rotDeriv j (planeGenerator a) (rotDeriv j (planeGenerator a) F)
          (patchRestriction e v)) -
      ∑ j, ∑ a : RotPlane n, rotDeriv (e j) (planeGenerator a) V v *
        rotDeriv j (planeGenerator a) F (patchRestriction e v) := by
  have hdiff := hF.differentiable (by simp)
  unfold spinDiffusionGen freeSpinGen
  rw [sum_embedding e (fun x => ∑ a : RotPlane n, rotDeriv x (planeGenerator a)
       (rotDeriv x (planeGenerator a) (F ∘ patchRestriction e)) v) ?_,
    sum_embedding e (fun x => ∑ a : RotPlane n, rotDeriv x (planeGenerator a) V v *
      rotDeriv x (planeGenerator a) (F ∘ patchRestriction e) v) ?_]
  · congr 1
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
      have he : rotDeriv (e j) (planeGenerator a) (F ∘ patchRestriction e) =
          rotDeriv j (planeGenerator a) F ∘ patchRestriction e :=
        funext fun w => rotDeriv_restrict_hit e j _ F w (hdiff _)
      rw [he, rotDeriv_restrict_hit e j _ _ _]
      exact (TorusProcessExists.rotation_smooth hF j _).differentiable (by simp) _
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
      rw [rotDeriv_restrict_hit e j _ F v (hdiff _)]
  · intro x hx
    simp only [rotDeriv_restrict_miss e x _ F v (hdiff _) hx, mul_zero, Finset.sum_const_zero]
  · intro x hx
    have he (a : RotPlane n) :
        rotDeriv x (planeGenerator a) (F ∘ patchRestriction e) = fun _ => 0 :=
      funext fun w => rotDeriv_restrict_miss e x _ F w (hdiff _) hx
    simp only [he, rotDeriv, fderiv_const_apply, zero_apply, Finset.sum_const_zero]

/-- A smooth field residual is continuous on the spins and has the required
complex L² generator representatives. -/
theorem source_representatives {n R : ℕ} [NeZero R] (hn : 0 < n) (β r : ℝ)
    (Y : (E2 → ℝ) → (Site R R → Amb n) → Amb n)
    (hY : ∀ f, ContDiff ℝ (⊤ : ℕ∞) (Y f)) (f : E2 → ℝ) :
    let μ := torusLaw β R R n
    let U := fieldDriftSource β r (torusPotential β R n) Y f
    ∃ y g d : Fin n → FunL2 μ,
      (∀ i, (y i : Config (Site R R) n → ℂ) =ᵐ[μ] fun q => (Y f (ambient q) i : ℂ)) ∧
      (∀ i, Bg.Spectrum.IsGenerator (gradGraph μ) (y i) (g i)) ∧
      (∀ i, (d i : Config (Site R R) n → ℂ) =ᵐ[μ]
        fun q => (Y (fieldLap f) (ambient q) i : ℂ)) ∧
      Continuous U ∧ MemLp U 2 μ ∧
      (∀ i, (pointTime β r • g i - d i : FunL2 μ) =ᵐ[μ] fun q => U q i) := by
  dsimp only
  let μ := torusLaw β R R n
  let V := torusPotential β R n
  have hV := torusPotential_smooth β R n
  have hμ : μ = spinEnergyLaw V := TorusProcessExists.torusLaw_eq_gibbs β R n
  have hsc (f : E2 → ℝ) (i : Fin n) :
      ContDiff ℝ (⊤ : ℕ∞) (fun v => Y f v i) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hY f) :
      ContDiff ℝ (⊤ : ℕ∞) ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ Y f))
  choose y g hgen hy hg using fun i : Fin n =>
    FieldCouplingProof.real_test_generator hn V hV μ hμ _ (hsc f i)
  have hd (i : Fin n) : MemLp (fun q : Config (Site R R) n =>
      (Y (fieldLap f) (ambient q) i : ℂ)) 2 μ :=
    MassAngleMoments.continuous_memLp _ (Complex.continuous_ofReal.comp
      ((hsc (fieldLap f) i).continuous.comp TorusProcessExists.continuous_ambientConfig))
  let d := fun i => (hd i).toLp _
  have hU : Continuous (fieldDriftSource β r V Y f) := by
    unfold fieldDriftSource toC
    apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℂ)).comp
    apply continuous_pi
    intro i
    apply Complex.continuous_ofReal.comp
    have hs := FieldReverse.generator_smooth hV (hsc f i)
    exact ((hs.continuous.comp TorusProcessExists.continuous_ambientConfig).const_mul _).sub
      ((hsc (fieldLap f) i).continuous.comp TorusProcessExists.continuous_ambientConfig)
  refine ⟨y, g, d, hy, hgen, fun i => (hd i).coeFn_toLp, hU,
    MassAngleMoments.continuous_memLp _ hU, ?_⟩
  intro i
  filter_upwards [Lp.coeFn_sub (pointTime β r • g i) (d i),
    Lp.coeFn_smul (pointTime β r) (g i), hg i, (hd i).coeFn_toLp] with q h₁ h₂ h₃ h₄
  rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply, h₃, show d i q = _ from h₄]
  simp [fieldDriftSource, toC, V, Complex.real_smul]

end

end SigmaModel.FieldDriftPatchAux
