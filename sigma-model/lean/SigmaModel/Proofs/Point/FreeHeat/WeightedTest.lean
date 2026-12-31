module

public import SigmaModel.Proofs.Point.FreeHeat.Marginal
public import SigmaModel.Proofs.Bg.Forms.Penalty.GradientTests
public import SigmaModel.Proofs.Bg.Forms.Penalty.GradientGraph
public import SigmaModel.Proofs.Field.Dual.Tests

/-! Density-weighted tests for the weak equation of PointFreeGenerator,
L239–L246, L7458–L7463 and survey §3.3. -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.FreeHeat

open FormCalc Bg Bg.CostSmooth Bg.Penalty

noncomputable section

variable {ι : Type} [Fintype ι] {n : ℕ}

/-- The exponential weight of a linear field, in ambient coordinates. -/
@[expose] def fieldWeight (β c : ℝ) (g : ι → Amb n) (u : ι → Amb n) : ℝ :=
  Real.exp (β * (∑ x, inner ℝ (g x) (u x)) + c)

/-- A normalized pair law with exterior field is the free pair law times a smooth weight. -/
theorem conditional_density {t w : ℕ} (hn : 0 < n) (β : ℝ)
    (I : Finset (Site t w)) (η : Config (Site t w) n) :
    ∃ c : ℝ, condLaw β I η = (rangeFreeLaw β I).withDensity
      (fun q => ENNReal.ofReal (fieldWeight β c (exteriorField I η) (ambient q))) := by
  let g := exteriorField I η
  let U := pairPotential β (bondCount (Subtype.val : I → Site t w)) g
  let V : (I → Amb n) → ℝ :=
    pairPotential β (bondCount (Subtype.val : I → Site t w)) (fun _ => 0)
  have hV : Continuous V := by unfold V pairPotential; fun_prop
  let c := Real.log (partition V) - Real.log (partition U)
  refine ⟨c, ?_⟩
  change condLaw β I η = (normalize (expLaw V)).withDensity _
  rw [condLaw_normalizedPotential hn, normalize_expLaw_eq hn V hV]
  change expLaw (normalizedPotential U) = _
  unfold expLaw
  have h₁ : Measurable (fun q : Config I n =>
      ENNReal.ofReal (Real.exp (-normalizedPotential V (ambient q)))) := by
    unfold normalizedPotential ambient
    fun_prop
  have h₂ : Measurable (fun q : Config I n =>
      ENNReal.ofReal (fieldWeight β c g (ambient q))) := by
    unfold fieldWeight ambient
    fun_prop
  rw [← withDensity_mul _ h₁ h₂]
  congr 1
  funext q
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  unfold fieldWeight
  rw [← Real.exp_add]
  congr 2
  simp only [normalizedPotential, U, V, pairPotential, inner_zero_left,
    Finset.sum_const_zero, add_zero, c]
  ring

private def allCoords : (↥(Finset.univ : Finset ι) → Amb n) →L[ℝ] (ι → Amb n) :=
  ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj ⟨x, Finset.mem_univ x⟩

/-- A smooth function on all ambient coordinates is a cylinder on a finite site set. -/
private abbrev fullTest (H : (ι → Amb n) → ℂ)
    (hH : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H) : LocalFun ι n where
  sites := Finset.univ
  toFun := H ∘ allCoords
  smooth := hH.comp (allCoords (ι := ι) (n := n)).contDiff

private theorem fullTest_grad (H : (ι → Amb n) → ℂ)
    (hH : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H)
    (q : Config ι n) (x : ι) (i : Fin n) :
    (fullTest H hH).grad q x i = fderiv ℝ H (ambient q) (frame q (x, i)) := by
  classical
  let L := (fderiv ℝ H (ambient q)).comp
    (ContinuousLinearMap.single ℝ (fun _ : ι => Amb n) x)
  have ha (j : Fin n) : (fullTest H hH).ambGrad q x j = L (basisVec j) := by
    simp only [LocalFun.ambGrad]
    rw [dite_eq_left (show x ∈ (fullTest H hH).sites from Finset.mem_univ _)]
    let u : ↥(Finset.univ : Finset ι) → Amb n := fun y => q y
    have he : allCoords u = ambient q := rfl
    have hd := ((hH.differentiable (by simp) (allCoords u)).hasFDerivAt.comp u
      allCoords.hasFDerivAt).fderiv
    change fderiv ℝ (H ∘ allCoords) u _ = _
    rw [hd, ContinuousLinearMap.comp_apply, he]
    change _ = fderiv ℝ H (ambient q) (Pi.single x (basisVec j))
    congr 1
    funext y
    by_cases hy : y = x
    · subst y
      simp [allCoords, basisVec]
    · have hy' : (⟨y, Finset.mem_univ y⟩ : (Finset.univ : Finset ι)) ≠
          ⟨x, Finset.mem_univ x⟩ := fun h => hy (congrArg Subtype.val h)
      simp [allCoords, basisVec, hy, hy']
  have hsum (v : Amb n) : L v = ∑ j, (v j : ℂ) * L (basisVec j) := by
    conv_lhs => rw [← FormClasses.sum_smul_basisVec v]
    simp only [map_sum, map_smul, Complex.real_smul]
  change (fullTest H hH).ambGrad q x i -
    ((q x : Amb n) i : ℂ) * ∑ j, ((q x : Amb n) j : ℂ) *
      (fullTest H hH).ambGrad q x j = L (tang (q x : Amb n) (basisVec i))
  simp only [ha, tang, map_sub, map_smul, FormClasses.inner_basisVec, Complex.real_smul]
  rw [hsum (q x : Amb n)]

private theorem weight_smooth (β c : ℝ) (g : ι → Amb n) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fieldWeight β c g) := by
  unfold fieldWeight
  have hi : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun u : ι → Amb n => ∑ x, inner ℝ (g x) (u x)) :=
    ContDiff.sum fun x _ => (innerSL ℝ (g x)).contDiff.comp (contDiff_apply ℝ (Amb n) x)
  exact ((contDiff_const.mul hi).add contDiff_const).exp

/-- A test whose values are multiplied by the exponential exterior density. -/
def weightedTest (β c : ℝ) (g : ι → Amb n) (F : LocalFun ι n) : LocalFun ι n :=
  fullTest (fun u => (fieldWeight β c g u : ℂ) * extendLocal F u) (by
    have hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun u => (fieldWeight β c g u : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (weight_smooth β c g)
    exact hw.mul (extendLocal_smooth F))

theorem weightedTest_val (β c : ℝ) (g : ι → Amb n) (F : LocalFun ι n)
    (q : Config ι n) :
    (weightedTest β c g F).val q =
      (fieldWeight β c g (ambient q) : ℂ) * F.val q := by
  simp only [weightedTest, LocalFun.val, fullTest, Function.comp_apply]
  have he : allCoords (fun y : (Finset.univ : Finset ι) => (q y : Amb n)) = ambient q := rfl
  rw [he]
  rw [extendLocal_val]
  rfl

private theorem fieldWeight_deriv (β c : ℝ) (g : ι → Amb n) (u v : ι → Amb n) :
    fderiv ℝ (fieldWeight β c g) u v =
      fieldWeight β c g u * β * ∑ x, inner ℝ (g x) (v x) := by
  let L : (ι → Amb n) →L[ℝ] ℝ :=
    ∑ x, (innerSL ℝ (g x)).comp (ContinuousLinearMap.proj x)
  have hL (w : ι → Amb n) : L w = ∑ x, inner ℝ (g x) (w x) := by
    simp [L]
  have hd : HasFDerivAt (fieldWeight β c g)
      (Real.exp (β * L u + c) • (β • L)) u := by
    unfold fieldWeight
    simp_rw [← hL]
    exact ((L.hasFDerivAt.const_smul β).add_const c).exp
  rw [hd.fderiv, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, hL, hL, fieldWeight]
  ring

private theorem fieldWeight_frame (β c : ℝ) (g : ι → Amb n) (q : Config ι n)
    (x : ι) (i : Fin n) :
    fderiv ℝ (fieldWeight β c g) (ambient q) (frame q (x, i)) =
      fieldWeight β c g (ambient q) * β *
        ((g x) i - (q x : Amb n) i * inner ℝ (g x) (q x : Amb n)) := by
  classical
  rw [fieldWeight_deriv]
  congr 1
  rw [Finset.sum_eq_single x]
  · simp [frame, ambFrame, tang, inner_sub_right, inner_smul_right,
      FormClasses.inner_basisVec, ambient]
  · intro y _ hy
    simp [frame, ambFrame, Pi.single_eq_of_ne hy]
  · simp

/-- The ordinary product rule for a weighted smooth cylinder. -/
theorem weightedTest_grad (β c : ℝ) (g : ι → Amb n) (F : LocalFun ι n)
    (q : Config ι n) (x : ι) (i : Fin n) :
    (weightedTest β c g F).grad q x i =
      (fieldWeight β c g (ambient q) : ℂ) * F.grad q x i +
      Complex.ofReal (fieldWeight β c g (ambient q) * β *
        ((g x) i - (q x : Amb n) i * inner ℝ (g x) (q x : Amb n))) * F.val q := by
  unfold weightedTest
  rw [fullTest_grad]
  have hW := weight_smooth β c g
  have hC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun u => (fieldWeight β c g u : ℂ)) := Complex.ofRealCLM.contDiff.comp hW
  have hF := extendLocal_smooth F
  change (fderiv ℝ ((fun u => (fieldWeight β c g u : ℂ)) * extendLocal F)
    (ambient q)) (frame q (x, i)) = _
  rw [fderiv_mul (hC.differentiable (by simp) _) (hF.differentiable (by simp) _)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hd := (Complex.ofRealCLM.hasFDerivAt.comp (ambient q)
    (hW.differentiable (by simp) _).hasFDerivAt).fderiv
  change fderiv ℝ (fun u => (fieldWeight β c g u : ℂ)) (ambient q) = _ at hd
  rw [hd, ContinuousLinearMap.comp_apply, fieldWeight_frame,
    extendLocal_grad, extendLocal_val]
  simp only [Complex.ofRealCLM_apply]
  ring

end

end SigmaModel.FreeHeat

