module

public import SigmaModel.Proofs.Cost.FixedRotation.Norm
public import SigmaModel.Proofs.Cost.FixedRotation.Scales
public import SigmaModel.Proofs.Cost.FixedRotation.Support

/-! The slow-norm summation for CostFixedRotation, L4953–L4961 and L4988. -/

public section

open MeasureTheory
open scoped ENNReal
namespace SigmaModel.CostFixedRotation

open FormCalc CostTraceLow CostPathLength

variable {n J L : ℕ} [NeZero L] {t : ℕ → ℕ} [∀ i, NeZero (t i)]
local notation "X" => rectChain t t
local notation "G" => Site (t 0) (t 0)
local notation "Ξ" => TorusChain.LocHistory (rectChain t t) J n

theorem liftedHat_scale (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid) (b : ℕ → ℝ)
    {i : ℕ} (F : FutureArray X n J i) (c : ℝ) :
    (X).pinHatOne D g b i (F.scale c).coeff = c • (X).pinHatOne D g b i F.coeff := by
  rw [liftHatOne_eq, liftHatOne_eq]
  funext η I
  unfold hatArray TorusChain.liftHat
  simp_rw [liftedForm_scale]
  change (∫ V, c * liftedForm D F (Fin.cases η V) I ∂(X).liftFutureLaw g b η) =
    c * ∫ V, liftedForm D F (Fin.cases η V) I ∂(X).liftFutureLaw g b η
  exact integral_const_mul _ _

theorem scaled_back (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid) (b Ag : ℕ → ℝ)
    (hn : 3 ≤ n) (hreg : ∀ i < J, (g i).IsRegular Ag ∧ 0 < b i)
    (β r m : ℝ) (Q : Finset G) {i : ℕ} (hi : i ≤ J)
    (hs : ∀ l < i, LiftSmoothKernel ((D l).kernel X l))
    (F : FutureArray X n J i) (c : ℝ) (hc : 0 < c) (C : ℝ) (_hC : 0 ≤ C)
    (hUnit : slowNorm β r Q m ((X).pinHatOne D g b i (F.scale c⁻¹).coeff)
      (torusLaw β (t 0) (t 0) n) ≤ ENNReal.ofReal C) :
    slowNorm β r Q m ((X).pinHatOne D g b i F.coeff)
      (torusLaw β (t 0) (t 0) n) ≤ ENNReal.ofReal (c*C) := by
  have hF : (X).pinHatOne D g b i F.coeff =
      c • (X).pinHatOne D g b i (F.scale c⁻¹).coeff := by
    rw [liftedHat_scale, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  rw [hF, slowNorm_smul _ _ (by omega : 0 < n)]
  · rw [abs_of_pos hc, ENNReal.ofReal_mul hc.le]
    gcongr
  · rw [liftHatOne_eq]
    exact hatArray_component X g b Ag (by omega) β hreg _
      (liftedForm_continuous D hi hs (F.scale c⁻¹))

theorem slowNorm_split (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid) (b Ag : ℕ → ℝ)
    (hn : 3 ≤ n) (hreg : ∀ i < J, (g i).IsRegular Ag ∧ 0 < b i)
    (β r m : ℝ) (hm : 1 ≤ m) (Q : Finset G) {i : ℕ} (hi : i ≤ J)
    (hs : ∀ l < i, LiftSmoothKernel ((D l).kernel X l))
    (F : FutureArray X n J i) :
    slowNorm β r Q m ((X).pinHatOne D g b i F.coeff) (torusLaw β (t 0) (t 0) n) ≤
      slowNorm β r Q m ((X).pinHatOne D g b i (F.horizontal hi).coeff)
        (torusLaw β (t 0) (t 0) n) +
      slowNorm β r Q m ((X).pinHatOne D g b i (F.vertical hi).coeff)
        (torusLaw β (t 0) (t 0) n) := by
  rw [liftHatOne_eq, liftHatOne_eq, liftHatOne_eq]
  have he : liftedForm D F = fun q => liftedForm D (F.horizontal hi) q +
      liftedForm D (F.vertical hi) q := funext (liftedForm_split D hi F)
  rw [he]
  exact slowNorm_hat_add t g b Ag (by omega) hreg β r m hm Q _ _
    (liftedForm_continuous D hi hs _) (liftedForm_continuous D hi hs _)

theorem slowNorm_telescope (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid) (b Ag : ℕ → ℝ)
    (hn : 3 ≤ n) (hreg : ∀ i < J, (g i).IsRegular Ag ∧ 0 < b i)
    (β r m : ℝ) (hm : 1 ≤ m) (Q : Finset G) {k : ℕ} (hk : k ≤ J)
    (hs : ∀ l < k, LiftSmoothKernel ((D l).kernel X l))
    (F : FutureArray X n J k) :
    slowNorm β r Q m (CostLiftOne.copyHat g b k (fun a q => F.coeff q a))
      (torusLaw β (t 0) (t 0) n) ≤
      slowNorm β r Q m ((X).pinHatOne D g b k F.coeff) (torusLaw β (t 0) (t 0) n) +
      ∑ l : Fin k, slowNorm β r Q m
        ((X).pinHatOne D g b l (F.defect D g hk l.isLt (hs l l.isLt)).coeff)
        (torusLaw β (t 0) (t 0) n) := by
  classical
  let f (l : Fin k) := liftedForm D (F.defect D g hk l.isLt (hs l l.isLt))
  have hcopy : CostLiftOne.copyHat g b k (fun a q => F.coeff q a) =
      hatArray X g b (fun ω => liftedForm D F ω + ∑ l, f l ω) := by
    funext η I
    unfold CostLiftOne.copyHat hatArray
    simp_rw [liftedForm_telescope D g F hk hs]
    rfl
  rw [hcopy, liftHatOne_eq]
  simp_rw [liftHatOne_eq]
  have hf (l : Fin k) : Continuous (f l) :=
    liftedForm_continuous D (l.isLt.le.trans hk) (fun i hi => hs i (hi.trans l.isLt)) _
  refine (slowNorm_hat_add t g b Ag (by omega) hreg β r m hm Q _ _
    (liftedForm_continuous D hk hs F) (continuous_finsetSum _ fun l _ => hf l)).trans ?_
  gcongr
  exact slowNorm_hat_sum t g b Ag (by omega) hreg β r m hm Q Finset.univ f (fun l _ => hf l)

theorem scaled_unit_properties {i : ℕ} (F : FutureArray X n J i) (hi : i ≤ J)
    (c : ℝ) (hc : 0 < c) (hF : ∀ q x, ‖liftAtSite (F.coeff q) x‖ ≤ c)
    (hfix : ∀ q x, liftGenerator (F.coeff q) x (q ⟨i,by omega⟩ x) = 0) :
    ∀ q x, ‖liftAtSite ((F.scale c⁻¹).coeff q) x‖ ≤ 1 ∧
      liftGenerator ((F.scale c⁻¹).coeff q) x (q ⟨i,by omega⟩ x) = 0 := by
  intro q x
  have he : liftAtSite ((F.scale c⁻¹).coeff q) x = c⁻¹ • liftAtSite (F.coeff q) x := rfl
  constructor
  · rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hF q x) (by positivity)).trans_eq (inv_mul_cancel₀ hc.ne')
  · have he' : liftGenerator ((F.scale c⁻¹).coeff q) x =
        c⁻¹ • liftGenerator (F.coeff q) x := by
      unfold liftGenerator
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro τ _
      exact mul_smul _ _ _
    rw [he',smul_apply,hfix,smul_zero]

/-- Collect the vertical and horizontal estimates after applying the two numerical sums. -/
theorem final_sum (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid) (b Ag : ℕ → ℝ)
    (hn : 3 ≤ n) (hreg : ∀ i < J, (g i).IsRegular Ag ∧ 0 < b i)
    (β r m : ℝ) (hm : 1 ≤ m) (Q : Finset G) {k j : ℕ} (hk : k ≤ J)
    (hs : ∀ l < k, LiftSmoothKernel ((D l).kernel X l)) (F : FutureArray X n J k)
    (B : ℕ → ℝ) (A : ℝ≥0∞) (hA : A ≠ ∞)
    (Cv Ch Sv Sh : ℝ) (hv : 0 ≤ Cv) (hh : 0 ≤ Ch) (hSv : 0 ≤ Sv) (_hSh : 0 ≤ Sh)
    (hβ : 0 < β) (hB : ∀ i ≤ k, 1 ≤ B i)
    (hV : slowNorm β r Q m ((X).pinHatOne D g b k F.coeff)
      (torusLaw β (t 0) (t 0) n) ≤
      ENNReal.ofReal (Cv * B k * (L : ℝ)^j * Real.sqrt (B k/β) * B k^(-7 : ℝ)))
    (hD : ∀ l : Fin k, let F' := F.defect D g hk l.isLt (hs l l.isLt)
      slowNorm β r Q m ((X).pinHatOne D g b l (F'.vertical (l.isLt.le.trans hk)).coeff)
        (torusLaw β (t 0) (t 0) n) ≤
        ENNReal.ofReal (Cv * B k * (L : ℝ)^j * Real.sqrt (B l/β) * B l^(-7 : ℝ)))
    (hH : ∀ l : Fin k, let F' := F.defect D g hk l.isLt (hs l l.isLt)
      slowNorm β r Q m ((X).pinHatOne D g b l (F'.horizontal (l.isLt.le.trans hk)).coeff)
        (torusLaw β (t 0) (t 0) n) ≤
        ENNReal.ofReal (Ch * (L : ℝ)^l.val * Real.sqrt (B l/β) *
          B k^(-1/2 : ℝ) * (1+(k-l.val : ℕ)) * (L : ℝ)^((k-l.val : ℕ)/(2 : ℝ)) *
          ((L : ℝ)^j / (L : ℝ)^k * A.toReal)))
    (hSumV : B k * (∑ l ∈ Finset.range (k+1), Real.sqrt (B l/B k) *
      B l^(-7 : ℝ)) ≤ Sv * B k^(-5 : ℝ))
    (hSumH : (∑ l ∈ Finset.range k, (L : ℝ)^l * Real.sqrt (B l/B k) *
      (1+(k-l : ℕ)) * (L : ℝ)^((k-l : ℕ)/(2 : ℝ))) ≤ Sh*(L : ℝ)^k) :
    slowNorm β r Q m (CostLiftOne.copyHat g b k (fun a q => F.coeff q a))
      (torusLaw β (t 0) (t 0) n) ≤
      ENNReal.ofReal (max (Cv*Sv) (Ch*Sh) * (L : ℝ)^j * Real.sqrt (B k/β)) *
        (ENNReal.ofReal (B k^(-1/2 : ℝ)) * A + ENNReal.ofReal (B k^(-5 : ℝ))) := by
  have hBk : 0 < B k := zero_lt_one.trans_le (hB k le_rfl)
  have hroot (l : ℕ) (hl : l ≤ k) :
      Real.sqrt (B l/β) = Real.sqrt (B k/β) * Real.sqrt (B l/B k) := by
    rw [← Real.sqrt_mul (by positivity), show B k/β*(B l/B k) = B l/β by field_simp]
  let v (l : ℕ) := Cv * B k * (L : ℝ)^j * Real.sqrt (B l/β) * B l^(-7 : ℝ)
  let h (l : ℕ) := Ch * (L : ℝ)^l * Real.sqrt (B l/β) *
    B k^(-1/2 : ℝ) * (1+(k-l : ℕ)) * (L : ℝ)^((k-l : ℕ)/(2 : ℝ)) *
    ((L : ℝ)^j/(L : ℝ)^k*A.toReal)
  have hv' l (hl : l ≤ k) : 0 ≤ v l := by
    have hb := zero_lt_one.trans_le (hB l hl)
    dsimp [v]
    positivity
  have hh' l (hl : l ≤ k) : 0 ≤ h l := by dsimp [h]; positivity
  have hbound := slowNorm_telescope D g b Ag hn hreg β r m hm Q hk hs F
  refine hbound.trans ?_
  calc
    _ ≤ ENNReal.ofReal (v k) + ∑ l : Fin k, (ENNReal.ofReal (v l) +
        ENNReal.ofReal (h l)) := by
      apply add_le_add hV
      apply Finset.sum_le_sum
      intro l _
      refine (slowNorm_split D g b Ag hn hreg β r m hm Q (l.isLt.le.trans hk)
        (fun i hi => hs i (hi.trans l.isLt)) _).trans ?_
      exact (add_le_add (hH l) (hD l)).trans_eq (add_comm _ _)
    _ = ENNReal.ofReal ((∑ l ∈ Finset.range (k+1), v l) +
          ∑ l ∈ Finset.range k, h l) := by
      rw [Finset.sum_add_distrib, ← add_assoc,
        Fin.sum_univ_eq_sum_range (fun l => ENNReal.ofReal (v l)),
        Fin.sum_univ_eq_sum_range (fun l => ENNReal.ofReal (h l)),
        ← ENNReal.ofReal_sum_of_nonneg,
        ← ENNReal.ofReal_sum_of_nonneg, ← ENNReal.ofReal_add, add_comm (v k),
        ← Finset.sum_range_succ, ← ENNReal.ofReal_add]
      all_goals
        first
        | exact hv' k le_rfl
        | apply Finset.sum_nonneg
          intro l hl
          first
          | exact hv' l (by have := Finset.mem_range.mp hl; omega)
          | exact hh' l (by have := Finset.mem_range.mp hl; omega)
        | intro l hl
          first
          | exact hv' l (by have := Finset.mem_range.mp hl; omega)
          | exact hh' l (by have := Finset.mem_range.mp hl; omega)
    _ ≤ ENNReal.ofReal ((Cv*Sv)*(L : ℝ)^j*Real.sqrt (B k/β)*B k^(-5 : ℝ) +
        (Ch*Sh)*(L : ℝ)^j*Real.sqrt (B k/β)*B k^(-1/2 : ℝ)*A.toReal) := by
      apply ENNReal.ofReal_le_ofReal
      apply add_le_add
      · calc
          _ = Cv * (L : ℝ)^j * Real.sqrt (B k/β) *
              (B k * ∑ l ∈ Finset.range (k+1), Real.sqrt (B l/B k) * B l^(-7 : ℝ)) := by
            simp only [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro l hl
            dsimp [v]
            rw [hroot l (by have := Finset.mem_range.mp hl; omega)]
            ring
          _ ≤ _ := (mul_le_mul_of_nonneg_left hSumV (by positivity)).trans_eq (by ring)
      · calc
          _ = Ch * Real.sqrt (B k/β) * B k^(-1/2 : ℝ) *
              ((L : ℝ)^j/(L : ℝ)^k*A.toReal) *
              (∑ l ∈ Finset.range k, (L : ℝ)^l * Real.sqrt (B l/B k) *
                (1+(k-l : ℕ)) * (L : ℝ)^((k-l : ℕ)/(2 : ℝ))) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro l hl
            dsimp [h]
            rw [hroot l (by have := Finset.mem_range.mp hl; omega)]
            ring
          _ ≤ _ := (mul_le_mul_of_nonneg_left hSumH (by positivity)).trans_eq (by
            have hl : (L : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne L)
            field_simp)
    _ ≤ _ := by
      conv_rhs => rw [← ENNReal.ofReal_toReal hA]
      rw [← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_add]
      conv_rhs => rw [add_comm]
      apply add_le_add
      · calc
          _ = (Cv*Sv) * ((L : ℝ)^j*Real.sqrt (B k/β)*B k^(-5 : ℝ)) := by ring
          _ ≤ max (Cv*Sv) (Ch*Sh) * ((L : ℝ)^j*Real.sqrt (B k/β)*B k^(-5 : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          _ = _ := by ring
      · calc
          _ = (Ch*Sh) * ((L : ℝ)^j*Real.sqrt (B k/β)*B k^(-1/2 : ℝ)*A.toReal) := by ring
          _ ≤ max (Cv*Sv) (Ch*Sh) *
              ((L : ℝ)^j*Real.sqrt (B k/β)*B k^(-1/2 : ℝ)*A.toReal) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
          _ = _ := by ring

end SigmaModel.CostFixedRotation
