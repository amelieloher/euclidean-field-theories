module

public import SigmaModel.Statements.Bg.Forms.Mixed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Label cutoffs for ScreenLocalTail
Multiplication, site energies and the cutoff error in L5786–L5792.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.ScreenLocalTail

open FormCalc

variable {ι : Type} [Fintype ι] {n p : ℕ} {ν : Measure (Config ι n)}

private noncomputable def arrayMul (Φ : (Fin p → ι) → ℝ) : Arr ℝ ι n p →L[ℝ] Arr ℝ ι n p :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => WithLp.toLp 2 fun I => Φ (labels I) * A I
      map_add' := fun A B => PiLp.ext fun I => by simp [mul_add]
      map_smul' := fun z A => PiLp.ext fun I => by simp [mul_left_comm] }

private theorem arrayMul_fibre (Φ : (Fin p → ι) → ℝ)
    (hs : ∀ (σ : Equiv.Perm (Fin p)) l, Φ (l ∘ σ) = Φ l)
    {q : Config ι n} {A : Arr ℝ ι n p} (hA : A ∈ fibre ℝ q p) :
    arrayMul Φ A ∈ fibre ℝ q p := by
  classical
  constructor
  · intro I k l hkl
    change Φ (labels I ∘ Equiv.swap k l) * A (I ∘ Equiv.swap k l) = -(Φ (labels I) * A I)
    rw [hs, hA.1 I k l hkl, mul_neg]
  · intro I k x
    have h (i : Fin n) : labels (Function.update I k (x, i)) = Function.update (labels I) k x := by
      funext j
      by_cases hj : j = k <;> simp [labels, hj]
    change ∑ i, (q x : Amb n) i * (Φ (labels (Function.update I k (x, i))) *
      A (Function.update I k (x, i))) = 0
    simp_rw [h, mul_left_comm ((q x : Amb n) _) (Φ _)]
    rw [← Finset.mul_sum]
    change Φ _ * (∑ i, (q x : Amb n) i * A (Function.update I k (x, i))) = 0
    rw [show (∑ i, (q x : Amb n) i * A (Function.update I k (x, i))) = 0 from hA.2 I k x,
      mul_zero]

theorem exists_labelMul (Φ : (Fin p → ι) → ℝ)
    (hs : ∀ (σ : Equiv.Perm (Fin p)) l, Φ (l ∘ σ) = Φ l) (V : FormSp ℝ ν p) :
    ∃ V' : FormSp ℝ ν p, IsLabelMul Φ V V' := by
  let A := (arrayMul (n := n) Φ).compLpL 2 ν V.val
  have h : A =ᵐ[ν] fun q => arrayMul Φ (V.val q) := (arrayMul Φ).coeFn_compLpL V.val
  refine ⟨⟨A, ?_⟩, ?_⟩
  · change ∀ᵐ q ∂ν, A q ∈ fibre ℝ q p
    filter_upwards [h, V.property] with q he hf
    exact he.symm ▸ arrayMul_fibre Φ hs hf
  · filter_upwards [h] with q he I
    change A q I = _
    rw [he]
    rfl

theorem inner_zero_of_labels {Φ : (Fin p → ι) → ℝ} {V V' U : FormSp ℝ ν p}
    (hV : IsLabelMul Φ V V')
    (hU : ∀ᵐ q ∂ν, ∀ I : Idx ι n p, Φ (labels I) ≠ 0 → U.val q I = 0) :
    ⟪V', U⟫_ℝ = 0 := by
  classical
  change ⟪V'.val, U.val⟫_ℝ = 0
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hV, hU] with q hq hq'
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  apply Finset.sum_eq_zero
  intro I _
  change U.val q I * star (V'.val q I) = 0
  rw [show V'.val q I = Φ (labels I) * V.val q I from hq I]
  by_cases h : Φ (labels I) = 0
  · simp [h]
  · simp [hq' I h]

private theorem coeff_memLp (V : FormSp ℝ ν p) (I : Idx ι n p) :
    MemLp (fun q => V.val q I) 2 ν := by
  exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Idx ι n p => ℝ) I).comp_memLp V.val

private theorem coeff_product_integrable (V : FormSp ℝ ν p) (I J : Idx ι n p) :
    Integrable (fun q => V.val q I * V.val q J) ν := by
  have h := L2.integrable_inner (𝕜 := ℝ) ((coeff_memLp V I).toLp _) ((coeff_memLp V J).toLp _)
  apply h.congr
  filter_upwards [(coeff_memLp V I).coeFn_toLp, (coeff_memLp V J).coeFn_toLp] with q hi hj
  simp [hi, hj, mul_comm]

private theorem site_integrable (V : FormSp ℝ ν (p + 1)) (x : ι) :
    Integrable (fun q => ∑ i : Fin n, ∑ I : Idx ι n p, (V.val q (Fin.cons (x, i) I)) ^ 2) ν := by
  apply integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun I _ => ?_
  exact (coeff_memLp V (Fin.cons (x, i) I)).integrable_sq

theorem siteEnergy_nonneg (V : FormSp ℝ ν (p + 1)) (x : ι) : 0 ≤ siteEnergy V x := by
  exact integral_nonneg fun q => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun I _ =>
    sq_nonneg _

private theorem siteEnergy_eq (V : FormSp ℝ ν (p + 1)) (x : ι) :
    siteEnergy V x = ∫ q, ∑ i : Fin n, ∑ I : Idx ι n p, (V.val q (Fin.cons (x, i) I)) ^ 2 ∂ν := by
  simp only [siteEnergy, Real.norm_eq_abs, sq_abs]

theorem sum_siteEnergy (V : FormSp ℝ ν (p + 1)) : ∑ x, siteEnergy V x = ‖V‖ ^ 2 := by
  simp_rw [siteEnergy_eq]
  rw [← integral_finsetSum _ fun x _ => site_integrable V x, ← real_inner_self_eq_norm_sq]
  change _ = ⟪V.val, V.val⟫_ℝ
  rw [L2.inner_def]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro q
  dsimp only
  rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  let f (b : (ι × Fin n) × Idx ι n p) := (V.val q (Fin.cons b.1 b.2)) ^ 2
  calc
    _ = ∑ b : ι × Fin n, ∑ I : Idx ι n p, f (b, I) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ b : (ι × Fin n) × Idx ι n p, f b := (Fintype.sum_prod_type f).symm
    _ = _ := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (p + 1) => ι × Fin n)) _ _
      fun _ => rfl

theorem cutoff_siteEnergy_le (V V' : FormSp ℝ ν (p + 1)) (b : ℝ)
    (Φ : (Fin (p + 1) → ι) → ℝ) (hV : IsLabelMul Φ V V') (x : ι)
    (hΦ : ∀ l : Fin p → ι, b ≤ (Φ (Fin.cons x l)) ^ 2) :
    b * siteEnergy V x ≤ siteEnergy V' x := by
  rw [siteEnergy_eq, siteEnergy_eq, ← integral_const_mul]
  apply integral_mono_ae ((site_integrable V x).const_mul _) (site_integrable V' x)
  filter_upwards [hV] with q hq
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum fun I _ => ?_
  rw [show V'.val q (Fin.cons (x, i) I) = Φ (labels (Fin.cons (x, i) I)) *
      V.val q (Fin.cons (x, i) I) from hq _, mul_pow]
  have he : labels (Fin.cons (x, i) I) = Fin.cons x (labels I) := by
    funext k
    exact Fin.cases rfl (fun _ => rfl) k
  rw [he]
  exact mul_le_mul_of_nonneg_right (hΦ (labels I)) (sq_nonneg _)

private theorem bond_integral_bound (V : FormSp ℝ ν (p + 1)) (Φ : (Fin (p + 1) → ι) → ℝ)
    {x y : ι} {L : ℝ} (h : ∀ l, cutoffDiff Φ x y l ^ 2 ≤ L) :
    (∫ q, ∑ i : Fin n, ∑ I : Idx ι n p, cutoffDiff Φ x y (labels I) ^ 2 *
      RCLike.re ((starRingEnd ℝ) (V.val q (Fin.cons (x, i) I)) *
        V.val q (Fin.cons (y, i) I)) ∂ν) ≤ L * (siteEnergy V x + siteEnergy V y) / 2 := by
  have hi : Integrable (fun q => ∑ i : Fin n, ∑ I : Idx ι n p,
      cutoffDiff Φ x y (labels I) ^ 2 * (V.val q (Fin.cons (x, i) I) *
        V.val q (Fin.cons (y, i) I))) ν :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun I _ =>
      (coeff_product_integrable V _ _).const_mul _
  simp only [starRingEnd_apply, star_trivial, RCLike.re_to_real]
  rw [siteEnergy_eq, siteEnergy_eq, ← integral_add (site_integrable V x) (site_integrable V y),
    ← integral_const_mul, ← integral_div]
  apply integral_mono hi
    (((site_integrable V x).add (site_integrable V y)).const_mul L |>.div_const 2)
  intro q
  dsimp only
  simp only [Pi.add_apply, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun I _ => ?_
  let u := V.val q (Fin.cons (x, i) I)
  let v := V.val q (Fin.cons (y, i) I)
  let d := cutoffDiff Φ x y (labels I)
  change d ^ 2 * (u * v) ≤ L * (u ^ 2 + v ^ 2) / 2
  calc
    _ ≤ d ^ 2 * ((u ^ 2 + v ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (u - v)]) (sq_nonneg _)
    _ ≤ L * ((u ^ 2 + v ^ 2) / 2) :=
      mul_le_mul_of_nonneg_right (h _) (by positivity)
    _ = _ := by ring

theorem cutoffError_layer (V : FormSp ℝ ν (p + 1)) (Φ : (Fin (p + 1) → ι) → ℝ)
    (β h : ℝ) (c : ι → ι → ℝ) (s : ι → ℝ) (S : ι → Prop) [DecidablePred S]
    (hβ : 0 < β) (hh : 1 ≤ h) (hc : ∀ x y, 0 ≤ c x y) (hsym : ∀ x y, c x y = c y x)
    (hrow : ∀ x, ∑ y, c x y ≤ 4) (hs : ∀ x, 0 ≤ s x ∧ s x ≤ h)
    (hedge : ∀ x y l, c x y ≠ 0 → cutoffDiff Φ x y l ≠ 0 →
      S x ∧ S y ∧ |cutoffDiff Φ x y l| ≤ 1 / (4 * h)) :
    cutoffError β c (fun x => s x / √β) Φ V ≤
      ((p + 1 : ℕ) : ℝ) / 8 * ∑ x, if S x then siteEnergy V x else 0 := by
  classical
  let e (x : ι) := if S x then siteEnergy V x else 0
  have he (x : ι) : 0 ≤ e x := by by_cases hx : S x <;> simp [e, hx, siteEnergy_nonneg]
  have hp : 0 < 4 * h := by linarith
  have hsqrt : (√β) ^ 2 = β := Real.sq_sqrt hβ.le
  have hsqrt0 : √β ≠ 0 := (Real.sqrt_pos.2 hβ).ne'
  have hscale (x y : ι) : β * c x y * (s x / √β) * (s y / √β) =
      c x y * (s x * s y) := by
    field_simp
    rw [hsqrt]
    ring
  have hb (x y : ι) :
      c x y * (s x * s y) *
          (∫ q, ∑ i : Fin n, ∑ I : Idx ι n p, cutoffDiff Φ x y (labels I) ^ 2 *
            RCLike.re ((starRingEnd ℝ) (V.val q (Fin.cons (x, i) I)) *
              V.val q (Fin.cons (y, i) I)) ∂ν) ≤ c x y * (e x + e y) / 32 := by
    by_cases hd : c x y = 0
    · simp [hd]
    by_cases hxy : S x ∧ S y
    · have hdiff : ∀ l, cutoffDiff Φ x y l ^ 2 ≤ (1 / (4 * h)) ^ 2 := by
        intro l
        by_cases hl : cutoffDiff Φ x y l = 0
        · simpa only [hl, zero_pow (by decide : 2 ≠ 0)] using sq_nonneg (1 / (4 * h))
        · rw [← sq_abs (cutoffDiff Φ x y l)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hedge x y l hd hl).2.2 2
      have hb := bond_integral_bound V Φ hdiff
      have hh₀ : 0 ≤ h := by linarith
      have hsxy := mul_le_mul (hs x).2 (hs y).2 (hs y).1 hh₀
      have hE : 0 ≤ (1 / (4 * h)) ^ 2 * (siteEnergy V x + siteEnergy V y) / 2 := by
        positivity [siteEnergy_nonneg V x, siteEnergy_nonneg V y]
      calc
        _ ≤ c x y * (s x * s y) * ((1 / (4 * h)) ^ 2 *
            (siteEnergy V x + siteEnergy V y) / 2) :=
          mul_le_mul_of_nonneg_left hb (mul_nonneg (hc x y) (mul_nonneg (hs x).1 (hs y).1))
        _ ≤ c x y * (h * h) * ((1 / (4 * h)) ^ 2 *
            (siteEnergy V x + siteEnergy V y) / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsxy (hc x y)) hE
        _ = _ := by
          simp only [e, ite_eq_left hxy.1, ite_eq_left hxy.2]
          have hh' : h ≠ 0 := by linarith
          field_simp
          ring
    · have hz (l) : cutoffDiff Φ x y l = 0 := by
        by_contra hl
        exact hxy ⟨(hedge x y l hd hl).1, (hedge x y l hd hl).2.1⟩
      simp only [hz, zero_pow (by decide : 2 ≠ 0), zero_mul,
        Finset.sum_const_zero, integral_zero, mul_zero]
      exact div_nonneg (mul_nonneg (hc x y) (add_nonneg (he x) (he y))) (by norm_num)
  have hsum : (∑ x, ∑ y, c x y * (e x + e y) / 32) ≤ (∑ x, e x) / 4 := by
    have hr : (∑ x, ∑ y, c x y * e x) ≤ 4 * ∑ x, e x := by
      simp only [← Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hrow x) (he x)
    have hswap : (∑ x, ∑ y, c x y * e y) = ∑ x, ∑ y, c x y * e x := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hsym y x]
    simp only [← Finset.sum_div, mul_add, Finset.sum_add_distrib, hswap]
    linarith
  unfold cutoffError
  simp only [hscale]
  have hb' := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset ι)) =>
    Finset.sum_le_sum (fun y (_ : y ∈ (Finset.univ : Finset ι)) => hb x y))
  calc
    _ ≤ ((p + 1 : ℕ) : ℝ) / 2 * ((∑ x, e x) / 4) :=
      mul_le_mul_of_nonneg_left (hb'.trans hsum) (by positivity)
    _ = _ := by ring

end SigmaModel.ScreenLocalTail
