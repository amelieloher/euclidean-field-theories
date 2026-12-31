module

import KPZ.Proofs.Common.Coupling
public import KPZ.Statements.Sec05.Kernel
public import KPZ.Proofs.Sec05.ContactSquare.Annealed
import KPZ.Proofs.Common.TransferDensity
import KPZ.Proofs.Sec05.Free.Heat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Free transfer normalization of the kernel bound

The bound in Step 2 of the proof of Proposition 5.13 follows by taking the endpoint factors
outside the free reverse-transfer density and then averaging the incoming
product.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.ContactSquare

/-- The product of unit-radius endpoint factors. -/
@[expose] public noncomputable def endpointFactors (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞)
    {n : ℕ} (X : Fin n → Plane) : ℝ :=
  ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
    gammaFactor η d v (min (torusNorm l (X p.1 - X p.2)) 1)

public theorem endpointFactors_nonneg {η : Mollifier} {u₀ d v : ℝ} (hw : WeakCoupling η u₀ d v)
    (l : ℝ≥0∞) {n : ℕ} (X : Fin n → Plane) : 0 ≤ endpointFactors η d v l X :=
  Finset.prod_nonneg fun _ _ => zero_le_one.trans (KPZ.one_le_gammaFactor hw (min_le_right _ _))

/-- The density of the attracted transfer before multiplication by the test. -/
@[expose] public noncomputable def weightedKernel (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞)
    {n : ℕ} (S t : ℝ) (Z X : Fin n → Plane) : ℝ :=
  (attractedKernel η d v l t Z X).toReal * (torusHeat l (S - t) X / torusHeat l S Z)

private theorem free_product_bound {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {r S : ℝ} (hr : 1 ≤ r) (hrS : r < S) (hgap : S ≤ r + 1)
    {n : ℕ} (Z X : Fin n → Plane) :
    torusHeat l (S - r) (X - Z) * (torusHeat l r X / torusHeat l S Z) ≤
      (96 / (S - r)) ^ n := by
  have hL := (ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne).ne'
  have hT (i : Fin n) : 0 ≤ transferDensity l r S (Z i) (X i) :=
    div_nonneg
      (mul_nonneg (freeHeat_periodized_pos hL (sub_pos.mpr hrS) _).le
        (freeHeat_periodized_pos hL (zero_lt_one.trans_le hr) _).le)
      (freeHeat_periodized_pos hL ((zero_lt_one.trans_le hr).trans hrS) _).le
  have hh (i : Fin n) : transferDensity l r S (Z i) (X i) ≤ 96 / (S - r) :=
    KPZ.transferDensity_le_inv_gap hl hlt hr hrS hgap _ _
  calc
    _ = ∏ i, transferDensity l r S (Z i) (X i) := by
      simp only [torusHeat, transferDensity, Finset.prod_div_distrib, Finset.prod_mul_distrib,
        Pi.sub_apply]
      ring
    _ ≤ ∏ _i : Fin n, 96 / (S - r) := Finset.prod_le_prod₀ (fun i _ => hT i) (fun i _ => hh i)
    _ = _ := by simp [div_pow]

/-- Pointwise endpoint-factor bound after multiplication by the heat ratio. -/
public theorem weightedKernel_bound (hK : KernelCloseFactors.Stmt) (η : Mollifier)
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ u₀ C : ℝ, 0 < u₀ ∧ 0 ≤ C ∧ ∀ {d v : ℝ}, WeakCoupling η u₀ d v →
    ∀ {l : ℝ≥0∞}, 1 ≤ l → l < ⊤ → ∀ {S t : ℝ}, d ^ 2 ≤ t → t ≤ 1 → 1 ≤ S - t →
    ∀ Z X : Fin n → Plane,
      attractedKernel η d v l t Z X < ⊤ ∧ 0 ≤ weightedKernel η d v l S t Z X ∧
      weightedKernel η d v l S t Z X ≤ C * t⁻¹ ^ n *
        (endpointFactors η d v l Z * endpointFactors η d v l X) := by
  obtain ⟨u₀, C, hu₀, h⟩ := hK η n hn
  refine ⟨u₀, max C 0 * 96 ^ n, hu₀, by positivity, ?_⟩
  intro d v hw l hl hlt S t hdt ht₁ hr Z X
  have ht := (pow_pos hw.d_pos 2).trans_le hdt
  have hS : 0 < S := by linarith
  have hL := (ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne).ne'
  have hheat (u : ℝ) (hu : 0 < u) (Y : Fin n → Plane) : 0 < torusHeat l u Y :=
    Finset.prod_pos fun i _ => freeHeat_periodized_pos hL hu _
  have hR : 0 ≤ torusHeat l (S - t) X / torusHeat l S Z :=
    div_nonneg (hheat _ (zero_lt_one.trans_le hr) _).le (hheat _ hS _).le
  have hb (Y : Fin n → Plane) (i j : Fin n) :
      0 ≤ gammaFactor η d v (min (torusNorm l (Y i - Y j)) (Real.sqrt t)) :=
    zero_le_one.trans (KPZ.one_le_gammaFactor hw
      ((min_le_right _ _).trans (Real.sqrt_le_one.mpr ht₁)))
  have hγ : 0 < gammaFactor η d v (Real.sqrt t) :=
    zero_lt_one.trans_le (KPZ.one_le_gammaFactor hw (Real.sqrt_le_one.mpr ht₁))
  let J (Y : Fin n → Plane) (i j : Fin n) :=
    gammaFactor η d v (min (torusNorm l (Y i - Y j)) 1)
  have hJ (Y : Fin n → Plane) (i j : Fin n) : 0 ≤ J Y i j :=
    zero_le_one.trans (KPZ.one_le_gammaFactor hw (min_le_right _ _))
  have hf (i j : Fin n) :
      gammaFactor η d v (min (torusNorm l (Z i - Z j)) (Real.sqrt t)) *
        gammaFactor η d v (min (torusNorm l (X i - X j)) (Real.sqrt t)) /
        gammaFactor η d v (Real.sqrt t) ^ 2 ≤ J Z i j * J X i j := by
    rw [sq, ← div_mul_div_comm]
    exact mul_le_mul (gammaFactor_ratio_le hw (Real.sqrt_le_one.mpr ht₁))
      (gammaFactor_ratio_le hw (Real.sqrt_le_one.mpr ht₁))
      (div_nonneg (hb X i j) hγ.le) (hJ Z i j)
  have hprod :
      (∏ i, ∏ j ∈ Finset.Ioi i,
        gammaFactor η d v (min (torusNorm l (Z i - Z j)) (Real.sqrt t)) *
        gammaFactor η d v (min (torusNorm l (X i - X j)) (Real.sqrt t)) /
        gammaFactor η d v (Real.sqrt t) ^ 2) ≤ endpointFactors η d v l Z * endpointFactors η d v l X := by
    unfold endpointFactors
    let F := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)
    have hF (p : Fin n × Fin n) : p ∈ F ↔ p.1 ∈ Finset.univ ∧ p.2 ∈ Finset.Ioi p.1 := by
      simp [F]
    change _ ≤ (∏ p ∈ F, J Z p.1 p.2) * ∏ p ∈ F, J X p.1 p.2
    rw [← Finset.prod_mul_distrib, Finset.prod_finset_product F Finset.univ Finset.Ioi hF]
    apply Finset.prod_le_prod₀
    · intro i _
      exact Finset.prod_nonneg fun j _ => div_nonneg (mul_nonneg (hb Z i j) (hb X i j)) (sq_nonneg _)
    · intro i _
      exact Finset.prod_le_prod₀
        (fun j _ => div_nonneg (mul_nonneg (hb Z i j) (hb X i j)) (sq_nonneg _))
        (fun j _ => hf i j)
  have hbound := h d v hw l hl hlt t hdt ht₁ Z X
  have hbound' : attractedKernel η d v l t Z X ≤ ENNReal.ofReal
      (max C 0 * torusHeat l t (X - Z) * (endpointFactors η d v l Z * endpointFactors η d v l X)) := by
    apply hbound.trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (hheat _ ht _).le) hprod
    · exact Finset.prod_nonneg fun i _ =>
        Finset.prod_nonneg fun j _ => div_nonneg (mul_nonneg (hb Z i j) (hb X i j)) (sq_nonneg _)
    · exact mul_nonneg (le_max_right _ _) (hheat _ ht _).le
  have htfin := hbound'.trans_lt ENNReal.ofReal_lt_top
  refine ⟨htfin, mul_nonneg ENNReal.toReal_nonneg hR, ?_⟩
  have hbR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound'
  rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (le_max_right _ _) (hheat _ ht _).le)
    (mul_nonneg (endpointFactors_nonneg hw l Z) (endpointFactors_nonneg hw l X)))] at hbR
  have hfree := free_product_bound hl hlt (S := S) hr (by linarith) (by linarith) Z X
  rw [show S - (S - t) = t by ring] at hfree
  unfold weightedKernel
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hbR hR
    _ = (max C 0 * (endpointFactors η d v l Z * endpointFactors η d v l X)) *
          (torusHeat l t (X - Z) * (torusHeat l (S - t) X / torusHeat l S Z)) := by ring
    _ ≤ (max C 0 * (endpointFactors η d v l Z * endpointFactors η d v l X)) *
          (96 / t) ^ n := by
      exact mul_le_mul_of_nonneg_left hfree
        (mul_nonneg (le_max_right _ _) (mul_nonneg (endpointFactors_nonneg hw l Z)
          (endpointFactors_nonneg hw l X)))
    _ = _ := by rw [div_eq_mul_inv, mul_pow]; ring

/-- The factor is uniformly bounded in the positions at each fixed microscopic cutoff. -/
public theorem endpointFactors_bounded {η : Mollifier} {u₀ d v : ℝ} (hw : WeakCoupling η u₀ d v)
    (l : ℝ≥0∞) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X : Fin n → Plane, endpointFactors η d v l X ≤ B := by
  let S := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)
  have he (r : ℝ) : gammaFactor η d v r ≤ gammaFactor η d v d := by
    unfold gammaFactor
    rw [max_self]
    have hm : 0 < max r d := hw.d_pos.trans_le (le_max_right _ _)
    have hlog := Real.log_le_log (one_div_pos.mpr hm) (one_div_le_one_div_of_le hw.d_pos
      (le_max_right r d))
    exact add_le_add_right (mul_le_mul_of_nonneg_left hlog
      (div_nonneg hw.coupling_pos.le (by positivity))) _
  have hn := zero_le_one.trans (KPZ.one_le_gammaFactor hw hw.d_le_one)
  refine ⟨gammaFactor η d v d ^ S.card, pow_nonneg hn _, fun X => ?_⟩
  rw [← Finset.prod_const (s := S)]
  exact Finset.prod_le_prod₀
    (fun p _ => zero_le_one.trans (KPZ.one_le_gammaFactor hw (min_le_right _ _)))
    (fun _ _ => he _)

end KPZ.ContactSquare
