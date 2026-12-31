module

public import SigmaModel.Proofs.Mob.RadialReduction.WeightedTuples

/-! L5237–L5240. Sum the tuple predictions over monomials and the fixed subcells. -/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory Bg
open scoped ENNReal NNReal

/-- A sum of bounded-coordinate tuple predictions gives one vector test,
independently of the later averaging period. -/
theorem aggregate_predictions {P : Type*} {Y S W : Type} {Ω : P → Type}
    [∀ t, MeasurableSpace (Ω t)] [Fintype Y] [Nonempty Y] [Fintype S]
    [Fintype W] [DecidableEq W] {n r : ℕ} {B A : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A)
    (μ : ∀ t, Measure (Ω t)) (p : ℝ≥0) (hp : 1 ≤ p) (e : ℝ) (he : 0 ≤ e)
    (a : Fin (r+1) → ℝ) (w : Y → S → ℝ)
    (hw : ∀ y, ∑ x, |w y x| ≤ A)
    (cells : P → Finset Lattice)
    (f : ∀ t, Ω t → Lattice → Y → S → Amb n)
    (v : ∀ t, Ω t → Lattice → W → Amb n)
    (G : ∀ (_y : Y) (j : Fin (r+1)), (Fin (2*j.val+1) → S) →
      LocalTest W n (2*j.val+1) 1 B)
    (h : ∀ y j τ t (J : Fin (2*j.val+1) → Fin n), SpinLpLe (μ t) p
      (fun q => ((cells t).card:ℝ)⁻¹ * ∑ x ∈ cells t,
        ((∏ k : Fin (2*j.val+1), f t q x y (τ k) (J k)) - (G y j τ).test (v t q x) J)) e) :
    let C := ∑ j : Fin (r+1), |a j| * A^(2*j.val+1) * ‖radialContract n j.val‖
    let K := ∑ j : Fin (r+1), |a j| * A^(2*j.val+1) * ‖radialContract n j.val‖ *
      ((Fintype.card (Fin (2*j.val+1) → Fin n)):ℝ)
    ∃ H : (W → Amb n) → Amb n,
      SpinCOne H ∧ (∀ q : Config W n, ‖H (ambientConfig q)‖ ≤ C ∧
        (∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, H (ambientConfig (rotConfig g q)) =
          g (H (ambientConfig q))) ∧
        ∀ u : W × Fin n, ‖fderiv ℝ H (ambientConfig q) (FormCalc.frame q u)‖ ≤ C*B) ∧
      ∀ t, SpinLpLe (μ t) p (fun q => ((cells t).card:ℝ)⁻¹ • ∑ x ∈ cells t,
        (((Fintype.card Y:ℝ)⁻¹) • ∑ y : Y, ∑ j : Fin (r+1),
          a j • radialContract n j.val (tensorPow (2*j.val+1) (∑ s, w y s • f t q x y s)) -
          H (v t q x))) (K*e) := by
  classical
  intro C K
  let I := Σ y : Y, Σ j : Fin (r+1), (Fin (2*j.val+1) → S)
  let c (i : I) := ((Fintype.card Y:ℝ)⁻¹)*a i.2.1*(∏ k, w i.1 (i.2.2 k))
  let H := fun q => ∑ i : I, c i • radialContract n i.2.1.val ((G i.1 i.2.1 i.2.2).test q)
  have hY : 0 < (Fintype.card Y:ℝ) := by exact_mod_cast Fintype.card_pos
  have hbound := combine_tests (s := (Finset.univ : Finset I)) (fun i => i.2.1.val) hB
    (fun i => G i.1 i.2.1 i.2.2) c
  have hweight : ∑ i : I, |c i| * ‖radialContract n i.2.1.val‖ ≤ C := by
    rw [Fintype.sum_sigma]
    conv_lhs => arg 2; ext y; rw [Fintype.sum_sigma]
    simp only [c,abs_mul,abs_of_nonneg (inv_nonneg.mpr hY.le)]
    have hscale (y : Y) (j : Fin (r+1)) :
        (∑ τ : Fin (2*j.val+1) → S, ((Fintype.card Y:ℝ)⁻¹*|a j| * 
          |∏ k, w y (τ k)|)*‖radialContract n j.val‖) ≤
          ((Fintype.card Y:ℝ)⁻¹*|a j| * A^(2*j.val+1))*‖radialContract n j.val‖ := by
      rw [← Finset.sum_mul,← Finset.mul_sum,tuple_weight_sum]
      gcongr
      exact hw y
    calc
      _ ≤ ∑ _y : Y, ∑ j : Fin (r+1), ((Fintype.card Y:ℝ)⁻¹*|a j| * A^(2*j.val+1))*
          ‖radialContract n j.val‖ := Finset.sum_le_sum fun y _ =>
            Finset.sum_le_sum fun j _ => hscale y j
      _ = C := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        rw [Finset.mul_sum]
        simp only [C]
        apply Finset.sum_congr rfl
        intro j hj
        calc
          _ = ((Fintype.card Y:ℝ)*(Fintype.card Y:ℝ)⁻¹) *
            (|a j| * A^(2*j.val+1)*‖radialContract n j.val‖) := by ring
          _ = _ := by rw [mul_inv_cancel₀ hY.ne',one_mul]
  refine ⟨H,hbound.1,fun q => ⟨(hbound.2 q).1.trans hweight,(hbound.2 q).2.1,
    fun u => ((hbound.2 q).2.2 u).trans (mul_le_mul_of_nonneg_right hweight hB)⟩,?_⟩
  intro t
  have he' (y : Y) (j : Fin (r+1)) := weighted_tuple_reduction p hp e he (w y) (cells t)
    (fun q x => f t q x y) (v t) (G y j) (fun τ J => h y j τ t J)
  -- The finite weighted sum of these monomial estimates is precisely the
  -- difference of the two nested cell averages.
  let D := fun (y : Y) (j : Fin (r+1)) (q : Ω t) => ((cells t).card:ℝ)⁻¹ •
    ∑ x ∈ cells t, (radialContract n j.val
      (tensorPow (2*j.val+1) (∑ s, w y s • f t q x y s)) -
      ∑ τ : Fin (2*j.val+1) → S, (∏ k, w y (τ k)) •
        radialContract n j.val ((G y j τ).test (v t q x)))
  let L := fun j : Fin (r+1) => |a j| * A^(2*j.val+1)*‖radialContract n j.val‖ *
    ((Fintype.card (Fin (2*j.val+1) → Fin n)):ℝ)*e
  have hD (y : Y) (j : Fin (r+1)) : SpinLpLe (μ t) p
      (fun q => a j • D y j q) (L j) := by
    have hh := he' y j
    refine ⟨hh.1.const_smul (a j),?_⟩
    change eLpNorm (a j • D y j) (p:ℝ≥0∞) (μ t) ≤ _
    rw [eLpNorm_const_smul,← ofReal_norm,Real.norm_eq_abs]
    refine (mul_le_mul_right hh.2 _).trans ?_
    rw [← ENNReal.ofReal_mul (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ |a j| * (A^(2*j.val+1)*(‖radialContract n j.val‖ *
          (((Fintype.card (Fin (2*j.val+1) → Fin n)):ℝ)*e))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hw y) _)
            (show 0 ≤ ‖radialContract n j.val‖ *
              (((Fintype.card (Fin (2*j.val+1) → Fin n)):ℝ)*e) by positivity)) (abs_nonneg _)
      _ = L j := by dsimp [L]; ring
  have hsum := SpinGrouped.lp_finsetSum (s := (Finset.univ : Finset Y)) hp
    (fun y _ => Finset.sum_nonneg fun j _ => by dsimp [L]; positivity)
    (fun y _ => SpinGrouped.lp_finsetSum (s := (Finset.univ : Finset (Fin (r+1)))) hp
      (fun j _ => by dsimp [L]; positivity) (fun j _ => hD y j))
  have hs : SpinLpLe (μ t) p
      (fun q => ((Fintype.card Y:ℝ)⁻¹) • ∑ y : Y, ∑ j : Fin (r+1), a j • D y j q)
      (K*e) := by
    refine ⟨hsum.1.const_smul ((Fintype.card Y:ℝ)⁻¹),?_⟩
    change eLpNorm (((Fintype.card Y:ℝ)⁻¹) •
      (fun q => ∑ y : Y, ∑ j : Fin (r+1), a j • D y j q)) (p:ℝ≥0∞) (μ t) ≤ _
    rw [eLpNorm_const_smul,Real.enorm_of_nonneg (inv_nonneg.mpr hY.le)]
    refine (mul_le_mul_right hsum.2 _).trans ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hY.le)]
    apply ENNReal.ofReal_le_ofReal
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hY.ne',
      one_mul,L,K]
    rw [Finset.sum_mul]
  convert hs using 1
  funext q
  simp only [D,H,c,Finset.smul_sum,smul_smul,smul_sub,Finset.sum_sub_distrib]
  simp only [I]
  simp_rw [Fintype.sum_sigma]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y hy
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro x hx
    congr 1
    ring
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y hy
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro τ hτ
    congr 1
    ring

end SigmaModel.MobRadialReduction

