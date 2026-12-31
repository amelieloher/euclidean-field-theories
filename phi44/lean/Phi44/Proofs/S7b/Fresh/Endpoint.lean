module

public import Phi44.Proofs.S7b.Fresh.PathData
public import Phi44.Defs.S7b.ModeShift
public import Phi44.Proofs.S7b.Ord5.LocalJets
import Phi44.Proofs.S7b.Fresh.Block
import Phi44.Proofs.S7b.Fresh.Increments
import Phi44.Proofs.S7b.Fresh.ExpData
import Phi44.Proofs.S7b.Calc.Parameter
import Phi44.Proofs.S7b.Ord5.Taylor

/-!
# Joining the mode path and renewing the weight

Sum the two segment bounds and apply the block mean at the three
coarse locations. This is paper lines 1597 and 1612–1620.
-/

open Filter MeasureTheory Finset Set
open scoped ENNReal Matrix ContDiff

namespace Phi44.Proofs.Fresh

private theorem fresh_kernel_le_one {N : ℕ} {a : ℝ} (ha : 0 ≤ a) (x y : TorusSite N) :
    kernel a x y ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha)
      (coercive_dist_nonneg _ _))

variable {b n m : ℕ} [NeZero b] [NeZero n]

/-- Endpoints of the two mode segments, with the three terminal kernels
pushed to the coarse torus. -/
public theorem mode_path_bound (h6 : HSInverse.ExistsUnique.Stmt)
    (h8 : HelfferSjostrand.Covariance.Stmt) (h9 : TransferMatrix.ExistsUnique.Stmt)
    (h11 : TiltedMean.hasDerivWithinAt_family.Stmt)
    {K : AdmConstants} {ε : ℝ} {H : TorusField (b * n) → ℝ}
    (hH : IsStepAdmissible K b m (b * n) ε H)
    (φs w : TorusField (b * n)) (hw : IsWeight w) (hAt : AdmAtField K ε H φs w)
    (wbar : TorusField n) (z' : TorusField n) (hbodd : Odd b)
    {c Cinv c₀ r q r' U E D : ℝ} (hc : 0 < c) (hCinv : 0 ≤ Cinv) (hc₀ : 0 < c₀)
    (haq : 2 * (c₀ / (b : ℝ)) < q) (hq : 0 < q) (hqr : q ≤ r) (hqρ : q ≤ K.ϱ' / 16)
    (hϱ' : 0 < K.ϱ') (hϱ'ϱ : K.ϱ' ≤ K.ϱ) (hΛ : 1 ≤ K.Λ) (hΛ' : 1 ≤ K.Λ')
    (hr'c : r' ≤ c₀ / 24) (hU : 0 ≤ U) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hblock : ∀ x : TorusSite n, ∑ i ∈ univ.filter (inBlock b x), w i ≤ D * wbar x)
    (hRa : coerciveExpMass (q - (c₀ / (b : ℝ)) / 24) ≤ U)
    (hRb : (K.Λ + K.Λ' + 1) * ordFiveLocalCost K.ϱ' *
      coerciveExpMass (q - (c₀ / (b : ℝ)) / 24) ≤ U)
    {Cbar : ℝ} (hCbar₀ : 0 ≤ Cbar)
    (Q : TorusField (b * n) → Matrix (TorusSite (b * n)) (TorusSite (b * n)) ℝ)
    (hQ : ∀ x y, ContDiff ℝ 1 fun φ => Q φ x y)
    (hQ₀ : ∀ φ x y, |Q φ x y| ≤ Cbar * envGrowth r 1 ![x, y] φ)
    (hQ₁ : ∀ φ i x y, |sitePartial i (fun ψ => Q ψ x y) φ| ≤ Cbar * envGrowth r 1 ![i, x, y] φ)
    (J₀ J₁ : TorusField (b * n) → Matrix (TorusSite (b * n)) (TorusSite n) ℝ)
    (hJ₀ : IsTransfer b H z' J₀)
    (hJ₁ : IsTransfer b (shiftedEnergy H φs 1 1) z' J₁) :
    let a := c₀ / (b : ℝ)
    let l := a / 24
    let V := shiftedEnergy H φs
    let M (x : TorusSite (b * n)) := E * coarseMoment (b := b) l z' x
    let S := Cinv * (b : ℝ) ^ 2 * U ^ 4 *
      (covarianceCost a q + 2 * responseCost a q * responseContractCost a q)
    let coarseRate := c₀ / 24
    let T := E ^ 2 * (2 * (Real.exp (4 * coarseRate) * coerciveExpMass (coarseRate / 2)))
    let L := (b : ℝ) ^ 2 * √D * Real.exp coarseRate ^ 3
    (∀ s u : ℝ, |s| ≤ u → u ≤ 1 → LawData (V s u) z' c Cinv c₀ M) →
    (∀ s u : ℝ, |s| ≤ u → u ≤ 1 → ∀ {J}, IsTransfer b (V s u) z' J →
      (∀ φ x y, |J φ x y| ≤ U * kernel a x (scaleSite b y)) ∧
        ∀ φ i x y, |sitePartial i (fun ψ => J ψ x y) φ| ≤
          U * (kernel (a / 2) i (scaleSite b y) * kernel (a / 2) x (scaleSite b y))) →
    ∀ y z : TorusSite n,
      Integrable (fun φ => ((J₁ φ)ᵀ * Q φ * J₁ φ) y z) (conditionalLaw b (V 1 1) z') ∧
      Integrable (fun φ => ((J₀ φ)ᵀ * Q φ * J₀ φ) y z) (conditionalLaw b H z') ∧
      |(∫ φ, ((J₁ φ)ᵀ * Q φ * J₁ φ) y z ∂conditionalLaw b (V 1 1) z') -
        ∫ φ, ((J₀ φ)ᵀ * Q φ * J₀ φ) y z ∂conditionalLaw b H z'| ≤
          (1 + 2 * S * T * L) * Cbar * envGrowth r' (fun y => √(wbar y)) ![y,z] z' := by
  intro a l V M S coarseRate T L hlaw hlink
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have ha : 0 < a := div_pos hc₀ hb
  have hl : 0 < l := by dsimp [l]; positivity
  have hcoarseRate : 0 < coarseRate := by dsimp [coarseRate]; positivity
  have hal : l = coarseRate / (b : ℝ) := by unfold l a coarseRate; ring
  have hT : 0 ≤ T := by
    have := (coerciveExpMass_pos (half_pos hcoarseRate)).le
    unfold T
    positivity
  have hS : 0 ≤ S := by
    have := covarianceCost_nonneg ha haq
    have := responseCost_nonneg ha haq
    have := responseContractCost_nonneg ha haq
    unfold S
    positivity
  have hM (x : TorusSite (b * n)) : 0 ≤ M x := mul_nonneg hE (coarseMoment_nonneg _ _ _)
  have hmove (e h : TorusSite (b * n)) : M e ≤ Real.exp (l * torusDist h e) * M h :=
    (mul_le_mul_of_nonneg_left (coarseMoment_move hl.le z' e h) hE).trans_eq (by unfold M; ring)
  have hV00 : V 0 0 = H := by funext φ; simp [V, shiftedEnergy]
  let B := (K.Λ + K.Λ' + 1) * ordFiveLocalCost K.ϱ'
  have hcost : 0 ≤ ordFiveLocalCost K.ϱ' := by unfold ordFiveLocalCost; positivity
  have hJ00 : IsTransfer b (V 0 0) z' J₀ := hV00.symm ▸ hJ₀
  obtain ⟨hJb₀, hJb₀'⟩ := hlink 0 0 (by norm_num) (by norm_num) hJ00
  obtain ⟨hJb₁, hJb₁'⟩ := hlink 1 1 (by norm_num) le_rfl hJ₁
  let d01 := hlaw 0 1 (by norm_num) le_rfl
  obtain ⟨Jm, hJm, _⟩ := (h9 (TorusSite (b * n)) (TorusSite n) _ c hc
    d01.bounded.hasPolyHigherDerivs d01.hessianGE (blockAvg b n)ᵀ).2
  obtain ⟨hJbm, hJbm'⟩ := hlink 0 1 (by norm_num) le_rfl hJm
  let v := fun x => √(w x)
  have hv : IsWeight v := fun x => ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (hw x).2⟩
  have hcosteven : (K.Λ + K.Λ' * ε ^ 2 + 1) * ordFiveLocalCost K.ϱ' ≤ B := by
    apply mul_le_mul_of_nonneg_right _ hcost
    have hh := mul_le_mul_of_nonneg_left (show ε ^ 2 ≤ 1 from pow_le_one₀ hH.1.1.1.le hH.1.1.2) (show 0 ≤ K.Λ' by linarith)
    linarith
  have hcostodd : ε * ordFiveLocalCost K.ϱ' ≤ B := by
    apply mul_le_mul_of_nonneg_right _ hcost
    linarith [hH.1.1.2]
  have hEv : IsLocalFactor q 5 B v (fun φ (_ : Fin 0 → TorusSite (b * n)) => evenIncrement H φs φ) :=
    localFactor_mono hqρ hcosteven (fun x => (hw x).1)
      (fun x => Real.le_sqrt_of_sq_le (by rw [pow_two]; exact mul_le_of_le_one_left (hw x).1 (hw x).2))
      (even_local hH.1.2.1.1 hH.1.2.1.2.1 hAt hH.1.1 hw hϱ' hϱ'ϱ
        (show 0 ≤ K.Λ by linarith) (show 0 ≤ K.Λ' by linarith))
  have hOd : IsLocalFactor q 5 B v (fun φ (_ : Fin 0 → TorusSite (b * n)) => oddIncrement H φs φ) :=
    localFactor_mono hqρ hcostodd (fun x => (hv x).1) (fun _ => le_rfl)
      (odd_local hH.1.2.1.1 hAt hH.1.1 hϱ')
  have hQa (φ x y) : |Q φ x y| ≤ Cbar * envGrowth q 1 ![x, y] φ :=
    (hQ₀ φ x y).trans (mul_le_mul_of_nonneg_left
      (ordFive_envGrowth_mono hqr (fun _ => zero_le_one) _ (fun _ => le_rfl)) hCbar₀)
  have hQa' (φ i x y) : |sitePartial i (fun ψ => Q ψ x y) φ| ≤ Cbar * envGrowth q 1 ![i, x, y] φ :=
    (hQ₁ φ i x y).trans (mul_le_mul_of_nonneg_left
      (ordFive_envGrowth_mono hqr (fun _ => zero_le_one) _ (fun _ => le_rfl)) hCbar₀)
  have hD0 := hlaw 0 0 (by norm_num) (by norm_num)
  have hD1 := hlaw 1 1 (by norm_num) le_rfl
  intro y z
  let obs (J : TorusField (b * n) → Matrix (TorusSite (b * n)) (TorusSite n) ℝ) (φ : TorusField (b * n)) :=
    ((J φ)ᵀ * Q φ * J φ) y z
  have hObs (J : TorusField (b * n) → Matrix (TorusSite (b * n)) (TorusSite n) ℝ)
      (hJs : ∀ x y, ContDiff ℝ ∞ fun φ => J φ x y)
      (hJv : ∀ φ x y, |J φ x y| ≤ U * kernel a x (scaleSite b y))
      (hJv' : ∀ φ i x y, |sitePartial i (fun ψ => J ψ x y) φ| ≤
        U * (kernel (a / 2) i (scaleSite b y) * kernel (a / 2) x (scaleSite b y))) :
      HasExpGrowth (obs J) := by
    exact (observable_expGrowth hCbar₀ hU hU hq.le hQ hQa hQa' hJs
      (fun φ x y => (hJv φ x y).trans (mul_le_of_le_one_right hU (fresh_kernel_le_one ha.le _ _)))
      (fun φ i x y => (hJv' φ i x y).trans (mul_le_of_le_one_right hU
        ((mul_le_mul (fresh_kernel_le_one (show 0 ≤ a / 2 by positivity) _ _) (fresh_kernel_le_one (show 0 ≤ a / 2 by positivity) _ _) (kernel_nonneg _ _ _) zero_le_one).trans_eq (one_mul _))))
      y z).1
  have hI0 := calcExpGrowth_integrable hD0.expMoments (hObs J₀ hJ₀.contDiff hJb₀ hJb₀')
  have hI1 := calcExpGrowth_integrable hD1.expMoments (hObs J₁ hJ₁.contDiff hJb₁ hJb₁')
  refine ⟨hI1, hV00 ▸ hI0, ?_⟩
  have h01 (t : ℝ) : V 0 t = fun φ => V 0 0 φ + t * evenIncrement H φs φ := by
    funext φ
    simp [V, shiftedEnergy]
  have h11' (t : ℝ) : V t 1 = fun φ => V 0 1 φ + t * oddIncrement H φs φ := by
    funext φ
    simp [V, shiftedEnergy]
  have hseg₀ := segment_from_envelopes h6 h8 h11 h01 hQ hJ00 hJm hc hCinv ha haq hU hCbar₀
    hQa hQa' v M hv hM hmove (fun t ht => hlaw 0 t (by simpa using ht.1) ht.2) hRa hRb hEv
    hJb₀ hJbm hJb₀' hJbm' y z
  have hseg₁ := segment_from_envelopes h6 h8 h11 h11' hQ hJm hJ₁ hc hCinv ha haq hU hCbar₀
    hQa hQa' v M hv hM hmove (fun t ht => hlaw t 1 (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩) le_rfl)
    hRa hRb hOd hJbm hJb₁ hJbm' hJb₁' y z
  let P := localTwo l (fun x => (v x * M x) * M x) (scaleSite b y) (scaleSite b z)
  have hseg : |(∫ φ, obs J₁ φ ∂conditionalLaw b (V 1 1) z') - ∫ φ, obs J₀ φ ∂conditionalLaw b (V 0 0) z'| ≤
      (2 * Cbar * S) * P := by
    rw [← sub_add_sub_cancel _ (∫ φ, obs Jm φ ∂conditionalLaw b (V 0 1) z') _]
    exact ((abs_add_le ..).trans (add_le_add hseg₁ hseg₀)).trans_eq (by change Cbar * S * P + Cbar * S * P = _; ring)
  have hcoarse (x : TorusSite (b * n)) :
      M x ^ 2 ≤ T * ∑ y, kernel l x (scaleSite b y) * Real.exp |z' y| := by
    unfold M T
    rw [mul_pow, mul_assoc, hal]
    exact mul_le_mul_of_nonneg_left (coarseMoment_sq hcoarseRate z' x) (sq_nonneg _)
  have hP : P ≤ T * (L * envGrowth r' (fun y => √(wbar y)) ![y, z] z') := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (blockMean_to_coarse hbodd hcoarseRate hr'c hD w wbar
      (fun x => (hw x).1) hblock y z z') hT)
    unfold P localTwo
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    have hh := mul_le_mul_of_nonneg_left (hcoarse x) (hv x).1
    have hh' := mul_le_mul_of_nonneg_right hh
      (mul_nonneg (kernel_nonneg l x (scaleSite b y)) (kernel_nonneg l x (scaleSite b z)))
    rw [hal]
    exact (by
      calc
        _ = v x * M x ^ 2 * (kernel l x (scaleSite b y) * kernel l x (scaleSite b z)) := by rw [hal]; ring
        _ ≤ _ := hh'
        _ = _ := by rw [hal]; ring)
  change |(∫ φ, obs J₁ φ ∂conditionalLaw b (V 1 1) z') - ∫ φ, obs J₀ φ ∂conditionalLaw b H z'| ≤ _
  conv_lhs => rw [← hV00]
  have hEnv : 0 ≤ envGrowth r' (fun y => √(wbar y)) ![y,z] z' :=
    sum_nonneg fun x _ => mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _))
      (sum_nonneg fun u _ => Real.exp_nonneg _)
  exact (hseg.trans (mul_le_mul_of_nonneg_left hP (by positivity))).trans (by
    change (2 * Cbar * S) * (T * (L * _)) ≤ (1 + 2 * S * T * L) * Cbar * _
    nlinarith only [mul_nonneg hCbar₀ hEnv])

end Phi44.Proofs.Fresh
