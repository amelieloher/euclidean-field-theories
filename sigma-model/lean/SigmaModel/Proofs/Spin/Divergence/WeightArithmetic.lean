module

public import SigmaModel.Proofs.Spin.Divergence.WeightedKernels
public import SigmaModel.Proofs.Spin.Prediction.Scales

/-!
# The weighted Hessian budget

L3349–L3356. The near Hessian is small by its chart jet; the far Hessian
is small by the exponential decay beyond the patch diameter.
-/

public section

namespace SigmaModel.SpinDivergence

open Bg

theorem weight_ge_one {α σ d : ℝ} (hα : 0 ≤ α) (hd : 0 ≤ d) :
    1 ≤ spinInverseWeight α σ d := by
  unfold spinInverseWeight
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg hα hd)))
    (Real.one_le_exp (by positivity))

/-- Submultiplicativity of the prescribed inverse weight. -/
theorem weight_triangle {α σ r s t : ℝ} (hα : 0 ≤ α) (hσ : 0 < σ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) (h : t ≤ r + s) :
    spinInverseWeight α σ t ≤ spinInverseWeight α σ r * spinInverseWeight α σ s := by
  have ht' : α * t ≤ α * (r + s) := mul_le_mul_of_nonneg_left h hα
  have hpoly : 1 + α * t ≤ (1 + α * r) * (1 + α * s) := calc
    1 + α * t ≤ 1 + α * (r + s) := add_le_add_right ht' 1
    _ ≤ 1 + α * (r + s) + (α * r) * (α * s) :=
      le_add_of_nonneg_right (mul_nonneg (mul_nonneg hα hr) (mul_nonneg hα hs))
    _ = _ := by ring
  have hexp : Real.exp (α * t / σ ^ 6) ≤
      Real.exp (α * r / σ ^ 6) * Real.exp (α * s / σ ^ 6) := by
    rw [← Real.exp_add, ← add_div, ← mul_add]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ht' (pow_nonneg hσ.le _))
  unfold spinInverseWeight
  rw [mul_mul_mul_comm, ← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg hα ht)) hpoly _)
    hexp (Real.exp_pos _).le
    (pow_nonneg (mul_nonneg (add_nonneg zero_le_one (mul_nonneg hα hr))
      (add_nonneg zero_le_one (mul_nonneg hα hs))) _)

theorem weight_near_bound {α σ D t : ℝ} (hα : 0 ≤ α) (hσ : 1 ≤ σ)
    (hD : 0 ≤ D) (ht : 0 ≤ t) (h : t ≤ D*σ^6) :
    spinInverseWeight α σ t ≤ (1+α*D)^10 * Real.exp (α*D) * σ^60 := by
  have hσ6 : 1 ≤ σ^6 := one_le_pow₀ hσ
  have h₁ : 1+α*t ≤ (1+α*D)*σ^6 := by
    nlinarith only [mul_le_mul_of_nonneg_left h hα,hσ6]
  have h₂ : α*t/σ^6 ≤ α*D := by
    exact (div_le_iff₀ (by positivity)).mpr (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h hα)
  unfold spinInverseWeight
  calc
    _ ≤ ((1+α*D)*σ^6)^10 * Real.exp (α*D) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ _) (Real.exp_le_exp.mpr h₂)
        (Real.exp_pos _).le (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

theorem exp_far_noise {c b σ : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hσ : 1 ≤ σ) (hlarge : 2/c ≤ σ) (hlog : Real.log b ≤ 2*σ) :
    Real.exp (-c*σ^6) ≤ spinNoise b ^ 2 := by
  rw [SpinPredictionBounds.noise_sq hb, ← Real.exp_log hb, ← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  have hs : 2 ≤ c*σ^5 := by
    have h := (div_le_iff₀ hc).mp hlarge
    have h' : σ ≤ σ^5 := by
      simpa only [pow_one] using pow_le_pow_right₀ hσ (show 1 ≤ 5 by decide)
    exact (by linarith : 2 ≤ c*σ).trans (mul_le_mul_of_nonneg_left h' hc.le)
  have hh := mul_le_mul_of_nonneg_right hs (zero_le_one.trans hσ)
  rw [show (6:ℕ) = 5+1 by decide,pow_succ] 
  nlinarith only [hh,hlog]

/-- Column estimate of a piecewise Hessian majorant on a chart with polynomially
many coordinates. -/
theorem far_near_column {I : Type} [Fintype I]
    (dist : I → I → ℝ) (hd : ∀ i j, 0 ≤ dist i j)
    (α c σ b D A B N E F : ℝ) (k : ℕ)
    (hα : 0 ≤ α) (hc : 0 < c) (hσ : 1 ≤ σ) (hb : 0 < b) (hD : 1 ≤ D)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (_hN : 0 ≤ N) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hcard : (Fintype.card I : ℝ) ≤ N*σ^20)
    (hlarge : 2/c ≤ σ) (hlog : Real.log b ≤ 2*σ)
    (hw : ∀ i j, spinInverseWeight α σ (dist i j) ≤ A*Real.exp (c*dist i j))
    (K : I → I → ℝ)
    (hker : ∀ j, ∑ i, Real.exp (2*c*dist j i) * (|K i j|+|K j i|) ≤ B) (j : I) :
    let H := fun i j => if dist j i ≤ D*σ^6 then E*spinNoise b^2*σ^k
      else F*σ^40*(|K i j|+|K j i|)
    ∑ i, spinInverseWeight α σ (dist j i)*H i j ≤
      (N*E*((1+α*D)^10*Real.exp (α*D)) + A*B*F) * spinNoise b^2 * σ^(k+80) := by
  intro H
  let C := (1+α*D)^10*Real.exp (α*D)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let u := E*spinNoise b^2*σ^k*C*σ^60
  let v := fun i => A*F*σ^40*spinNoise b^2*
    (Real.exp (2*c*dist j i)*(|K i j|+|K j i|))
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have hv (i : I) : 0 ≤ v i := by dsimp only [v]; positivity
  have hentry (i : I) : spinInverseWeight α σ (dist j i)*H i j ≤ u+v i := by
    by_cases h : dist j i ≤ D*σ^6
    · change spinInverseWeight α σ (dist j i) *
        (if dist j i ≤ D*σ^6 then _ else _) ≤ _
      rw [ite_eq_left h]
      apply le_trans _ (le_add_of_nonneg_right (hv i))
      calc
        _ ≤ C*σ^60*(E*spinNoise b^2*σ^k) := mul_le_mul_of_nonneg_right
          (weight_near_bound hα hσ (by linarith) (hd j i) h) (by positivity)
        _ = u := by dsimp only [u]; ring
    · change spinInverseWeight α σ (dist j i) *
        (if dist j i ≤ D*σ^6 then _ else _) ≤ _
      rw [ite_eq_right h]
      apply le_trans _ (le_add_of_nonneg_left hu)
      have hdist : σ^6 ≤ dist j i :=
        (le_mul_of_one_le_left (pow_nonneg (by linarith) _) hD).trans (le_of_lt (lt_of_not_ge h))
      have hdecay : Real.exp (-c*dist j i) ≤ spinNoise b^2 :=
        (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hdist hc.le])).trans
          (exp_far_noise hc hb hσ hlarge hlog)
      have hexp : Real.exp (c*dist j i) ≤ spinNoise b^2*Real.exp (2*c*dist j i) := by
        calc
          _ = Real.exp (-c*dist j i)*Real.exp (2*c*dist j i) := by
            rw [← Real.exp_add]; congr 1; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hdecay (Real.exp_pos _).le
      calc
        _ ≤ (A*(spinNoise b^2*Real.exp (2*c*dist j i)))*
            (F*σ^40*(|K i j|+|K j i|)) := mul_le_mul_of_nonneg_right
              ((hw j i).trans (mul_le_mul_of_nonneg_left hexp hA)) (by positivity)
        _ = v i := by dsimp only [v]; ring
  calc
    _ ≤ ∑ i, (u+v i) := Finset.sum_le_sum fun i _ => hentry i
    _ = (Fintype.card I : ℝ)*u + A*F*σ^40*spinNoise b^2*
        ∑ i, Real.exp (2*c*dist j i)*(|K i j|+|K j i|) := by
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,v,
        Finset.mul_sum]
    _ ≤ N*σ^20*u + A*F*σ^40*spinNoise b^2*B := add_le_add
      (mul_le_mul_of_nonneg_right hcard hu) (mul_le_mul_of_nonneg_left (hker j) (by positivity))
    _ ≤ _ := by
      have hs : σ^40 ≤ σ^(k+80) := pow_le_pow_right₀ hσ (by omega)
      have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ A*F*spinNoise b^2*B by positivity)
      calc
        _ = N*E*C*spinNoise b^2*σ^(k+80) + A*F*spinNoise b^2*B*σ^40 := by
          dsimp only [u]
          rw [pow_add, show σ^80 = σ^20*σ^60 by rw [← pow_add]]
          ring
        _ ≤ N*E*C*spinNoise b^2*σ^(k+80) + A*F*spinNoise b^2*B*σ^(k+80) :=
          add_le_add_right hh _
        _ = _ := by dsimp only [C]; ring

/-- The scalar kernel's two weighted bounds also bound every coordinate
column of its site-pair majorant. -/
theorem coordinate_kernel_bound {X : Type} [AddCommGroup X] [Fintype X]
    {n : ℕ} (T : Periods X) (K : X → X → ℝ) (a c B : ℝ)
    (hc : 0 ≤ c) (ha : 2*c ≤ a)
    (hK : KernelLe (fun x y => (T.graphDist x y : ℝ)) a K B B)
    (j : X × Fin n) :
    ∑ i : X × Fin n, Real.exp (2*c*T.dist j.1 i.1) *
      (|K i.1 j.1|+|K j.1 i.1|) ≤ n*(2*B) := by
  have hweight (x : X) : Real.exp (2*c*T.dist j.1 x) ≤
      Real.exp (a*(T.graphDist j.1 x : ℝ)) := by
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_left (Tools.dist_le_graphDist T _ _) (by positivity)).trans
      (mul_le_mul_of_nonneg_right ha (by positivity))
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simp_rw [mul_add,Finset.sum_add_distrib]
  rw [two_mul B]
  apply add_le_add
  · refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hweight x)
      (abs_nonneg _)).trans ?_
    simpa only [tsum_fintype,Real.norm_eq_abs,ObsLoads.graphDist_symm T j.1] using (hK.2 j.1).2
  · exact (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hweight x)
      (abs_nonneg _)).trans (by simpa only [tsum_fintype,Real.norm_eq_abs] using (hK.1 j.1).2)

end SigmaModel.SpinDivergence
