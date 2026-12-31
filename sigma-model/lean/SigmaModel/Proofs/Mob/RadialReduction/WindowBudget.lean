module

public import SigmaModel.Proofs.Mob.RadialReduction.MergeGeometry
public import SigmaModel.Proofs.Spin.Contraction.Scales
public import SigmaModel.Proofs.Tools.TorusDist.Distance

/-!
# Uniform support and field budgets
L5227–L5235. At fixed degree the logarithmic windows and their enlarged
field supports have cardinality bounded by the strength for large strengths.
-/

public section

namespace SigmaModel.MobRadialReduction

/-- Cardinality of a lifted square, also at a nonzero centre. -/
theorem lifted_window_card (o : Lattice) (r : ℕ) :
    (spinWindow o r).card = (2*r+1)^2 := by
  have he (i : Fin 2) : (Finset.Icc (o i-(r:ℤ)) (o i+r)).card = 2*r+1 := by
    rw [Int.card_Icc]
    omega
  simp only [spinWindow,Fintype.card_piFinset,he,Fin.prod_univ_two,pow_two]

/-- Uniform cardinality threshold for all integral radius multipliers up to a fixed bound. -/
theorem window_card_strength (A : ℕ) (hA : 1 ≤ A) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ b ≥ b₀, ∀ a : ℕ, a ≤ A → ∀ o : Lattice,
      ((spinWindow o (6*spinRadius (a:ℝ) b)).card : ℝ) ≤ b := by
  let C := (25*(A:ℝ))^2
  have hC : 0 < C := by
    have ha' : 0 < (A:ℝ) := by exact_mod_cast hA
    positivity
  obtain ⟨t,ht,htail⟩ := SpinContraction.noise_mul_log_pow_small 20
    (ε := C⁻¹) (inv_pos.mpr hC)
  refine ⟨max t (Real.exp 1), (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le
    (le_max_right _ _),?_⟩
  intro b hb a ha o
  have hb' : 1 < b := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le
    ((le_max_right _ _).trans hb)
  have hlog : 1 ≤ Real.log b := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hb)
  have hpow : 1 ≤ Real.log b^10 := one_le_pow₀ hlog
  have hceil : (⌈Real.log b^10⌉₊ : ℝ) ≤ 2*Real.log b^10 :=
    (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  have hr : (spinRadius (a:ℝ) b : ℝ) ≤ 2*(A:ℝ)*Real.log b^10 := by
    rw [radius_nat_mul,Nat.cast_mul]
    simp only [spinRadius,one_mul,Nat.ceil_natCast]
    have ha' : (a : ℝ) ≤ A := by exact_mod_cast ha
    exact (mul_le_mul ha' hceil (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_eq (by ring)
  have hlin : 2*(6*(spinRadius (a:ℝ) b:ℝ))+1 ≤ 25*(A:ℝ)*Real.log b^10 := by
    have hA' : (1:ℝ) ≤ A := by exact_mod_cast hA
    nlinarith only [hr,hpow,hA',mul_nonneg (sub_nonneg.mpr hA') (sub_nonneg.mpr hpow)]
  have hh := htail b (Real.log b) ((le_max_left _ _).trans hb)
    (by linarith) (by linarith)
  have hsqrt : Real.sqrt b ≤ b := by
    have hroot : 1 ≤ Real.sqrt b := by
      simpa using Real.sqrt_le_sqrt hb'.le
    nlinarith [Real.sq_sqrt (zero_lt_one.trans hb').le]
  have hprod : C*Real.log b^20 ≤ Real.sqrt b := by
    have hsqrt' : 0 < Real.sqrt b := Real.sqrt_pos.mpr (zero_lt_one.trans hb')
    have hh' : Real.log b^20/Real.sqrt b ≤ C⁻¹ := by
      simpa only [spinNoise,div_eq_mul_inv,mul_comm] using hh
    have h := (div_le_iff₀ hsqrt').mp hh'
    calc
      _ ≤ C*(C⁻¹*Real.sqrt b) := mul_le_mul_of_nonneg_left h hC.le
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]
  rw [lifted_window_card]
  push_cast
  calc
    _ ≤ (25*(A:ℝ)*Real.log b^10)^2 := pow_le_pow_left₀ (by positivity) hlin _
    _ = C*Real.log b^20 := by dsimp [C]; ring
    _ ≤ b := hprod.trans hsqrt

/-- The field bound of SpinDivergenceTransfer, before absorbing the cardinality
of the input window. The exponential and decay factors are at most one. -/
theorem field_budget {G : Type} [AddCommGroup G] (T : Periods G)
    (S : Finset Lattice) (x : G) (σ c A : ℝ) (hσ : 0 < σ) (hc : 0 ≤ c) (hA : 0 ≤ A) :
    (∑ y : S, Real.exp (-c*T.dist x (T.proj y.1)/σ^6) *
      spinDecay (T.dist x (T.proj y.1))*A) ≤ (S.card : ℝ)*A := by
  rw [← Fintype.card_coe S]
  have heq : (∑ _ : S, A) = (Fintype.card S : ℝ)*A := by simp
  rw [← heq]
  apply Finset.sum_le_sum
  intro y _
  have hd : 0 ≤ T.dist x (T.proj y.1) := Tools.dist_nonneg T _ _
  have he : Real.exp (-c*T.dist x (T.proj y.1)/σ^6) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hd)
      (by positivity)
  have hk : spinDecay (T.dist x (T.proj y.1)) ≤ 1 := by
    unfold spinDecay
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hk' : 0 ≤ spinDecay (T.dist x (T.proj y.1)) := by unfold spinDecay; positivity
  exact mul_le_of_le_one_left hA ((mul_le_mul he hk hk' zero_le_one).trans_eq (one_mul 1))

end SigmaModel.MobRadialReduction
