module

public import SigmaModel.Proofs.Spin.ErrorFields.ProjectionData
public import SigmaModel.Proofs.Spin.Contraction.Scales
public import SigmaModel.Proofs.Spin.Prediction.Basic

/-!
# Prediction tests as sources for the projected inverse (L3570–L3575).
-/

public section

namespace SigmaModel.SpinErrorFieldsBounds

open SpinPredictionBounds SpinContraction
open scoped ENNReal

theorem window_dist_le {o x : Lattice} {r : ℕ} (hx : x ∈ spinWindow o r) :
    euclNorm (x-o) ≤ 2*r := by
  have hc (i : Fin 2) : |((x-o) i : ℝ)| ≤ r := by
    have H := (Fintype.mem_piFinset.mp hx) i
    rw [Finset.mem_Icc] at H
    rw [abs_le]
    have h₁ : (o i : ℝ) - r ≤ x i := by exact_mod_cast H.1
    have h₂ : (x i : ℝ) ≤ o i + r := by exact_mod_cast H.2
    simp only [Pi.sub_apply,Int.cast_sub]
    exact ⟨by linarith,by linarith⟩
  unfold euclNorm
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 2*(r:ℝ))]
  apply Real.sqrt_le_sqrt
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (hc 0) 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) (hc 1) 2
  rw [sq_abs] at h₁ h₂
  nlinarith

theorem radius_le_sigma {b σ : ℝ} (hb : 1 ≤ b) (hσ : 1 ≤ σ)
    (hlog : Real.log b ≤ 2*σ) : (spinRadius 1 b : ℝ) ≤ 1025 * σ^10 := by
  have h := Nat.ceil_lt_add_one (pow_nonneg (Real.log_nonneg hb) 10)
  have hp := pow_le_pow_left₀ (Real.log_nonneg hb) hlog 10
  rw [mul_pow] at hp
  unfold spinRadius
  simp only [one_mul,Nat.ceil_natCast]
  have hσ' : 1 ≤ σ^10 := one_le_pow₀ hσ
  linarith

/-- Absorb the unweighted derivative remainder into the spatial profile. -/
theorem remainder_weight_threshold (A : ℝ) (hA : 0 ≤ A) (K : ℕ) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ b ≥ b₀, ∀ σ : ℝ, 1 ≤ σ →
      Real.log b ≤ 2*σ → σ ≤ 2*(1+Real.log b) →
      ∀ o : Lattice, ∀ y : spinWindow o (spinRadius 1 b),
      A * spinNoise b^2 * σ^K ≤ spinNoise b * spinDecay (euclNorm (y.1-o)) := by
  let C : ℝ := 2051^10
  obtain ⟨b₀,hb₀,h⟩ := noise_mul_log_pow_small (K+100)
    (ε := (1+A*C)⁻¹) (by dsimp [C]; positivity)
  refine ⟨b₀,hb₀,?_⟩
  intro b hb σ hσ hlog hσ' o y
  have hg : 0 < spinNoise b := inv_pos.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans (hb₀.trans_le hb)))
  have hd := window_dist_le y.2
  have hr := radius_le_sigma (hb₀.le.trans hb) hσ hlog
  have hσ10 : 1 ≤ σ^10 := one_le_pow₀ hσ
  have hd' : 1+euclNorm (y.1-o) ≤ 2051*σ^10 := by linarith
  have hp : (1+euclNorm (y.1-o))^10 ≤ C * σ^100 := by
    refine (pow_le_pow_left₀ (by linarith [ObsTorus.euclNorm_nonneg (y.1-o)]) hd' 10).trans_eq ?_
    rw [mul_pow, ← pow_mul]
  have hs := h b σ hb (by linarith) hσ'
  unfold spinDecay
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos (by linarith [ObsTorus.euclNorm_nonneg (y.1-o)]) _)).2
  calc
    _ ≤ A*spinNoise b^2*σ^K*(C*σ^100) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = spinNoise b * (A*C*(spinNoise b*σ^(K+100))) := by rw [pow_add]; ring
    _ ≤ spinNoise b * (A*C*(1+A*C)⁻¹) := by gcongr
    _ ≤ spinNoise b := by
      apply mul_le_of_le_one_right hg.le
      rw [← div_eq_mul_inv]
      exact (div_le_one (by dsimp [C]; positivity)).2 (by linarith)

/-- The data supplied by the pointwise clauses of a prediction family. -/
theorem source_of_test {n l k : ℕ} {g : ℕ → StepGrid} {b B : ℕ → ℝ}
    {C : ℕ → Lattice → Lattice → ℝ} {j d : ℕ} {A : ℝ}
    (D : SpinPredictionData n l g b k) (hD : SpinPredictionTests C B j A d D)
    (m : ℕ) (hm : m ≤ j-k) (x : Lattice)
    (A' R Q : ℝ) (hA' : 0 ≤ A') (hQ : 0 ≤ Q) (hA : A ≤ A')
    (hrem : ∀ y : spinPredWindow g b k m x,
      A * spinNoise (b (k+m))^2 * (1+Real.log (B (k+m)))^d ≤
        spinNoise (b (k+m)) * spinDecay (euclNorm (y.1-ancestor g k x m))) :
    let o : spinPredWindow g b k m x :=
      ⟨ancestor g k x m, spinWindow_centre _ _⟩
    let row := spinSharp o (spinRadius 1 (b (k+m))) (predChain g C k m x)
    (∑ y, row y = 1) → (∑ y, |row y| ≤ R) →
    (∀ y, |row y| ≤ Q*spinDecay (euclNorm (y.1-ancestor g k x m))) →
    ∃ S : SourceData (spinPredWindow g b k m x) n l (spinNoise (b (k+m))),
      S.test = D.test m x ∧ S.row = row ∧
      S.weight = (fun y => spinDecay (euclNorm (y.1-ancestor g k x m))) ∧
      S.valueBound = A' ∧ S.rowMass = R ∧ S.rowBound = Q := by
  intro o row hmass habs hrow
  let w := fun y : spinPredWindow g b k m x =>
    spinDecay (euclNorm (y.1-ancestor g k x m))
  have ht := hD m hm x
  have hnon (y) : 0 ≤ w y := decay_nonneg (Real.sqrt_nonneg _)
  have hle (y) : w y ≤ 1 := decay_le_one (Real.sqrt_nonneg _)
  let S : SourceData (spinPredWindow g b k m x) n l (spinNoise (b (k+m))) :=
    { test := D.test m x
      row := row
      weight := w
      valueBound := A'
      rowMass := R
      rowBound := Q
      valueBound_nonneg := hA'
      rowBound_nonneg := hQ
      smooth := ht.2.2.2.1
      value := fun q => ((ht.2.2.2.2.2.2.2 q).1).trans hA
      weight_nonneg := hnon
      weight_le_one := hle
      mass := hmass
      abs_mass := habs
      row_bound := hrow
      derivative := fun q y => ((ht.2.2.2.2.2.2.2 q).2 y).1.trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hA (hnon y)))
      remainder := fun q y => ((ht.2.2.2.2.2.2.2 q).2 y).2 o rfl |>.trans
        (ENNReal.ofReal_le_ofReal (hrem y)) }
  exact ⟨S,rfl,rfl,rfl,rfl,rfl,rfl⟩

end SigmaModel.SpinErrorFieldsBounds
