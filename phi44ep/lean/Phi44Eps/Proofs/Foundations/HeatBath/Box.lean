module

public import Phi44Eps.Proofs.Foundations.HeatBath.Spin
import Phi44Eps.Proofs.Foundations.HeatBath.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The heat-bath dynamics in a box

Paper `paper/phi44eps.tex`, lines 9397–9405. Without the bonds to the outside of `Q` the conditional probabilities at `x ∈ Q` change by at most `½ j_Q(x)`. The formula
`P_t - P_t^Q = ∫₀ᵗ P_{t-s} (L - L^Q) P_s^Q ds` and the bound e.heatbath.flip for `P_s^Q` give the comparison. A site outside `Q` does not contribute, because the function
`P_s^Q φ(y)` does not depend on its spin.
-/

public section

open scoped Matrix

namespace Phi44Eps.Proofs.HeatBath

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The bonds inside `Q`. -/
@[expose] def boxBonds (J : Matrix X X ℝ) (Q : Finset X) : Matrix X X ℝ := Matrix.of fun x y => if x ∈ Q ∧ y ∈ Q then J x y else 0

omit [Fintype X] in
theorem boxBonds_ferromagnetic {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) (Q : Finset X) : IsFerromagnetic (boxBonds J Q) := by
  refine ⟨Matrix.IsSymm.ext fun x y => ?_, fun x y hxy => ?_⟩
  · simp only [boxBonds, Matrix.of_apply, hJ.1.apply x y, and_comm]
  · simp only [boxBonds, Matrix.of_apply]
    split_ifs
    exacts [hJ.2 x y hxy, le_rfl]

omit [Fintype X] in
private theorem bond_box_apply (J : Matrix X X ℝ) (Q : Finset X) (x z : X) : bondMatrix (boxBonds J Q) x z = if x ∈ Q ∧ z ∈ Q then bondMatrix J x z else 0 := by
  rcases eq_or_ne x z with rfl | hxz
  · simp [bondMatrix_self]
  · rw [bondMatrix_of_ne _ hxz, bondMatrix_of_ne _ hxz, boxBonds, Matrix.of_apply]

omit [Fintype X] in
private theorem bond_box_le {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) (Q : Finset X) (x z : X) : bondMatrix (boxBonds J Q) x z ≤ bondMatrix J x z := by
  rw [bond_box_apply]
  split_ifs
  exacts [le_rfl, bondMatrix_nonneg hJ x z]

variable {b : ℝ} {J : Matrix X X ℝ} (h : X → ℝ) (Q : Finset X)

/-- The change of the conditional probability at a site of `Q` (line 9399). -/
private theorem abs_plusProb_box_le (hb : 0 ≤ b) (hJ : IsFerromagnetic J) {x : X} (hx : x ∈ Q) (σ : X → Bool) :
    |plusProb b J h x σ - plusProb b (boxBonds J Q) h x σ| ≤ (b * ∑ z ∈ Qᶜ, J x z) / 2 := by
  have h1 : (bondMatrix J *ᵥ spinField b σ) x - (bondMatrix (boxBonds J Q) *ᵥ spinField b σ) x = ∑ z ∈ Qᶜ, J x z * spinField b σ z := by
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_sum_compl Q, Finset.sum_eq_zero, zero_add]
    · refine Finset.sum_congr rfl fun z hz => ?_
      have hz' := Finset.mem_compl.1 hz
      rw [bond_box_apply, ite_eq_right fun hc => hz' hc.2, bondMatrix_of_ne J (show x ≠ z from fun hc => hz' (hc ▸ hx))]
      ring
    · intro z hz
      rw [bond_box_apply, ite_eq_left ⟨hx, hz⟩, sub_self]
  have h2 : |∑ z ∈ Qᶜ, J x z * spinField b σ z| ≤ (∑ z ∈ Qᶜ, J x z) * √b := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz => ?_)
    rw [abs_mul, spinField_apply, abs_spinValue, abs_of_nonneg (hJ.2 x z fun hc => Finset.mem_compl.1 hz (hc ▸ hx))]
  have h3 := abs_tanh_sub_le (√b * ((bondMatrix J *ᵥ spinField b σ) x + h x)) (√b * ((bondMatrix (boxBonds J Q) *ᵥ spinField b σ) x + h x))
  rw [← mul_sub, add_sub_add_right_eq_sub, h1, abs_mul, abs_of_nonneg (Real.sqrt_nonneg b)] at h3
  have h4 := h3.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg b))
  have h5 : √b * ((∑ z ∈ Qᶜ, J x z) * √b) = b * ∑ z ∈ Qᶜ, J x z := by linear_combination (∑ z ∈ Qᶜ, J x z) * Real.mul_self_sqrt hb
  rw [h5] at h4
  rw [plusProb, plusProb, ← sub_div, add_sub_add_left_eq_sub, abs_div, abs_two]
  exact div_le_div_of_nonneg_right h4 two_pos.le

private theorem resample_sub_resample (J J' : Matrix X X ℝ) (x : X) (f : (X → Bool) → ℝ) (σ : X → Bool) : resample b J h x f σ - resample b J' h x f σ =
    (plusProb b J h x σ - plusProb b J' h x σ) * (f (Function.update σ x true) - f (Function.update σ x false)) := by
  simp only [resample]
  ring

/-- `|(L - L^Q) P_s^Q φ(y)| ≤ 2√b ∑_{x ∈ Q} j_Q(x) e^{sbJ}(x,y)`. -/
private theorem abs_rate_sub_le (hb : 0 ≤ b) (hJ : IsFerromagnetic J) {s : ℝ} (hs : 0 ≤ s) {y : X} (hy : y ∈ Q) (σ : X → Bool) :
    |(isingRate b J h *ᵥ (isingHeatBath b (boxBonds J Q) h s *ᵥ fun σ => spinField b σ y)) σ -
        (isingRate b (boxBonds J Q) h *ᵥ (isingHeatBath b (boxBonds J Q) h s *ᵥ fun σ => spinField b σ y)) σ| ≤
      2 * √b * ∑ x ∈ Q, (b * ∑ z ∈ Qᶜ, J x z) * NormedSpace.exp ((s * b) • bondMatrix J) x y := by
  have hJ' := boxBonds_ferromagnetic hJ Q
  set u := isingHeatBath b (boxBonds J Q) h s *ᵥ fun σ => spinField b σ y
  have hu (x : X) := flipChange_isingHeatBath_spin_le' h hb hJ' hs x y
  have hout {x : X} (hx : x ∉ Q) : u (Function.update σ x true) - u (Function.update σ x false) = 0 := by
    have h1 : NormedSpace.exp ((s * b) • bondMatrix (boxBonds J Q)) x y = 0 := by
      refine exp_apply_of_row_eq_zero (fun l => ?_) fun hc => hx (hc ▸ hy)
      rw [Matrix.smul_apply, bond_box_apply, ite_eq_right fun hc => hx hc.1, smul_zero]
    have h2 := (abs_flip_le u x σ).trans (hu x)
    rw [h1, mul_zero] at h2
    exact abs_nonpos_iff.1 h2
  rw [isingRate_mulVec, isingRate_mulVec, ← Finset.sum_sub_distrib, ← Finset.sum_add_sum_compl Q]
  have h3 : ∑ x ∈ Qᶜ, (resample b J h x u σ - u σ - (resample b (boxBonds J Q) h x u σ - u σ)) = 0 :=
    Finset.sum_eq_zero fun x hx => by rw [sub_sub_sub_cancel_right, resample_sub_resample, hout (Finset.mem_compl.1 hx), mul_zero]
  rw [h3, add_zero, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
  rw [sub_sub_sub_cancel_right, resample_sub_resample, abs_mul]
  have hj : 0 ≤ b * ∑ z ∈ Qᶜ, J x z := mul_nonneg hb (Finset.sum_nonneg fun z hz => hJ.2 x z fun hc => Finset.mem_compl.1 hz (hc ▸ hx))
  have h4 : NormedSpace.exp ((s * b) • bondMatrix (boxBonds J Q)) x y ≤ NormedSpace.exp ((s * b) • bondMatrix J) x y :=
    exp_apply_mono (fun i j => mul_nonneg (mul_nonneg hs hb) (bondMatrix_nonneg hJ' i j))
      (fun i j => mul_le_mul_of_nonneg_left (bond_box_le hJ Q i j) (mul_nonneg hs hb)) x y
  have h5 := (abs_flip_le u x σ).trans ((hu x).trans (mul_le_mul_of_nonneg_left h4 (by positivity)))
  have h6 : (b * ∑ z ∈ Qᶜ, J x z) / 2 ≤ b * ∑ z ∈ Qᶜ, J x z := half_le_self hj
  refine (mul_le_mul ((abs_plusProb_box_le h Q hb hJ hx σ).trans h6) h5 (abs_nonneg _) hj).trans (le_of_eq ?_)
  ring

/-- **The comparison with a box** (lines 9401–9405). -/
private theorem abs_heatBath_sub_box_le (hb : 0 ≤ b) (hJ : IsFerromagnetic J) {t : ℝ} (ht : 0 ≤ t) {y : X} (hy : y ∈ Q) (σ : X → Bool) :
    |(isingHeatBath b J h t *ᵥ fun σ => spinField b σ y) σ - (isingHeatBath b (boxBonds J Q) h t *ᵥ fun σ => spinField b σ y) σ| ≤
      2 * √b * ∑ x ∈ Q, (b * ∑ z ∈ Qᶜ, J x z) * ∫ s in (0 : ℝ)..t, NormedSpace.exp ((s * b) • bondMatrix J) x y := by
  set g : (X → Bool) → ℝ := fun σ => spinField b σ y
  let u : ℝ → (X → Bool) → ℝ := fun s => isingHeatBath b (boxBonds J Q) h s *ᵥ g
  let D : ℝ → ℝ := fun s => ∑ τ, isingHeatBath b J h (t - s) σ τ * u s τ
  let w : ℝ → (X → Bool) → ℝ := fun s τ => (isingRate b J h *ᵥ u s) τ - (isingRate b (boxBonds J Q) h *ᵥ u s) τ
  let D' : ℝ → ℝ := fun s => -(isingHeatBath b J h (t - s) *ᵥ w s) σ
  have hD (s : ℝ) : HasDerivAt D (D' s) s := by
    have h1 (τ : X → Bool) := ((hasDerivAt_isingHeatBath b J h (t - s) σ τ).scomp s ((hasDerivAt_id s).const_sub t)).mul
      (hasDerivAt_isingHeatBath_mulVec b (boxBonds J Q) h s g τ)
    have hS : HasDerivAt D _ s := HasDerivAt.fun_sum fun τ (_ : τ ∈ Finset.univ) => h1 τ
    refine hS.congr_deriv (Eq.symm ?_)
    have h2 : ∑ τ, (isingHeatBath b J h (t - s) * isingRate b J h) σ τ * u s τ = (isingHeatBath b J h (t - s) *ᵥ (isingRate b J h *ᵥ u s)) σ := by
      rw [Matrix.mulVec_mulVec]
      rfl
    have h3 : (isingHeatBath b J h (t - s) *ᵥ w s) σ = (isingHeatBath b J h (t - s) *ᵥ (isingRate b J h *ᵥ u s)) σ -
        (isingHeatBath b J h (t - s) *ᵥ (isingRate b (boxBonds J Q) h *ᵥ u s)) σ := by
      rw [← Pi.sub_apply, ← Matrix.mulVec_sub]
      rfl
    change -(isingHeatBath b J h (t - s) *ᵥ w s) σ = _
    rw [h3, ← h2, neg_sub, sub_eq_neg_add, ← Finset.sum_neg_distrib, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun τ _ => ?_) rfl
    simp only [smul_eq_mul, neg_mul, one_mul]
    rfl
  have hu (τ : X → Bool) : Continuous fun s => u s τ := continuous_isingHeatBath_mulVec b (boxBonds J Q) h g τ
  have hc : Continuous D' := by
    refine Continuous.neg (continuous_finsetSum _ fun τ _ => ((continuous_isingHeatBath_apply b J h σ τ).comp (continuous_const.sub continuous_id)).mul (Continuous.sub ?_ ?_))
    · exact continuous_finsetSum _ fun ρ _ => continuous_const.mul (hu ρ)
    · exact continuous_finsetSum _ fun ρ _ => continuous_const.mul (hu ρ)
  have h0 : D 0 = (isingHeatBath b J h t *ᵥ g) σ := by
    change ∑ τ, isingHeatBath b J h (t - 0) σ τ * (isingHeatBath b (boxBonds J Q) h 0 *ᵥ g) τ = _
    rw [sub_zero, isingHeatBath_zero, Matrix.one_mulVec]
    rfl
  have h1 : D t = (isingHeatBath b (boxBonds J Q) h t *ᵥ g) σ := by simp [D, u, isingHeatBath_zero, Matrix.one_apply]
  have hI : ∫ s in (0 : ℝ)..t, D' s = D t - D 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hD s) (hc.intervalIntegrable 0 t)
  have hci (x : X) : Continuous fun s : ℝ => (b * ∑ z ∈ Qᶜ, J x z) * NormedSpace.exp ((s * b) • bondMatrix J) x y := continuous_const.mul (continuous_bond_exp b J x y)
  have hR : 2 * √b * ∑ x ∈ Q, (b * ∑ z ∈ Qᶜ, J x z) * ∫ s in (0 : ℝ)..t, NormedSpace.exp ((s * b) • bondMatrix J) x y =
      ∫ s in (0 : ℝ)..t, 2 * √b * ∑ x ∈ Q, (b * ∑ z ∈ Qᶜ, J x z) * NormedSpace.exp ((s * b) • bondMatrix J) x y := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun x _ => (hci x).intervalIntegrable 0 t]
    simp only [intervalIntegral.integral_const_mul]
  rw [← h0, ← h1, abs_sub_comm, ← hI, hR, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le ht (Filter.Eventually.of_forall fun s hs => ?_)
    ((continuous_const.mul (continuous_finsetSum _ fun x _ => hci x)).intervalIntegrable 0 t)
  rw [Real.norm_eq_abs, abs_neg]
  exact abs_isingHeatBath_mulVec_le b J h (sub_nonneg.2 hs.2) (fun τ => abs_rate_sub_le h Q hb hJ hs.1.le hy τ) σ

/-! ### The dynamics in the box -/

/-- The restriction to `Q` of a configuration, as a matrix that acts on functions. -/
private def restrictMatrix (Q : Finset X) : Matrix (X → Bool) (Q → Bool) ℝ := Matrix.of fun σ τ => if τ = fun x : Q => σ x then 1 else 0

omit [Fintype X] in
private theorem restrictMatrix_mulVec (f : (Q → Bool) → ℝ) (σ : X → Bool) : (restrictMatrix Q *ᵥ f) σ = f fun x => σ x := by
  simp [restrictMatrix, Matrix.mulVec, dotProduct]

private theorem plusProb_box (J : Matrix X X ℝ) (x : Q) (σ : X → Bool) :
    plusProb b (boxBonds J Q) h x σ = plusProb b (J.submatrix ((↑) : Q → X) (↑)) (fun x : Q => h x) x fun x => σ x := by
  have h1 : (bondMatrix (boxBonds J Q) *ᵥ spinField b σ) x = (bondMatrix (J.submatrix ((↑) : Q → X) (↑)) *ᵥ spinField b fun x : Q => σ x) x := by
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_add_sum_compl Q, Finset.sum_eq_zero (s := Qᶜ), add_zero, ← Finset.sum_coe_sort Q]
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [bond_box_apply, ite_eq_left ⟨x.2, z.2⟩]
      simp only [bondMatrix, Matrix.of_apply, Matrix.submatrix_apply, Subtype.ext_iff, spinField_apply]
    · intro z hz
      rw [bond_box_apply, ite_eq_right fun hc => Finset.mem_compl.1 hz hc.2, zero_mul]
  rw [plusProb, plusProb, h1]

/-- On functions of the spins in `Q` the generator without the bonds to the outside is the generator in `Q`. -/
private theorem rate_box_intertwine (J : Matrix X X ℝ) (f : (Q → Bool) → ℝ) :
    isingRate b (boxBonds J Q) h *ᵥ (restrictMatrix Q *ᵥ f) = restrictMatrix Q *ᵥ (isingRate b (J.submatrix ((↑) : Q → X) (↑)) (fun x : Q => h x) *ᵥ f) := by
  funext σ
  rw [restrictMatrix_mulVec, isingRate_mulVec, isingRate_mulVec, ← Finset.sum_add_sum_compl Q, Finset.sum_eq_zero (s := Qᶜ), add_zero, ← Finset.sum_coe_sort Q]
  · refine Finset.sum_congr rfl fun x _ => ?_
    have hr (s : Bool) : (fun z : Q => Function.update σ (x : X) s z) = Function.update (fun z : Q => σ z) x s := by
      funext z
      rcases eq_or_ne z x with rfl | hz
      · simp
      · rw [Function.update_of_ne hz, Function.update_of_ne fun hc => hz (Subtype.ext hc)]
    simp only [resample, restrictMatrix_mulVec, plusProb_box, hr]
  · intro x hx
    rw [resample_of_forall b _ h x fun σ s => ?_, sub_self]
    rw [restrictMatrix_mulVec, restrictMatrix_mulVec]
    congr 1
    funext z
    exact Function.update_of_ne (show (z : X) ≠ x from fun hc => Finset.mem_compl.1 hx (hc ▸ z.2)) _ _

private theorem isingMean_box (J : Matrix X X ℝ) (t : ℝ) (y : Q) (σ : X → Bool) :
    isingMean b (boxBonds J Q) h t (fun φ => φ y) σ = isingMean b (J.submatrix ((↑) : Q → X) (↑)) (fun x : Q => h x) t (fun φ => φ y) fun x => σ x := by
  have h1 := exp_mulVec_intertwine (A := t • isingRate b (boxBonds J Q) h) (B := t • isingRate b (J.submatrix ((↑) : Q → X) (↑)) fun x : Q => h x) (restrictMatrix Q)
    (fun v => by rw [Matrix.smul_mulVec, Matrix.smul_mulVec, rate_box_intertwine, Matrix.mulVec_smul]) fun τ => spinField b τ y
  have h2 : (restrictMatrix Q *ᵥ fun τ => spinField b τ y) = fun σ : X → Bool => spinField b σ y := funext fun σ => restrictMatrix_mulVec Q _ σ
  rw [h2] at h1
  rw [isingMean_eq, isingMean_eq, isingHeatBath, h1, restrictMatrix_mulVec]
  rfl

end Phi44Eps.Proofs.HeatBath

namespace Phi44Eps.Proofs

open HeatBath

/-- The comparison with a box (lines 9397–9405). -/
theorem isingHeatBathBox : Phi44Eps.IsingHeatBathBox.Stmt := fun _ _ _ _ J h Q hb hJ t y σ ht =>
  ⟨abs_heatBath_sub_box_le h Q hb.le hJ ht y.2 σ, isingMean_box h Q J t y σ⟩

end Phi44Eps.Proofs
