module

public import SigmaModel.Proofs.Loc.Score.PolyTerms
public import SigmaModel.Proofs.Spin.Divergence.FoldedScore
public import SigmaModel.Proofs.Tools.History.RotationDerivative
public import SigmaModel.Proofs.Lift.FlatCost.PolySupport
public import SigmaModel.Proofs.Spin.Prediction.MomentBounds

/-! The local polynomial derivative estimate of FieldKineticScore, L8038–L8041. -/

public section

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace SigmaModel.FieldKinetic

open Bg LocScore LocNear
noncomputable section

theorem siteCurve_eq_rotateSite {G : Type*} {n : ℕ} (x : G)
    (R : Amb n →L[ℝ] Amb n) (hR : SpinSkew R) (q : Config G n) (t : ℝ) :
    siteCurve x R q t = LocFreeMoment.rotateSite x R hR t q := by
  exact LocFreeMoment.rotateSite_eq_word x R hR (fun _ => t) q

theorem poly_order_indices {p : ℕ × ℕ} (hp : p ∈ polyOrders) :
    1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.2 ≤ 3 := by
  rcases p with ⟨j, h⟩
  simp [polyOrders] at hp
  rcases hp with h | h | h | h | h <;> omega

theorem coefficient_budget {a : PolyCoef} {τ : ℕ → ℕ → ℝ} {A : ℝ}
    (ha : CoefBound a τ A) {p : ℕ × ℕ} (hp : p ∈ polyOrders)
    (S : Finset (Fin p.2 → Site 0 0 × Site 0 0)) :
    ∑ r ∈ S, |a p.1 p.2 r| * polyDerivativeWeight r ≤ A := by
  have hw (x : Site 0 0) : 1 ≤ polyWeight (τ p.1 p.2) x := by
    unfold polyWeight
    exact one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by linarith [Real.sqrt_nonneg (sqNorm x)]))
      (Real.one_le_exp (mul_nonneg (ha p hp).1.le (Real.sqrt_nonneg _)))
  refine (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)).trans
    ((ha p hp).2 S)
  unfold polyDerivativeWeight
  apply add_le_add
  · exact Finset.one_le_prod₀ fun i _ =>
      one_le_mul_of_one_le_of_one_le (hw _) (hw _)
  · split_ifs <;> try rfl
    exact le_mul_of_one_le_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (one_le_pow₀ (hw _))

open Classical in
/-- A derivative bound in terms of the largest chord from the anchor in a readout. -/
theorem ambient_poly_derivative {J : Type} [Fintype J] {n h : ℕ} (hh : h ≤ 3)
    (locate : Site 0 0 → J) (sym : Finset (Bool × Bool × Bool))
    (r : Fin h → Site 0 0 × Site 0 0) (q : Config J n)
    (x : J) (R : Amb n →L[ℝ] Amb n) (hR : SpinSkew R)
    {D : ℝ} (hD : 0 ≤ D)
    (hc : ∀ j : J, ‖(q j : Amb n) - q (locate 0)‖ ≤ D) :
    |rotDeriv x R (ambientPoly locate sym r 0) (ambientConfig q)| ≤
      (8 * h * (D ^ 2) ^ (h - 1) * D * ‖R‖) * polyDerivativeWeight r := by
  let Q (t : ℝ) : Config (Site 0 0) n := siteCurve x R q t ∘ locate
  let v (j : Site 0 0) : Amb n := if locate j = x then R (q x) else 0
  have hv (j : Site 0 0) : HasDerivAt (fun t => (Q t j : Amb n)) (v j) 0 :=
    by simpa only [Q, v, Function.comp_apply] using hasDerivAt_siteCurve x hR q (locate j)
  have hb (j : Site 0 0) : ‖v j‖ ≤ ‖R‖ := by
    dsimp [v]
    split_ifs
    · exact (R.le_opNorm _).trans_eq (by simp)
    · exact norm_zero.trans_le (norm_nonneg _)
  have hch (j : Site 0 0) : ‖(Q 0 j : Amb n) - Q 0 0‖ ≤ D := by
    simpa only [Q, siteCurve_zero x hR, Function.comp_apply] using hc (locate j)
  obtain ⟨d, hd, hbd⟩ := polyTerm_deriv_bound sym r 0 Q v hD (norm_nonneg R) hv
    (fun j _ => hch j) hb
  have htrace (t : ℝ) : ambientPoly locate sym r 0
      (ambientConfig (LocFreeMoment.rotateSite x R hR t q)) = polyTermOn sym r 0 (Q t) := by
    rw [← siteCurve_eq_rotateSite x R hR q t, ambientPoly_eq]
  have hder := hd.congr_of_eventuallyEq (Filter.Eventually.of_forall htrace)
  have hword := LocFreeMoment.locWordDeriv_eq_of_hasDeriv x R hR
    (fun q => ambientPoly locate sym r 0 (ambientConfig q)) q d hder
  obtain ⟨_, _, hj⟩ := ambientPoly_jets n 1
  rw [Tools.locWordDeriv_singleton_eq_rotDeriv x R hR
    ((hj hh locate sym r 0).1.differentiable (by simp)) q] at hword
  rw [hword]
  exact hbd

/-- One retained order of the polynomial action, before multiplication by the stiffness. -/
def orderPoly {J : Type} [Fintype J] {n : ℕ} (a : PolyCoef) (σ : ℝ)
    (sym : Finset (Bool × Bool × Bool)) (locate : Site 0 0 → J)
    (p : ℕ × ℕ) (v : J → Amb n) : ℝ :=
  ∑ r ∈ LiftFlat.retainedDisplacements p.2 (σ ^ 5),
    a p.1 p.2 r * ambientPoly locate sym r 0 v

theorem orderPoly_smooth {J : Type} [Fintype J] {n : ℕ} (a : PolyCoef) (σ : ℝ)
    (sym : Finset (Bool × Bool × Bool)) (locate : Site 0 0 → J)
    (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
    ContDiff ℝ (⊤ : ENat) (orderPoly (n := n) a σ sym locate p) := by
  obtain ⟨_, _, hj⟩ := ambientPoly_jets n 1
  exact ContDiff.sum fun r _ =>
    contDiff_const.mul (hj (poly_order_indices hp).2.2 locate sym r 0).1

open Classical in
theorem orderPoly_derivative {J : Type} [Fintype J] {n : ℕ}
    {a : PolyCoef} {τ : ℕ → ℕ → ℝ} {A : ℝ} (ha : CoefBound a τ A)
    (σ : ℝ) (sym : Finset (Bool × Bool × Bool)) (locate : Site 0 0 → J)
    (p : ℕ × ℕ) (hp : p ∈ polyOrders) (q : Config J n)
    (x : J) (R : Amb n →L[ℝ] Amb n) (hR : SpinSkew R)
    {D : ℝ} (hD : 0 ≤ D) (hc : ∀ j, ‖(q j : Amb n) - q (locate 0)‖ ≤ D) :
    |rotDeriv x R (orderPoly a σ sym locate p) (ambientConfig q)| ≤
      8 * p.2 * D ^ (2 * p.2 - 1) * ‖R‖ * A := by
  obtain ⟨_, _, hj⟩ := ambientPoly_jets n 1
  obtain ⟨_, hh, hh₃⟩ := poly_order_indices hp
  let S := LiftFlat.retainedDisplacements p.2 (σ ^ 5)
  have hsm (r : Fin p.2 → Site 0 0 × Site 0 0) :
      Differentiable ℝ (ambientPoly (n := n) locate sym r 0) :=
    (hj hh₃ locate sym r 0).1.differentiable (by simp)
  have he : rotDeriv x R (orderPoly a σ sym locate p) (ambientConfig q) =
      ∑ r ∈ S, a p.1 p.2 r * rotDeriv x R
        (ambientPoly locate sym r 0) (ambientConfig q) := by
    unfold orderPoly rotDeriv
    rw [fderiv_fun_sum (fun r _ => ((hsm r).const_mul _).differentiableAt), sum_apply]
    apply Finset.sum_congr rfl
    intro r _
    rw [fderiv_const_mul (hsm r).differentiableAt, smul_apply, smul_eq_mul]
  rw [he]
  let C := 8 * (p.2 : ℝ) * D ^ (2 * p.2 - 1) * ‖R‖
  have hpow : (D ^ 2) ^ (p.2 - 1) * D = D ^ (2 * p.2 - 1) := by
    rw [← pow_mul, ← pow_succ]
    congr 1
    omega
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ r ∈ S, C * (|a p.1 p.2 r| * polyDerivativeWeight r) := by
      apply Finset.sum_le_sum
      intro r _
      rw [abs_mul]
      have h := ambient_poly_derivative hh₃ locate sym r q x R hR hD hc
      have h' : |rotDeriv x R (ambientPoly locate sym r 0) (ambientConfig q)| ≤
          C * polyDerivativeWeight r := by
        convert h using 1
        unfold C
        rw [← hpow]
        ring
      exact (mul_le_mul_of_nonneg_left h' (abs_nonneg _)).trans_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (coefficient_budget ha hp S) (by positivity)

/-- Unscaled local polynomial with all five orders. -/
def localPolynomial {J : Type} [Fintype J] {n : ℕ} (a : PolyCoef) (b σ : ℝ)
    (sym : Finset (Bool × Bool × Bool)) (locate : Site 0 0 → J) (v : J → Amb n) : ℝ :=
  ∑ p ∈ polyOrders, b ^ ((p.2 : ℤ) - p.1) * orderPoly a σ sym locate p v

theorem localPolynomial_smooth {J : Type} [Fintype J] {n : ℕ}
    (a : PolyCoef) (b σ : ℝ) (sym : Finset (Bool × Bool × Bool))
    (locate : Site 0 0 → J) :
    ContDiff ℝ (⊤ : ENat) (localPolynomial (n := n) a b σ sym locate) :=
  ContDiff.sum fun p hp => contDiff_const.mul (orderPoly_smooth a σ sym locate p hp)

theorem localPolynomial_trace {J : Type} [Fintype J] {n : ℕ}
    (a : PolyCoef) (b σ : ℝ) (sym : Finset (Bool × Bool × Bool))
    (locate : Site 0 0 → J) (q : Config J n) :
    localPolynomial a b σ sym locate (ambientConfig q) =
      ∑ p ∈ polyOrders, b ^ ((p.2 : ℤ) - p.1) *
        ∑' r, if (∑ j, (euclNorm (toLattice (r j).1) +
          euclNorm (toLattice (r j).2))) ≤ σ ^ 5 then
          a p.1 p.2 r * polyTermOn sym r 0 (q ∘ locate) else 0 := by
  unfold localPolynomial
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  rw [tsum_eq_sum (s := LiftFlat.retainedDisplacements p.2 (σ^5))]
  · unfold orderPoly
    apply Finset.sum_congr rfl
    intro r hr
    rw [ite_eq_left (LiftFlat.mem_retainedDisplacements.mp hr), ambientPoly_eq]
  · intro r hr
    exact ite_eq_right (mt LiftFlat.mem_retainedDisplacements.mpr hr)

private theorem polynomial_scale {p : ℕ × ℕ} (hp : p ∈ polyOrders)
    {b : ℝ} (hb : 1 ≤ b) :
    b ^ ((p.2 : ℤ) - p.1) * spinNoise b ^ (2 * p.2 - 1) ≤ spinNoise b := by
  have hb₀ := zero_lt_one.trans_le hb
  have hg : 0 ≤ spinNoise b := by unfold spinNoise; positivity
  have hg₁ : spinNoise b ≤ 1 := by
    unfold spinNoise
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hb)
  have hs : spinNoise b ^ 2 = b⁻¹ := by
    unfold spinNoise
    rw [inv_pow, Real.sq_sqrt hb₀.le]
  have he : b * spinNoise b ^ 2 = 1 := by rw [hs, mul_inv_cancel₀ hb₀.ne']
  rcases p with ⟨j, h⟩
  simp [polyOrders] at hp
  rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · norm_num
    calc
      b * spinNoise b ^ 3 = (b * spinNoise b ^ 2) * spinNoise b := by ring
      _ ≤ _ := by rw [he, one_mul]
  · norm_num
  · norm_num
    calc
      b * spinNoise b ^ 5 = (b * spinNoise b ^ 2) * spinNoise b ^ 3 := by ring
      _ ≤ _ := by
        rw [he, one_mul]
        simpa only [pow_one] using pow_le_pow_of_le_one hg hg₁ (show 1 ≤ 3 by decide)
  · norm_num
    simpa only [pow_one] using pow_le_pow_of_le_one hg hg₁ (show 1 ≤ 3 by decide)
  · norm_num
    rw [← hs]
    rw [← pow_succ]
    simpa only [pow_one] using pow_le_pow_of_le_one hg hg₁ (show 1 ≤ 3 by decide)

open Classical in
/-- The small derivative of each polynomial order can be integrated using the
moment of the largest chord from the anchor. -/
theorem local_polynomial_lp {Ω J : Type} [MeasurableSpace Ω] [Fintype J]
    {n : ℕ} (μ : Measure Ω) (p : ℝ≥0) (hp : 1 ≤ p)
    {a : PolyCoef} {τ : ℕ → ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A) (ha : CoefBound a τ A)
    {b : ℝ} (hb : 1 ≤ b) (σ : ℝ) (sym : Finset (Bool × Bool × Bool))
    (locate : Site 0 0 → J) (q : Ω → Config J n) (hq : Measurable q)
    (x : J) (R : Amb n →L[ℝ] Amb n) (hR : SpinSkew R)
    (D : Ω → ℝ) (hD : ∀ ω, 0 ≤ D ω) (hDm : StronglyMeasurable D)
    (hc : ∀ ω j, ‖(q ω j : Amb n) - q ω (locate 0)‖ ≤ D ω)
    {W : ℝ} (hW : 1 ≤ W)
    (hM : ∀ m : ℕ, 1 ≤ m → m ≤ 5 →
      eLpNorm D ((m * p : ℝ≥0) : ℝ≥0∞) μ ≤ ENNReal.ofReal (W * spinNoise b)) :
    eLpNorm (fun ω => rotDeriv x R (localPolynomial a b σ sym locate)
      (ambientConfig (q ω))) (p : ℝ≥0∞) μ ≤
      ENNReal.ofReal (120 * ‖R‖ * A * W ^ 5 * spinNoise b) := by
  let g (j : ℕ × ℕ) (ω : Ω) := b ^ ((j.2 : ℤ) - j.1) *
    rotDeriv x R (orderPoly a σ sym locate j) (ambientConfig (q ω))
  have he : (fun ω => rotDeriv x R (localPolynomial a b σ sym locate)
      (ambientConfig (q ω))) = ∑ j ∈ polyOrders, g j := by
    funext ω
    unfold localPolynomial rotDeriv
    rw [fderiv_fun_sum (fun j hj => ((orderPoly_smooth a σ sym locate j hj).differentiable
      (by simp)).const_mul _ |>.differentiableAt), sum_apply, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j hj
    rw [fderiv_const_mul ((orderPoly_smooth a σ sym locate j hj).differentiable
      (by simp)).differentiableAt, smul_apply, smul_eq_mul]
    rfl
  rw [he]
  refine (eLpNorm_sum_le (by exact_mod_cast hp)).trans ?_
  have hg (j : ℕ × ℕ) (hj : j ∈ polyOrders) :
      eLpNorm (g j) (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (24 * ‖R‖ * A * W ^ 5 * spinNoise b) := by
    obtain ⟨_, hh, hh₃⟩ := poly_order_indices hj
    let m := 2 * j.2 - 1
    let c := b ^ ((j.2 : ℤ) - j.1) * (8 * (j.2 : ℝ) * ‖R‖ * A)
    have hc₀ : 0 ≤ c := by positivity
    have hgsm : StronglyMeasurable (g j) := by
      apply StronglyMeasurable.const_mul
      have hd : ContDiff ℝ 1 (orderPoly (n := n) a σ sym locate j) :=
        (orderPoly_smooth a σ sym locate j hj).of_le (by simp)
      have hcont : Continuous (rotDeriv x R (orderPoly (n := n) a σ sym locate j)) :=
        (hd.continuous_fderiv (by norm_num)).clm_apply (siteGenerator x R).continuous
      exact (hcont.measurable.comp ((continuous_pi fun i =>
        continuous_subtype_val.comp (continuous_apply i)).measurable.comp hq)).stronglyMeasurable
    have hval (ω : Ω) : ‖g j ω‖ ≤ c * D ω ^ m := by
      dsimp only [g]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ b ^ ((j.2 : ℤ) - j.1))]
      exact (mul_le_mul_of_nonneg_left
        (orderPoly_derivative ha σ sym locate j hj (q ω) x R hR (hD ω) (hc ω))
        (by positivity)).trans_eq (by unfold c m; ring)
    have hgnoise : 0 ≤ spinNoise b := by unfold spinNoise; positivity
    have hbound := SpinPredictionBounds.lp_mono_power μ p m (by dsimp [m]; omega)
      D hD hDm (g j) hgsm c (W * spinNoise b) hc₀ (by positivity) hval
      ⟨hDm, hM m (by dsimp [m]; omega) (by dsimp [m]; omega)⟩
    refine hbound.2.trans (ENNReal.ofReal_le_ofReal ?_)
    have hpow : W ^ m ≤ W ^ 5 := pow_le_pow_right₀ hW (by dsimp [m]; omega)
    have hscale := polynomial_scale hj hb
    have hs : c * (W * spinNoise b) ^ m =
        (8 * (j.2 : ℝ) * ‖R‖ * A) * W ^ m *
          (b ^ ((j.2 : ℤ) - j.1) * spinNoise b ^ m) := by
      unfold c
      rw [mul_pow]
      ring
    rw [hs]
    have hh' : (8 * (j.2 : ℝ)) ≤ 24 := by exact_mod_cast
      (show 8 * j.2 ≤ 24 by omega)
    gcongr
  refine (Finset.sum_le_sum hg).trans_eq ?_
  rw [Finset.sum_const, show polyOrders.card = 5 by decide, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  ring

open Classical in
/-- Read the retained polynomial displacements into the patch; unused sites
can be read at the centre. -/
def patchRead (σ : ℝ) (z : Lattice) : spinActionPatch σ 0 :=
  if h : z ∈ spinActionPatch σ 0 then ⟨z, h⟩ else ⟨0, spinWindow_centre 0 _⟩

theorem patchRead_zero (σ : ℝ) : (patchRead σ 0).val = 0 := by
  classical
  simp [patchRead, spinActionPatch, spinWindow_centre]

open SpinSmoothing in
theorem patchPolynomial_trace {G : Type} [AddCommGroup G] {n : ℕ}
    (T : Periods G) (K : StepRules) (i : ℕ) {σ : ℝ} (hσ : 3 ≤ σ)
    (b : ℝ) (a : Lattice) (q : Config G n) :
    localPolynomial (K.poly i) b σ K.sym (patchRead σ ∘ toLattice)
      (fun j => (q (T.proj (a + j.val)) : Amb n)) =
      spinActionMain K i σ b (fun _ => 0) a (q ∘ T.proj) := by
  classical
  let Q : Config (spinActionPatch σ 0) n := fun j => q (T.proj (a + j.val))
  let v : Config Lattice n := Q ∘ patchRead σ
  have he : spinActionMain K i σ b (fun _ => 0) 0 v =
      spinActionMain K i σ b (fun _ => 0) 0 (fun z => q (T.proj (z + a))) := by
    apply main_dependsOn K i hσ b (fun _ => 0)
    intro z hz
    have hz' : z ∈ spinActionPatch σ 0 := hz
    simp [v, Q, patchRead, hz', add_comm]
  rw [show (fun j : spinActionPatch σ 0 => (q (T.proj (a + j.val)) : Amb n)) =
    ambientConfig Q from rfl, localPolynomial_trace]
  rw [main_translate K i σ b (fun _ => 0) a (q ∘ T.proj)]
  change _ = spinActionMain K i σ b (fun _ => 0) 0 (fun z => q (T.proj (z + a)))
  rw [← he]
  simp only [spinActionMain, spinActionKernel, Finset.sum_const_zero, neg_zero,
    ite_self, zero_mul, mul_zero, zero_add]
  rfl

private theorem patch_norm_bound {r : ℕ} (z : spinWindow 0 r) :
    euclNorm z.val ≤ 2 * r := by
  have hz := z.property
  simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc, Pi.zero_apply,
    zero_sub, zero_add] at hz
  have h (j : Fin 2) : |(z.val j : ℝ)| ≤ r := by
    exact_mod_cast abs_le.mpr (hz j)
  rw [euclNorm, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hj (j : Fin 2) : (z.val j : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 :=
    sq_le_sq.mpr ((h j).trans_eq (abs_of_nonneg (Nat.cast_nonneg r)).symm)
  nlinarith [hj 0, hj 1]

open Classical in
theorem patch_polynomial_lp {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ}
    (T : Periods G) {σ : ℝ} (hσ : 1 ≤ σ) (hT : T.Long (4 * (⌈σ^6⌉₊ : ℝ) + 1))
    (μ : Measure (Config G n)) (p : ℝ≥0) (hp : 1 ≤ p)
    {a : PolyCoef} {τ : ℕ → ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A) (ha : CoefBound a τ A)
    {b : ℝ} (hb : 1 ≤ b) (sym : Finset (Bool × Bool × Bool))
    (x : G) (R : Amb n →L[ℝ] Amb n) (hR : SpinSkew R) {C : ℝ} (hC : 1 ≤ C)
    (hch : ∀ (y z : Lattice) (m : ℕ), 1 ≤ m → m ≤ 5 →
      eLpNorm (fun q : Config G n => (q (T.proj (y + z)) : Amb n) - q (T.proj y))
        ((m * p : ℝ≥0) : ℝ≥0∞) μ ≤ ENNReal.ofReal (C * euclNorm z * spinNoise b)) :
    let r := ⌈σ^6⌉₊
    let P := localPolynomial (n := n) a b σ sym (patchRead σ ∘ toLattice)
    eLpNorm (fun q : Config G n => rotDeriv x R
      (SpinDivergence.foldedPatchAction T r hT P) (ambientConfig q)) (p : ℝ≥0∞) μ ≤
      ENNReal.ofReal ((2 * (r : ℝ) + 1)^2 * (120 * ‖R‖ * A *
        (1 + (2 * (r : ℝ) + 1)^2 * (2 * r * C))^5 * spinNoise b)) := by
  intro r P
  let J := spinWindow 0 r
  let W := 1 + (2 * (r : ℝ) + 1)^2 * (2 * r * C)
  have hW : 1 ≤ W := le_add_of_nonneg_right (by positivity : 0 ≤ (2 * (r : ℝ) + 1)^2 * (2 * r * C))
  have hg : 0 ≤ spinNoise b := by unfold spinNoise; positivity
  have hP := localPolynomial_smooth (n := n) a b σ sym (patchRead σ ∘ toLattice)
  simp_rw [SpinDivergence.folded_patch_score T r hT P (hP.differentiable (by simp))]
  have he : (fun q : Config G n => ∑ j : J,
      rotDeriv j R P (fun k => (q (x + T.proj (k.val - j.val)) : Amb n))) =
      ∑ j : J, (fun q : Config G n =>
        rotDeriv j R P (fun k => (q (x + T.proj (k.val - j.val)) : Amb n))) := by
    funext q
    simp only [Finset.sum_apply]
  change eLpNorm (fun q : Config G n => ∑ j : J,
    rotDeriv j R P (fun k => (q (x + T.proj (k.val - j.val)) : Amb n))) _ _ ≤ _
  rw [he]
  refine (eLpNorm_sum_le (by exact_mod_cast hp)).trans ?_
  have hs (j : J) :
      eLpNorm (fun q : Config G n => rotDeriv j R P
        (fun k => (q (x + T.proj (k.val-j.val)) : Amb n))) (p : ℝ≥0∞) μ ≤
          ENNReal.ofReal (120 * ‖R‖ * A * W^5 * spinNoise b) := by
    let Q (q : Config G n) : Config J n := fun k => q (x + T.proj (k.val - j.val))
    let o : J := ⟨0, spinWindow_centre 0 r⟩
    let D (q : Config G n) := ∑ k : J, ‖(Q q k : Amb n) - Q q o‖
    have hD : ∀ q, 0 ≤ D q := fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hQ : Continuous Q := by dsimp [Q]; fun_prop
    have hDc : Continuous D := by dsimp [D, Q]; fun_prop
    have hco : (patchRead σ (toLattice (0 : Site 0 0)) : J) = o := by
      apply Subtype.ext
      have hz : toLattice (0 : Site 0 0) = 0 := by
        funext k
        fin_cases k <;> rfl
      rw [hz]
      exact patchRead_zero σ
    have hc (q : Config G n) (k : J) :
        ‖(Q q k : Amb n) - Q q (patchRead σ (toLattice 0))‖ ≤ D q := by
      rw [hco]
      exact Finset.single_le_sum (fun k _ => norm_nonneg ((Q q k : Amb n) - Q q o))
        (Finset.mem_univ k)
    have hM (m : ℕ) (hm : 1 ≤ m) (hm₅ : m ≤ 5) :
        eLpNorm D ((m * p : ℝ≥0) : ℝ≥0∞) μ ≤ ENNReal.ofReal (W * spinNoise b) := by
      let y := T.lift x - j.val
      have hy : T.proj y = x + T.proj (-j.val) := by simp [y, sub_eq_add_neg, T.proj_lift]
      have hq (k : J) :
          (fun q : Config G n => (Q q k : Amb n) - Q q o) =
            fun q => (q (T.proj (y+k.val)) : Amb n) - q (T.proj y) := by
        funext q
        dsimp [Q, o]
        rw [hy, map_add, hy, zero_sub, map_sub, map_neg]
        congr 2
        abel
      have hnorm (k : J) :
          eLpNorm (fun q => ‖(Q q k : Amb n) - Q q o‖)
            ((m*p : ℝ≥0) : ℝ≥0∞) μ ≤ ENNReal.ofReal (2 * r * C * spinNoise b) := by
        have hcont : Continuous (fun q : Config G n => (Q q k : Amb n) - Q q o) := by
          dsimp [Q]; fun_prop
        rw [eLpNorm_norm _ hcont.stronglyMeasurable.aestronglyMeasurable, hq k]
        refine (hch y k.val m hm hm₅).trans (ENNReal.ofReal_le_ofReal ?_)
        have h := patch_norm_bound k
        calc
          _ ≤ C * (2 * r) * spinNoise b := by gcongr
          _ = _ := by ring
      have hmp : (1 : ℝ≥0∞) ≤ ((m*p : ℝ≥0) : ℝ≥0∞) := by
        exact_mod_cast (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm) hp)
      change eLpNorm (fun q : Config G n => ∑ k : J, ‖(Q q k : Amb n) - Q q o‖) _ _ ≤ _
      rw [show (fun q : Config G n => ∑ k : J, ‖(Q q k : Amb n) - Q q o‖) =
        ∑ k : J, (fun q : Config G n => ‖(Q q k : Amb n) - Q q o‖) by
          funext q; simp only [Finset.sum_apply]]
      refine (eLpNorm_sum_le hmp).trans ((Finset.sum_le_sum fun k _ => hnorm k).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe,
        SpinSmoothing.window_card, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      push_cast
      dsimp [W]
      nlinarith
    have hh := local_polynomial_lp μ p hp hA ha hb σ sym (patchRead σ ∘ toLattice)
      Q hQ.measurable j R hR D hD hDc.stronglyMeasurable hc hW hM
    convert hh using 1
    congr 1
    funext ω
    dsimp only [P, Q, ambientConfig]
    congr 1
  refine (Finset.sum_le_sum fun j _ => hs j).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe,
    SpinSmoothing.window_card, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  push_cast
  rfl

end
end SigmaModel.FieldKinetic
