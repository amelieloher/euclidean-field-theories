module

public import Phi44Eps.Defs.S16.Setting
public import Phi44Eps.Statements.S18A.BlockStatements
import Phi44Eps.Proofs.Foundations.FormDomain.Rules
import Phi44Eps.Proofs.S16.Identity.Joint
import Phi44Eps.Proofs.S17.Sites.Near
import Phi44Eps.Proofs.S18A.Diffusion.Prediction
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The cutoff where the observation is large

Paper `paper/phi44eps.tex`, Step 1 of the proof of Proposition 18.1, lines 7628–7634. The function `ψ(h) = min{1, (2 - ς_{r,0}(h)/l)₊}` (`cut`) is Lipschitz for the supremum norm with the constant
`r^{(3+α)/2}/l`; its gradient vanishes where `ς ≤ l`, where `ψ` is maximal, and where `ς ≥ 2l`, where it is minimal. So `𝒬(ψu)` is bounded by e.exist.cut (`exists_cut`, `cut_energy_le`).
-/

public section

open MeasureTheory
open scoped ENNReal NNReal Matrix

namespace Phi44Eps.Proofs.BlockCostProof

variable {M : ObsModel} {r l : ℝ}

/-- The cutoff `ψ` (line 7630). -/
@[expose] noncomputable def cut (M : ObsModel) (r l : ℝ) (h : M.Fld) : ℝ := min 1 (max 0 (2 - M.size r 0 h / l))

theorem cut_nonneg (h : M.Fld) : 0 ≤ cut M r l h := le_min zero_le_one (le_max_left _ _)

theorem cut_le_one (h : M.Fld) : cut M r l h ≤ 1 := min_le_left _ _

theorem cut_eq_one (hl : 0 < l) {h : M.Fld} (hh : M.size r 0 h ≤ l) : cut M r l h = 1 := by
  have h1 : M.size r 0 h / l ≤ 1 := (div_le_one hl).2 hh
  exact min_eq_left ((by linarith : (1 : ℝ) ≤ 2 - M.size r 0 h / l).trans (le_max_right _ _))

theorem cut_eq_zero (hl : 0 < l) {h : M.Fld} (hh : 2 * l ≤ M.size r 0 h) : cut M r l h = 0 := by
  have h1 : 2 ≤ M.size r 0 h / l := (le_div_iff₀ hl).2 hh
  rw [cut, max_eq_left (by linarith), min_eq_right zero_le_one]

/-- The size is Lipschitz for the supremum norm. -/
private theorem size_sub_le (hr : 0 < r) (h h' : M.Fld) : M.size r 0 h - M.size r 0 h' ≤ r ^ ((3 + M.α) / 2) * ‖h - h'‖ := by
  have hp : 0 ≤ r ^ ((3 + M.α) / 2) := Real.rpow_nonneg hr.le _
  have hw (z : TorusSite M.N) : 1 ≤ √(Real.log (Real.exp 1 + torusNorm (z - 0) / r)) := by
    rw [← Real.sqrt_one]
    refine Real.sqrt_le_sqrt ?_
    have h1 : Real.exp 1 ≤ Real.exp 1 + torusNorm (z - 0) / r := le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hr.le)
    simpa using Real.log_le_log (Real.exp_pos 1) h1
  have key : (⨆ z : TorusSite M.N, r ^ ((3 + alphaExp M.ε) / 2) * |h z| / √(Real.log (Real.exp 1 + torusNorm (z - 0) / r))) ≤
      (⨆ z : TorusSite M.N, r ^ ((3 + alphaExp M.ε) / 2) * |h' z| / √(Real.log (Real.exp 1 + torusNorm (z - 0) / r))) + r ^ ((3 + M.α) / 2) * ‖h - h'‖ := by
    refine ciSup_le fun z => ?_
    have h1 := le_ciSup (f := fun z : TorusSite M.N => r ^ ((3 + alphaExp M.ε) / 2) * |h' z| / √(Real.log (Real.exp 1 + torusNorm (z - 0) / r))) (Set.finite_range _).bddAbove z
    have h2 : |h z| ≤ |h' z| + ‖h - h'‖ := by
      have a1 : |h z - h' z| ≤ ‖h - h'‖ := norm_le_pi_norm (h - h') z
      have a2 := abs_sub_abs_le_abs_sub (h z) (h' z)
      linarith
    have h0 : 0 < √(Real.log (Real.exp 1 + torusNorm (z - 0) / r)) := one_pos.trans_le (hw z)
    have h3 : r ^ ((3 + M.α) / 2) * ‖h - h'‖ / √(Real.log (Real.exp 1 + torusNorm (z - 0) / r)) ≤ r ^ ((3 + M.α) / 2) * ‖h - h'‖ :=
      div_le_self (mul_nonneg hp (norm_nonneg _)) (hw z)
    calc r ^ ((3 + M.α) / 2) * |h z| / √(Real.log (Real.exp 1 + torusNorm (z - 0) / r))
        ≤ r ^ ((3 + M.α) / 2) * (|h' z| + ‖h - h'‖) / √(Real.log (Real.exp 1 + torusNorm (z - 0) / r)) := by gcongr
      _ = r ^ ((3 + M.α) / 2) * |h' z| / √(Real.log (Real.exp 1 + torusNorm (z - 0) / r)) + r ^ ((3 + M.α) / 2) * ‖h - h'‖ / √(Real.log (Real.exp 1 + torusNorm (z - 0) / r)) := by ring
      _ ≤ _ := add_le_add h1 h3
  change (1 + _) - (1 + _) ≤ _
  linarith

/-- The cutoff is Lipschitz for the supremum norm. -/
theorem lipschitz_cut (hr : 0 < r) (hl : 0 < l) : LipschitzWith (r ^ ((3 + M.α) / 2) / l).toNNReal (cut M r l) := by
  have hc : 0 ≤ r ^ ((3 + M.α) / 2) / l := div_nonneg (Real.rpow_nonneg hr.le _) hl.le
  have h1 : LipschitzWith (r ^ ((3 + M.α) / 2) / l).toNNReal fun h : M.Fld => 2 - M.size r 0 h / l := by
    refine LipschitzWith.of_dist_le_mul fun h h' => ?_
    have a1 := size_sub_le hr h h'
    have a2 := size_sub_le hr h' h
    rw [norm_sub_rev] at a2
    rw [Real.coe_toNNReal _ hc, Real.dist_eq, dist_eq_norm, show 2 - M.size r 0 h / l - (2 - M.size r 0 h' / l) = (M.size r 0 h' - M.size r 0 h) / l by ring, abs_div, abs_of_pos hl, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, a2⟩) hl.le
  exact (h1.const_max 0).const_min 1

/-- The gradient of the cutoff vanishes where the size is at most `l` or at least `2l`. -/
theorem fderiv_cut_eq_zero (hl : 0 < l) {h : M.Fld} (hh : M.size r 0 h ≤ l ∨ 2 * l ≤ M.size r 0 h) : fderiv ℝ (cut M r l) h = 0 := by
  rcases hh with hh | hh
  · have h1 : IsLocalMax (cut M r l) h := Filter.Eventually.of_forall fun k => (cut_le_one k).trans_eq (cut_eq_one hl hh).symm
    exact h1.fderiv_eq_zero
  · have h1 : IsLocalMin (cut M r l) h := Filter.Eventually.of_forall fun k => (cut_eq_zero hl hh).le.trans (cut_nonneg k)
    exact h1.fderiv_eq_zero

/-- `∑ |∂ₓF| ≤ ‖∂F‖` for the norm dual to the supremum norm. -/
private theorem sum_abs_spinGradient_le {X : Type*} [Fintype X] [DecidableEq X] (F : (X → ℝ) → ℝ) (h : X → ℝ) : ∑ x, |spinGradient F h x| ≤ ‖fderiv ℝ F h‖ := by
  let s : X → ℝ := fun x => SignType.sign (spinGradient F h x)
  have hs : ‖s‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x => by
    simp only [s, Real.norm_eq_abs]
    rcases lt_trichotomy (spinGradient F h x) 0 with h1 | h1 | h1 <;> simp [h1]
  have e : fderiv ℝ F h s = ∑ x, |spinGradient F h x| := by
    have h1 : s = ∑ x, s x • (Pi.single x (1 : ℝ) : X → ℝ) := by
      funext y
      simp [Finset.sum_apply, Pi.single_apply]
    rw [h1, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, smul_eq_mul, ← sign_mul_self (spinGradient F h x)]
    rfl
  rw [← e]
  refine (le_abs_self _).trans (((fderiv ℝ F h).le_opNorm s).trans ?_)
  exact mul_le_of_le_one_right (norm_nonneg _) hs

theorem sum_abs_grad_cut_le (hr : 0 < r) (hl : 0 < l) (h : M.Fld) : ∑ x, |spinGradient (cut M r l) h x| ≤ r ^ ((3 + M.α) / 2) / l := by
  refine (sum_abs_spinGradient_le _ h).trans ((norm_fderiv_le_of_lipschitz ℝ (lipschitz_cut hr hl)).trans_eq ?_)
  exact Real.coe_toNNReal _ (div_nonneg (Real.rpow_nonneg hr.le _) hl.le)

/-! ### Forms -/

/-- `⟨V, D W⟩` is integrable for square integrable fields. -/
theorem integrable_form {X : Type*} [Fintype X] {μ : Measure (X → ℝ)} {V W : (X → ℝ) → X → ℝ} (hV : ∀ x, MemLp (fun h => V h x) 2 μ) (hW : ∀ x, MemLp (fun h => W h x) 2 μ) (D : Matrix X X ℝ) :
    Integrable (fun h => V h ⬝ᵥ (D *ᵥ W h)) μ := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => ?_
  exact (((hV x).integrable_mul (hW y)).const_mul (D x y)).congr (.of_forall fun h => by simp only [Pi.mul_apply]; ring)

theorem memLp_coord {X : Type*} [Fintype X] {μ : Measure (X → ℝ)} (V : Lp (EuclideanSpace ℝ X) 2 μ) (x : X) : MemLp (fun h => (V h).ofLp x) 2 μ := (Lp.memLp V).eval_piLp x

private theorem form_add_le {X : Type*} [Fintype X] {D : Matrix X X ℝ} (hD : D.PosSemidef) (a b : X → ℝ) : (a + b) ⬝ᵥ (D *ᵥ (a + b)) ≤ 2 * (a ⬝ᵥ (D *ᵥ a)) + 2 * (b ⬝ᵥ (D *ᵥ b)) := by
  have h1 := hD.dotProduct_mulVec_nonneg (a - b)
  rw [star_trivial] at h1
  simp only [Matrix.mulVec_sub, Matrix.mulVec_add, dotProduct_sub, dotProduct_add, sub_dotProduct, add_dotProduct] at h1 ⊢
  linarith

/-! ### The product with the cutoff -/

/-- **The energy of `ψu`**, before integration (e.exist.cut, line 7633). The number `B` bounds the form `D_{r,R}` by the square of the sum norm. -/
theorem exists_cut (hM : M.IsAdmissible) {R : ℝ} (hr : 0 < r) (hrR : r < R) (hl : 0 < l) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ w : M.Fld, w ⬝ᵥ (blockWindow M.N M.ε r R *ᵥ w) ≤ B * (∑ x, |w x|) ^ 2)
    {u : Lp ℝ 2 (blockObsLaw M.N M.ε M.g M.lam r R)} {V : Lp (EuclideanSpace ℝ (TorusSite M.N)) 2 (blockObsLaw M.N M.ε M.g M.lam r R)} (h : InFormDomain (blockObsLaw M.N M.ε M.g M.lam r R) u V) :
    ∃ (u' : Lp ℝ 2 (blockObsLaw M.N M.ε M.g M.lam r R)) (V' : Lp (EuclideanSpace ℝ (TorusSite M.N)) 2 (blockObsLaw M.N M.ε M.g M.lam r R)), InFormDomain (blockObsLaw M.N M.ε M.g M.lam r R) u' V' ∧
      (∀ᵐ k ∂blockObsLaw M.N M.ε M.g M.lam r R, u' k = cut M r l k * u k) ∧
      (∀ᵐ k ∂blockObsLaw M.N M.ε M.g M.lam r R, 2 * l ≤ M.size r 0 k → (V' k).ofLp = 0) ∧
      ∀ᵐ k ∂blockObsLaw M.N M.ε M.g M.lam r R, (V' k).ofLp ⬝ᵥ (blockWindow M.N M.ε r R *ᵥ (V' k).ofLp) ≤
        2 * {k | M.size r 0 k ≤ 2 * l}.indicator (fun k => (V k).ofLp ⬝ᵥ (blockWindow M.N M.ε r R *ᵥ (V k).ofLp)) k +
          2 * (B * (r ^ ((3 + M.α) / 2) / l) ^ 2) * {k | l < M.size r 0 k}.indicator (fun k => u k ^ 2) k := by
  obtain ⟨hD, hU, e, -⟩ := BlockDiffusion.blockEnergy_facts (N := M.N) ⟨hM.ε_nonneg, hM.ε_le⟩ hM.param hr hrR
  have hP := hU.isProbabilityMeasure
  have hLip := lipschitz_cut (M := M) hr hl
  have key := (formDomainRules (TorusSite M.N) (BlockDiffusion.blockEnergy M.N M.ε M.g M.lam r R) hU.contDiff hP)
  rw [← e] at key
  obtain ⟨u', V', h1, h2, h3⟩ := (key u V h).2.1 (cut M r l) (max 1 ((r ^ ((3 + M.α) / 2) / l).toNNReal : ℝ)) hLip.locallyLipschitz
    (fun k => by rw [abs_of_nonneg (cut_nonneg k)]; exact (cut_le_one k).trans (le_max_left _ _))
    (.of_forall fun k => (norm_fderiv_le_of_lipschitz ℝ hLip).trans (le_max_right _ _))
  have hV' : ∀ᵐ k ∂blockObsLaw M.N M.ε M.g M.lam r R, (V' k).ofLp = cut M r l k • (V k).ofLp + u k • spinGradient (cut M r l) k := by
    filter_upwards [h3] with k hk using funext hk
  have hg (k : M.Fld) (hk : M.size r 0 k ≤ l ∨ 2 * l ≤ M.size r 0 k) : spinGradient (cut M r l) k = 0 := by
    funext x
    rw [spinGradient, fderiv_cut_eq_zero hl hk]
    rfl
  refine ⟨u', V', h1, h2, ?_, ?_⟩
  · filter_upwards [hV'] with k hk hs
    rw [hk, cut_eq_zero hl hs, hg k (Or.inr hs)]
    simp
  · filter_upwards [hV'] with k hk
    have hnn (w : M.Fld) : 0 ≤ w ⬝ᵥ (blockWindow M.N M.ε r R *ᵥ w) := by simpa using hD.posSemidef.dotProduct_mulVec_nonneg w
    have a0 (c : ℝ) (w : M.Fld) : (c • w) ⬝ᵥ (blockWindow M.N M.ε r R *ᵥ (c • w)) = c ^ 2 * (w ⬝ᵥ (blockWindow M.N M.ε r R *ᵥ w)) := by
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hk]
    refine (form_add_le hD.posSemidef _ _).trans (add_le_add ?_ ?_)
    · refine mul_le_mul_of_nonneg_left ?_ two_pos.le
      rw [a0]
      by_cases hs : M.size r 0 k ≤ 2 * l
      · rw [Set.indicator_of_mem (by exact hs)]
        exact mul_le_of_le_one_left (hnn _) (pow_le_one₀ (cut_nonneg k) (cut_le_one k))
      · rw [cut_eq_zero hl (not_le.1 hs).le]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
        exact Set.indicator_nonneg (fun k _ => hnn _) k
    · rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ two_pos.le
      rw [a0]
      by_cases hs : l < M.size r 0 k
      · rw [Set.indicator_of_mem (by exact hs), mul_comm]
        refine mul_le_mul_of_nonneg_right ((hB _).trans (mul_le_mul_of_nonneg_left ?_ hB0)) (sq_nonneg _)
        exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (sum_abs_grad_cut_le hr hl k) 2
      · rw [hg k (Or.inl (not_lt.1 hs)), Set.indicator_of_notMem (by exact hs)]
        simp

/-- The square mean over the set where the size is large. -/
theorem integral_indicator_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Set Ω} (hA : MeasurableSet A) {u : Ω → ℝ} (hu : MemLp u 2 μ) (h4 : Integrable (fun k => u k ^ 4) μ) :
    ∫ k, A.indicator (fun k => u k ^ 2) k ∂μ ≤ √(μ.real A) * √(∫ k, u k ^ 4 ∂μ) := by
  have h5 : MemLp (fun k => u k ^ 2) 2 μ := (memLp_two_iff_integrable_sq (hu.aestronglyMeasurable.pow 2)).2 (h4.congr (.of_forall fun k => show u k ^ 4 = (u k ^ 2) ^ 2 by ring))
  have h6 : MemLp (A.indicator fun _ => (1 : ℝ)) 2 μ := (memLp_const 1).indicator hA
  have h7 := (le_abs_self _).trans (TwoScale.abs_integral_mul_le h6 h5)
  have e1 : (fun k => A.indicator (fun _ => (1 : ℝ)) k * u k ^ 2) = fun k => A.indicator (fun k => u k ^ 2) k := by
    funext k
    by_cases hk : k ∈ A <;> simp [hk]
  have e2 : (fun k => A.indicator (fun _ => (1 : ℝ)) k ^ 2) = A.indicator fun _ => (1 : ℝ) := by
    funext k
    by_cases hk : k ∈ A <;> simp [hk]
  have e3 : ∫ k, A.indicator (fun _ => (1 : ℝ)) k ∂μ = μ.real A := by
    rw [integral_indicator hA]
    simp
  have e4 : (fun k => (u k ^ 2) ^ 2) = fun k => u k ^ 4 := funext fun k => by ring
  rwa [e1, e2, e3, e4] at h7

/-- **The energy of `ψu`** (e.exist.cut, line 7633). -/
theorem cut_energy_le (hM : M.IsAdmissible) {R : ℝ} (hr : 0 < r) (hrR : r < R) (hl : 0 < l) {B τ : ℝ} (hB0 : 0 ≤ B) (hτ : (blockObsLaw M.N M.ε M.g M.lam r R).real {k | l < M.size r 0 k} ≤ τ)
    (hB : ∀ w : M.Fld, w ⬝ᵥ (blockWindow M.N M.ε r R *ᵥ w) ≤ B * (∑ x, |w x|) ^ 2)
    {u : Lp ℝ 2 (blockObsLaw M.N M.ε M.g M.lam r R)} {V : Lp (EuclideanSpace ℝ (TorusSite M.N)) 2 (blockObsLaw M.N M.ε M.g M.lam r R)} (h : InFormDomain (blockObsLaw M.N M.ε M.g M.lam r R) u V)
    (h4 : Integrable (fun k => u k ^ 4) (blockObsLaw M.N M.ε M.g M.lam r R)) :
    ∃ (u' : Lp ℝ 2 (blockObsLaw M.N M.ε M.g M.lam r R)) (V' : Lp (EuclideanSpace ℝ (TorusSite M.N)) 2 (blockObsLaw M.N M.ε M.g M.lam r R)), InFormDomain (blockObsLaw M.N M.ε M.g M.lam r R) u' V' ∧
      (∀ᵐ k ∂blockObsLaw M.N M.ε M.g M.lam r R, u' k = cut M r l k * u k) ∧
      (∀ᵐ k ∂blockObsLaw M.N M.ε M.g M.lam r R, 2 * l ≤ M.size r 0 k → (V' k).ofLp = 0) ∧
      ∫ k, (V' k).ofLp ⬝ᵥ (blockWindow M.N M.ε r R *ᵥ (V' k).ofLp) ∂blockObsLaw M.N M.ε M.g M.lam r R ≤
        2 * ∫ k, {k | M.size r 0 k ≤ 2 * l}.indicator (fun k => (V k).ofLp ⬝ᵥ (blockWindow M.N M.ε r R *ᵥ (V k).ofLp)) k ∂blockObsLaw M.N M.ε M.g M.lam r R +
          2 * (B * (r ^ ((3 + M.α) / 2) / l) ^ 2) * (√τ * √(∫ k, u k ^ 4 ∂blockObsLaw M.N M.ε M.g M.lam r R)) := by
  obtain ⟨-, hU, e, -⟩ := BlockDiffusion.blockEnergy_facts (N := M.N) ⟨hM.ε_nonneg, hM.ε_le⟩ hM.param hr hrR
  have hP : IsProbabilityMeasure (blockObsLaw M.N M.ε M.g M.lam r R) := e ▸ hU.isProbabilityMeasure
  obtain ⟨u', V', h1, h2, h3, h5⟩ := exists_cut hM hr hrR hl hB0 hB h
  refine ⟨u', V', h1, h2, h3, ?_⟩
  have hsz : Measurable (M.size r 0) := sizeMeasurableSites M r 0
  have m1 : MeasurableSet {k | M.size r 0 k ≤ 2 * l} := measurableSet_le hsz measurable_const
  have m2 : MeasurableSet {k | l < M.size r 0 k} := measurableSet_lt measurable_const hsz
  have hc : 0 ≤ 2 * (B * (r ^ ((3 + M.α) / 2) / l) ^ 2) := by positivity
  have i0 := integrable_form (memLp_coord V') (memLp_coord V') (blockWindow M.N M.ε r R)
  have i1 := (((integrable_form (memLp_coord V) (memLp_coord V) (blockWindow M.N M.ε r R)).indicator m1).const_mul 2)
  have i2 := (((Lp.memLp u).integrable_sq.indicator m2).const_mul (2 * (B * (r ^ ((3 + M.α) / 2) / l) ^ 2)))
  refine (integral_mono_ae i0 (i1.add i2) h5).trans ?_
  rw [integral_add' i1 i2, integral_const_mul, integral_const_mul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ((integral_indicator_sq_le m2 (Lp.memLp u) h4).trans ?_) hc)
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hτ) (Real.sqrt_nonneg _)

end Phi44Eps.Proofs.BlockCostProof
