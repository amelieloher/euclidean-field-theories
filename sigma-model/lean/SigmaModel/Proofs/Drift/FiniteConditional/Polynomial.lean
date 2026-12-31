module

public import SigmaModel.Statements.Drift.FiniteParts
public import SigmaModel.Proofs.Drift.MapRegularity.GaussianPolynomial
public import SigmaModel.Proofs.Bg.Gauss2.Wick.Step
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # DriftFiniteConditional, L2248–2263. Polynomial paths and their time jets. -/

public section

open MeasureTheory Filter Finset MvPolynomial
open scoped Topology

namespace SigmaModel.DriftFiniteConditionalAux

noncomputable section

/-- A polynomial in finitely many real coordinates with smooth time-dependent coefficients. -/
inductive PolyPath {ι : Type} (n : ℕ) : (ℝ → (ι → ℝ) → ℝ) → Prop
  | poly (p : MvPolynomial ι ℝ) : PolyPath n (fun _ z => p.eval z)
  | scalar (a : ℝ → ℝ) (ha : ContDiffAt ℝ n a 0) : PolyPath n (fun t _ => a t)
  | add {f g} : PolyPath n f → PolyPath n g → PolyPath n (fun t z => f t z + g t z)
  | mul {f g} : PolyPath n f → PolyPath n g → PolyPath n (fun t z => f t z * g t z)

namespace PolyPath

variable {ι : Type} {n : ℕ} {f g : ℝ → (ι → ℝ) → ℝ}

theorem const (c : ℝ) : PolyPath (ι := ι) n (fun _ _ => c) :=
  scalar _ contDiffAt_const

theorem coord (i : ι) : PolyPath (ι := ι) n (fun _ z => z i) := by
  simpa only [eval_X] using (poly (n := n) (X i : MvPolynomial ι ℝ))

theorem neg (hf : PolyPath n f) : PolyPath n (fun t z => -f t z) := by
  simpa only [neg_one_mul] using (const (ι := ι) (n := n) (-1)).mul hf

theorem sub (hf : PolyPath n f) (hg : PolyPath n g) :
    PolyPath n (fun t z => f t z - g t z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem div_const (hf : PolyPath n f) (c : ℝ) : PolyPath n (fun t z => f t z / c) := by
  simpa only [div_eq_mul_inv] using hf.mul (const c⁻¹)

theorem pow (hf : PolyPath n f) (m : ℕ) : PolyPath n (fun t z => f t z ^ m) := by
  induction m with
  | zero => simpa only [pow_zero] using const (ι := ι) (n := n) 1
  | succ m ih => simpa only [pow_succ] using ih.mul hf

theorem sum {J : Type*} (s : Finset J) (f : J → ℝ → (ι → ℝ) → ℝ)
    (h : ∀ i ∈ s, PolyPath n (f i)) : PolyPath n (fun t z => ∑ i ∈ s, f i t z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using const (ι := ι) (n := n) 0
  | insert i s hi ih =>
    simpa only [sum_insert hi] using (h i (mem_insert_self ..)).add
      (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem prod {J : Type*} (s : Finset J) (f : J → ℝ → (ι → ℝ) → ℝ)
    (h : ∀ i ∈ s, PolyPath n (f i)) : PolyPath n (fun t z => ∏ i ∈ s, f i t z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty] using const (ι := ι) (n := n) 1
  | insert i s hi ih =>
    simpa only [prod_insert hi] using (h i (mem_insert_self ..)).mul
      (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem mono (hf : PolyPath n f) {m : ℕ} (hm : m ≤ n) : PolyPath m f := by
  induction hf with
  | poly p => exact poly p
  | scalar a ha => exact scalar a (ha.of_le (by exact_mod_cast hm))
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | mul _ _ h₁ h₂ => exact h₁.mul h₂

theorem polynomial (hf : PolyPath n f) (t : ℝ) :
    ∃ p : MvPolynomial ι ℝ, ∀ z, f t z = p.eval z := by
  induction hf with
  | poly p => exact ⟨p, fun _ => rfl⟩
  | scalar a _ => exact ⟨C (a t), fun _ => by simp⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨p, hp⟩ := h₁
    obtain ⟨q, hq⟩ := h₂
    exact ⟨p + q, fun z => by simp [hp, hq]⟩
  | mul _ _ h₁ h₂ =>
    obtain ⟨p, hp⟩ := h₁
    obtain ⟨q, hq⟩ := h₂
    exact ⟨p * q, fun z => by simp [hp, hq]⟩

theorem continuous [Fintype ι] (hf : PolyPath n f) (t : ℝ) : Continuous (f t) := by
  obtain ⟨p, hp⟩ := hf.polynomial t
  rw [funext hp]
  exact MvPolynomial.continuous_eval p

theorem smooth (hf : PolyPath n f) (z : ι → ℝ) :
    ContDiffAt ℝ n (fun t => f t z) 0 := by
  induction hf with
  | poly p => exact contDiffAt_const
  | scalar a ha => exact ha
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | mul _ _ h₁ h₂ => exact h₁.mul h₂

theorem derivative {n : ℕ} (hf : PolyPath (n + 1) f) :
    ∃ g : ℝ → (ι → ℝ) → ℝ, PolyPath n g ∧
      ∀ᶠ t in 𝓝 0, ∀ z, HasDerivAt (fun s => f s z) (g t z) t := by
  induction hf with
  | poly p =>
    exact ⟨fun _ _ => 0, const 0, Eventually.of_forall fun t z => hasDerivAt_const t _⟩
  | scalar a ha =>
    refine ⟨fun t _ => deriv a t,
      scalar _ (ha.derivWithin (by exact_mod_cast (le_rfl : n + 1 ≤ n + 1))), ?_⟩
    obtain ⟨s, hs, hsmooth⟩ := ha.contDiffOn (n := n + 1) le_rfl (by simp)
    obtain ⟨u, hus, hu, h0⟩ := mem_nhds_iff.mp hs
    filter_upwards [hu.mem_nhds h0] with t ht
    intro z
    exact ((hsmooth.contDiffAt (Filter.mem_of_superset (hu.mem_nhds ht) hus)).differentiableAt
      (by simp)).hasDerivAt
  | add _ _ h₁ h₂ =>
    obtain ⟨a, ha, hda⟩ := h₁
    obtain ⟨b, hb, hdb⟩ := h₂
    refine ⟨_, ha.add hb, ?_⟩
    filter_upwards [hda, hdb] with t ht ht'
    exact fun z => (ht z).add (ht' z)
  | mul hf hg h₁ h₂ =>
    obtain ⟨a, ha, hda⟩ := h₁
    obtain ⟨b, hb, hdb⟩ := h₂
    refine ⟨_, (ha.mul (hg.mono (Nat.le_succ _))).add
      ((hf.mono (Nat.le_succ _)).mul hb), ?_⟩
    filter_upwards [hda, hdb] with t ht ht'
    exact fun z => (ht z).mul (ht' z)

/-- A polynomial with fixed coefficients grows at most polynomially in the supremum norm. -/
theorem polynomial_bound [Fintype ι] (p : MvPolynomial ι ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ z, |p.eval z| ≤ C * (1 + ‖z‖) ^ k := by
  classical
  refine ⟨∑ a ∈ p.support, |p.coeff a|, sum_nonneg fun _ _ => abs_nonneg _, p.totalDegree, ?_⟩
  intro z
  conv_lhs => rw [p.as_sum]
  rw [map_sum, sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun a ha => ?_)
  rw [eval_monomial, abs_mul, Finsupp.prod, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left (?_ : _ ≤ (1 + ‖z‖) ^ p.totalDegree) (abs_nonneg _)
  simp only [abs_pow]
  calc
    _ ≤ ∏ i ∈ a.support, (1 + ‖z‖) ^ a i := by
      refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
      rw [← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm z i).trans (by linarith)) _
    _ = (1 + ‖z‖) ^ a.degree := (prod_pow_eq_pow_sum ..)
    _ ≤ _ := pow_le_pow_right₀ (by linarith [norm_nonneg z]) (le_totalDegree ha)

theorem bound [Fintype ι] (hf : PolyPath n f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ,
      ∀ᶠ t in 𝓝 0, ∀ z, |f t z| ≤ C * (1 + ‖z‖) ^ k := by
  induction hf with
  | poly p =>
    obtain ⟨C, hC, k, hb⟩ := polynomial_bound p
    exact ⟨C, hC, k, Eventually.of_forall fun _ => hb⟩
  | scalar a ha =>
    refine ⟨|a 0| + 1, by positivity, 0, ?_⟩
    have hc := ha.continuousAt.norm.eventually_le_const (show ‖a 0‖ < |a 0| + 1 by
      rw [Real.norm_eq_abs]; linarith)
    filter_upwards [hc] with t ht
    simpa only [pow_zero, mul_one, Real.norm_eq_abs] using fun (_ : ι → ℝ) => ht
  | add _ _ h₁ h₂ =>
    obtain ⟨A, hA, k, hk⟩ := h₁
    obtain ⟨B, hB, l, hl⟩ := h₂
    refine ⟨A + B, add_nonneg hA hB, max k l, ?_⟩
    filter_upwards [hk, hl] with t ht ht'
    intro z
    refine (abs_add_le ..).trans ((add_le_add (ht z) (ht' z)).trans ?_)
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith [norm_nonneg z]) (le_max_left _ _)) hA)
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith [norm_nonneg z]) (le_max_right _ _)) hB)
  | mul _ _ h₁ h₂ =>
    obtain ⟨A, hA, k, hk⟩ := h₁
    obtain ⟨B, hB, l, hl⟩ := h₂
    refine ⟨A * B, mul_nonneg hA hB, k + l, ?_⟩
    filter_upwards [hk, hl] with t ht ht'
    intro z
    rw [abs_mul, pow_add]
    exact (mul_le_mul (ht z) (ht' z) (abs_nonneg _) (by positivity)).trans_eq (by ring)

end PolyPath

end

end SigmaModel.DriftFiniteConditionalAux
