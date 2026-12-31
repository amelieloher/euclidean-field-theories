module

public import SigmaModel.Proofs.Step.Evaluation.FiniteJets
public import SigmaModel.Proofs.Step.Evaluation.WickDegree
public import SigmaModel.Proofs.Tools.SpinJet.Bilinear
public import SigmaModel.Proofs.Tools.GramNorm.Gram

/-! Finite-support evaluation with quantitative jet bounds for LowKernelConnected (L2050–L2060). -/

public section

namespace SigmaModel.LowKernelEstimates

open Classical Tools StepEvaluation

/-- A finite set of letters admits only finitely many monomials of bounded degree. -/
theorem finite_monomials {α : Type} (S : Finset α) (d : ℕ) :
    {m : α →₀ ℕ | m.support ⊆ S ∧ ∀ a, m a ≤ d}.Finite := by
  let T := {m : α →₀ ℕ | m.support ⊆ S ∧ ∀ a, m a ≤ d}
  let f (m : T) (a : S) : Fin (d + 1) := ⟨m.val a, Nat.lt_succ_of_le (m.property.2 a)⟩
  have hf : Function.Injective f := by
    intro m m' he
    apply Subtype.ext
    ext a
    by_cases ha : a ∈ S
    · exact congrArg Fin.val (congrFun he ⟨a, ha⟩)
    · rw [Finsupp.notMem_support_iff.mp fun h => ha (m.property.1 h),
        Finsupp.notMem_support_iff.mp fun h => ha (m'.property.1 h)]
  let : Finite T := Finite.of_injective f hf
  exact Set.toFinite T

private theorem exponent_le_sum {α : Type} (m : α →₀ ℕ) (a : α) :
    m a ≤ m.sum (fun _ k => k) := by
  by_cases ha : a ∈ m.support
  · exact Finset.single_le_sum (fun b _ => Nat.zero_le (m b)) ha
  · rw [Finsupp.notMem_support_iff.mp ha]
    exact Nat.zero_le _

private theorem eval_finite {X X' : Type} {n d : ℕ} {F : Gram X X'}
    (hF : LetterDegree d F) (S : Finset (Sym2 (Leg X X')))
    (φ : Leg X X' → Amb n) (hz : ∀ s ∉ S, letterEval φ s = 0) :
    F.eval φ = ∑ m ∈ (finite_monomials S d).toFinset, F.evalSummand φ m := by
  unfold Gram.eval
  apply tsum_eq_sum
  intro m hm
  by_cases hc : MvPowerSeries.coeff m F = 0
  · simp [hc]
  have hd : m.sum (fun _ k => k) ≤ d := le_of_not_gt fun h => hc (hF m h)
  have hsup : ¬ m.support ⊆ S := fun h => hm (by
    simpa using And.intro h (fun a => (exponent_le_sum m a).trans hd))
  obtain ⟨a, ha, ha'⟩ := Finset.not_subset.mp hsup
  have hprod : m.prod (fun s k => letterEval φ s ^ k) = 0 := by
    unfold Finsupp.prod
    apply Finset.prod_eq_zero ha
    change letterEval φ a ^ m a = 0
    rw [hz a ha', zero_pow (Finsupp.mem_support_iff.mp ha)]
  rw [hprod, mul_zero]

/-- A common finite alphabet and bounded degree make evaluation linear. -/
theorem eval_sub {X X' : Type} {n d : ℕ} {F H : Gram X X'}
    (hF : LetterDegree d F) (hH : LetterDegree d H) (S : Finset (Sym2 (Leg X X')))
    (φ : Leg X X' → Amb n) (hz : ∀ s ∉ S, letterEval φ s = 0) :
    (F - H).eval φ = F.eval φ - H.eval φ := by
  rw [eval_finite (hF.sub hH) S φ hz, eval_finite hF S φ hz, eval_finite hH S φ hz,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m _ => by simp [Gram.evalSummand, sub_mul]

private theorem jet_pow {G : Type} {n r : ℕ} {u R B : ℝ} {V : Config G n}
    {f : Config G n → ℝ} (h : JetAt r u f V B) (hR : 1 ≤ R)
    (hBR : 2 ^ r * (((r : ℝ) + 1) ^ r) ^ 2 * B ≤ R) (k : ℕ) :
    JetAt r u (fun v => f v ^ k) V (R ^ k) := by
  induction k with
  | zero => simpa using jetAt_const (G := G) (r := r) (u := u) (V := V) (1 : ℝ)
  | succ k ih =>
    simp only [pow_succ]
    apply jetAt_mono (jetAt_mul ih h)
    rw [show 2 ^ r * (((r : ℝ) + 1) ^ r) ^ 2 * R^k * B =
      R^k * (2 ^ r * (((r : ℝ) + 1) ^ r) ^ 2 * B) by ring]
    exact mul_le_mul_of_nonneg_left hBR (pow_nonneg (zero_le_one.trans hR) _)

private theorem jet_monomial {G α : Type} {n r : ℕ} {u R B : ℝ} {V : Config G n}
    (f : α → Config G n → ℝ) (h : ∀ a, JetAt r u (f a) V B)
    (hR : 1 ≤ R) (hC : 2 ^ r * (((r : ℝ) + 1) ^ r) ^ 2 ≤ R)
    (hBR : 2 ^ r * (((r : ℝ) + 1) ^ r) ^ 2 * B ≤ R) (m : α →₀ ℕ) :
    JetAt r u (fun v => m.prod (fun a k => f a v ^ k)) V (R ^ (2 * m.sum (fun _ k => k))) := by
  let c (S : Finset α) := ∑ a ∈ S, (m a + 1)
  have hS (S : Finset α) :
      JetAt r u (fun v => ∏ a ∈ S, f a v ^ m a) V (R ^ c S) := by
    induction S using Finset.induction_on with
    | empty => simpa [c] using jetAt_const (G := G) (r := r) (u := u) (V := V) (1 : ℝ)
    | @insert a S ha ih =>
      simp only [Finset.prod_insert ha, c, Finset.sum_insert ha] at ih ⊢
      refine jetAt_mono (jetAt_mul (jet_pow (h a) hR hBR (m a)) ih) ?_
      rw [pow_add, pow_add, pow_one]
      calc
        _ ≤ R * R ^ m a * R ^ (∑ a ∈ S, (m a + 1)) := by
          gcongr
        _ = _ := by ring
  apply jetAt_mono (hS m.support)
  apply pow_le_pow_right₀ hR
  unfold c Finsupp.sum
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a ha => by
    change m a + 1 ≤ 2 * m a
    have := Finsupp.mem_support_iff.mp ha
    omega

/-- A bounded-degree Gram series on finitely many active letters has a jet budget
linear in its absolute coefficient norm. -/
theorem eval_jet {G X X' : Type} {n r d : ℕ} {u R B N : ℝ} {V : Config G n}
    (F : Gram X X') (hF : LetterDegree d F) (hN : F.NormLe (fun _ => 1) N)
    (φ : Config G n → Leg X X' → Amb n) (S : Finset (Sym2 (Leg X X')))
    (hz : ∀ s ∉ S, ∀ v, letterEval (φ v) s = 0)
    (h : ∀ s, JetAt r u (fun v => letterEval (φ v) s) V B) (hR : 1 ≤ R)
    (hC : 2 ^ r * (((r : ℝ) + 1) ^ r) ^ 2 ≤ R)
    (hBR : 2 ^ r * (((r : ℝ) + 1) ^ r) ^ 2 * B ≤ R) :
    JetAt r u (fun v => F.eval (φ v)) V (N * R ^ (2 * d)) := by
  let T := (finite_monomials S d).toFinset
  have hsum : (fun v => F.eval (φ v)) = fun v =>
      ∑ m ∈ T, MvPowerSeries.coeff m F • m.prod (fun s k => letterEval (φ v) s ^ k) := by
    funext v
    simpa [T, Gram.evalSummand, smul_eq_mul] using eval_finite hF S (φ v) (fun s hs => hz s hs v)
  have hnorm : ∑ m ∈ T, |MvPowerSeries.coeff m F| ≤ N := by
    have hweight (s : Sym2 (Leg X X')) : letterWeight (fun _ => 1) s = 1 := by
      induction s using Sym2.inductionOn
      simp [letterWeight]
    simpa [hweight, Finsupp.prod, one_pow] using hN.2 T
  rw [hsum]
  apply jetAt_weighted_sum T _ _ (by positivity) hnorm
  intro m hm hc
  have hd : m.sum (fun _ k => k) ≤ d := le_of_not_gt fun h => hc (hF m h)
  exact jetAt_mono (jet_monomial (fun s v => letterEval (φ v) s) h hR hC hBR m)
    (pow_le_pow_right₀ hR (Nat.mul_le_mul_left _ hd))

end SigmaModel.LowKernelEstimates
