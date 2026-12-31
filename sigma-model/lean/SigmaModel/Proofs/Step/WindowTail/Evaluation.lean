module

public import SigmaModel.Proofs.Step.Evaluation.FiniteJets
public import SigmaModel.Proofs.Tools.SpinJet.Relative
public import SigmaModel.Proofs.Tools.GramNorm.Gram

/-! LowWindowTailBound: finite-read coefficient evaluation (L2057–L2060). -/

public section

namespace SigmaModel.WindowTail

open Classical FormalBoundsEstimates StepEvaluation

variable {X X' G : Type} {n : ℕ}

private theorem exponent_le_degree (m : Monomial X X') (a : Sym2 (Leg X X')) :
    m a ≤ m.sum (fun _ k => k) := by
  by_cases ha : a ∈ m.support
  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha
  · rw [Finsupp.notMem_support_iff.mp ha]
    exact Nat.zero_le _

private theorem finite_monomials (S : Finset (Sym2 (Leg X X'))) (d : ℕ) :
    {m : Monomial X X' | m.support ⊆ S ∧ ∀ a, m a ≤ d}.Finite := by
  let T := {m : Monomial X X' | m.support ⊆ S ∧ ∀ a, m a ≤ d}
  let f (m : T) (a : S) : Fin (d + 1) :=
    ⟨m.val a, Nat.lt_succ_of_le (m.property.2 a)⟩
  have hf : Function.Injective f := by
    intro m k he
    apply Subtype.ext
    ext a
    by_cases ha : a ∈ S
    · exact congrArg Fin.val (congrFun he ⟨a, ha⟩)
    · rw [Finsupp.notMem_support_iff.mp (fun hx => ha (m.property.1 hx)),
        Finsupp.notMem_support_iff.mp (fun hx => ha (k.property.1 hx))]
  let : Finite T := Finite.of_injective f hf
  exact Set.toFinite T

/-- Only finitely many coefficients can be active at a bounded degree and finite read set. -/
theorem finite_eval {d : ℕ} {F : Gram X X'} (hF : LetterDegree d F)
    (S : Finset (Sym2 (Leg X X'))) (φ : Config G n → Leg X X' → Amb n)
    (hzero : ∀ s ∉ S, ∀ V, letterEval (φ V) s = 0) :
    ∃ A : Finset (Monomial X X'), ∀ V,
      (∀ m ∉ A, F.evalSummand (φ V) m = 0) ∧
      F.eval (φ V) = ∑ m ∈ A, F.evalSummand (φ V) m := by
  let A := (finite_monomials S d).toFinset
  have hz (V : Config G n) (m : Monomial X X') (hm : m ∉ A) :
      F.evalSummand (φ V) m = 0 := by
    by_cases hc : MvPowerSeries.coeff m F = 0
    · simp [Gram.evalSummand, hc]
    have hd : m.sum (fun _ k => k) ≤ d := le_of_not_gt fun h => hc (hF m h)
    have hs : ¬ m.support ⊆ S := by
      intro hs
      apply hm
      simp only [A, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨hs, fun a => (exponent_le_degree m a).trans hd⟩
    obtain ⟨s, hs, hnot⟩ := Finset.not_subset.mp hs
    unfold Gram.evalSummand Finsupp.prod
    rw [Finset.prod_eq_zero hs (show letterEval (φ V) s ^ m s = 0 by
      rw [hzero s hnot V, zero_pow (Finsupp.mem_support_iff.mp hs)]), mul_zero]
  refine ⟨A, fun V => ⟨hz V, ?_⟩⟩
  exact tsum_eq_sum (s := A) (hz V)

private theorem jet_power {r : ℕ} {u B : ℝ} {V : Config G n} {f : Config G n → ℝ}
    (hf : JetAt r u f V B) (k : ℕ) :
    JetAt r u (fun v => f v ^ k) V
      ((2 ^ r * (((r : ℝ) + 1) ^ r) ^ 2 * B) ^ k) := by
  induction k with
  | zero => simpa using (Tools.jetAt_const (G := G) (r := r) (u := u) (V := V) (1 : ℝ))
  | succ k ih =>
    simp only [pow_succ]
    apply Tools.jetAt_mono (Tools.jetAt_mul ih hf)
    exact le_of_eq (by ring)

private theorem jet_product {r : ℕ} {u B : ℝ} {V : Config G n}
    (f : Sym2 (Leg X X') → Config G n → ℝ) (hf : ∀ s, JetAt r u (f s) V B)
    (m : Monomial X X') (S : Finset (Sym2 (Leg X X'))) :
    JetAt r u (fun v => ∏ s ∈ S, f s v ^ m s) V
      ((2 ^ r * (((r : ℝ) + 1) ^ r) ^ 2) ^ S.card *
        (2 ^ r * (((r : ℝ) + 1) ^ r) ^ 2 * B) ^ (∑ s ∈ S, m s)) := by
  induction S using Finset.induction_on with
  | empty => simpa using (Tools.jetAt_const (G := G) (r := r) (u := u) (V := V) (1 : ℝ))
  | insert s S hs ih =>
    simp only [Finset.prod_insert hs, Finset.card_insert_of_notMem hs, Finset.sum_insert hs]
    apply Tools.jetAt_mono (Tools.jetAt_mul (jet_power (hf s) (m s)) ih)
    rw [pow_succ, pow_add]
    exact le_of_eq (by ring)

/-- At bounded degree an unweighted coefficient norm controls the spin jets. -/
theorem eval_jet {r d : ℕ} {u B N : ℝ} {V : Config G n}
    {F : Gram X X'} (hF : LetterDegree d F) (hN : F.NormLe (fun _ => 1) N)
    (S : Finset (Sym2 (Leg X X'))) (φ : Config G n → Leg X X' → Amb n)
    (hzero : ∀ s ∉ S, ∀ V', letterEval (φ V') s = 0) (hB : 1 ≤ B)
    (hφ : ∀ a, JetAt r u (fun v => φ v a) V B) :
    JetAt r u (fun v => F.eval (φ v)) V
      (N * ((2 ^ r * (((r : ℝ) + 1) ^ r) ^ 2) ^ 3 * B ^ 2) ^ d) := by
  let K := (2 : ℝ) ^ r * (((r : ℝ) + 1) ^ r) ^ 2
  have hK : 1 ≤ K := by
    dsimp [K]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) r] :
        (1 : ℝ) ≤ (r : ℝ) + 1)))
  obtain ⟨A, hA⟩ := finite_eval hF S φ hzero
  have hw (s : Sym2 (Leg X X')) : letterWeight (fun _ => 1) s = 1 := by
    induction s using Sym2.inductionOn with
    | _ a b => simp [letterWeight]
  have hc : ∑ m ∈ A, |MvPowerSeries.coeff m F| ≤ N := by
    simpa only [hw, one_pow, Finsupp.prod, Finset.prod_const_one, mul_one] using hN.2 A
  have hl (s : Sym2 (Leg X X')) :
      JetAt r u (fun v => letterEval (φ v) s) V (K * B ^ 2) := by
    induction s using Sym2.inductionOn with
    | _ a b =>
      have hh := Tools.jetAt_inner (hφ a) (hφ b)
      simpa only [letterEval, Sym2.lift_mk, K, pow_two, mul_assoc] using hh
  have h := Tools.jetAt_weighted_sum A (fun m => MvPowerSeries.coeff m F)
    (fun m v => m.prod fun s k => letterEval (φ v) s ^ k)
    (B := (K ^ 3 * B ^ 2) ^ d) (by positivity) hc (fun m hm hn => by
      have hdeg : m.sum (fun _ k => k) ≤ d := le_of_not_gt fun hd => hn (hF m hd)
      have hc : m.support.card ≤ m.sum (fun _ k => k) := by
        change _ ≤ ∑ s ∈ m.support, m s
        simpa using Finset.sum_le_sum (s := m.support) (f := fun _ => 1)
          (g := m) (fun s hs => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hs))
      apply Tools.jetAt_mono (jet_product _ hl m m.support)
      change K ^ m.support.card * (K * (K * B ^ 2)) ^ (m.sum (fun _ k => k)) ≤ _
      calc
        _ ≤ K ^ d * (K * (K * B ^ 2)) ^ d := by
          gcongr
          · exact hc.trans hdeg
          · exact one_le_mul_of_one_le_of_one_le hK
              (one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hB))
        _ = _ := by rw [← mul_pow]; congr 1; ring)
  convert h using 1
  funext v
  exact (hA v).2

end SigmaModel.WindowTail
