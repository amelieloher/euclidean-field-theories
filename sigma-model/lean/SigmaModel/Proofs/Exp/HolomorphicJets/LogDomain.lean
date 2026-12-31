module

public import SigmaModel.Proofs.Exp.LogTuples.Proof
public import SigmaModel.Statements.Exp.AssemblyWeights

/-! Uniform absolute jet budgets for the selected logarithm (L1729–L1739, L7030). -/

public section

namespace SigmaModel.HolomorphicJets

open Bg.Polymer
open scoped Classical

/-- The local geometry, smoothness and absolute jet budget at one regular step. -/
structure TupleDomain {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G') (r : ℕ) : Prop where
  positive : 0 < X.u'
  localWeights : X.selections.IsLocal X.T' X.u'
  bounds : ∃ Q m a, X.selections.HasBounds X.T' X.u' r X.M' Q X.big m a
  envelope : ∃ N : G' → Tuple (Finset (StepLabel G G')) → ℝ,
    (∀ o c, 0 ≤ N o c) ∧
    (∀ o (Y : Finset (Tuple (Finset (StepLabel G G')))), ∑ c ∈ Y, N o c ≤ 1) ∧
    (∀ sel o P E c,
      X.T'.JetLe r X.u' o E (X.selections.smoothSummand X.T' sel o P E c) (N o c))

private theorem tuple_envelope {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G') {r m D : ℕ}
    {K C C' : ℝ} {N : ℕ} {s δ : ℝ} {a : StepLabel G G' → ℝ}
    (hK : 1 ≤ K) (hCC' : C ≤ C') (hmD : m ≤ D) (hND : N + 1 ≤ D)
    (hLg : X.toStepData.IsLarge (2 * D) (max 1 (4 * C' * K ^ 2)))
    (hLocal : X.selections.IsLocal X.T' X.u')
    (ha : X.selections.HasBounds X.T' X.u' r X.M' K X.big m a)
    (hb : X.HasSiteBounds m 11 K s δ a)
    (hLog : ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (G' Λ : Type)
      [AddCommGroup G'] [Countable Λ] (S : Selections 𝕜 n G' Λ)
      (T' : Periods G') (u' : ℝ) (M' : ℕ) (Q X ε : ℝ) (a t : Λ → ℝ),
      S.IsLocal T' u' → 0 < u' → 1 ≤ M' → (M' : ℝ) ≤ X → 1 ≤ Q →
      S.HasBounds T' u' r M' Q X m a → (∀ l, 1 ≤ t l) →
      SiteLe T' M' s S.supp (fun l => t l * a l) ε → 0 ≤ ε →
      C * Q * X ^ N * ε ≤ 1 →
      ∃ W : G' → Tuple (Finset Λ) → ℝ,
        (∀ o c, 0 ≤ W o c) ∧
        (∀ sel o P E c, T'.JetLe r u' o E (S.smoothSummand T' sel o P E c) (W o c)) ∧
        (∀ o (Y : Finset (Tuple (Finset Λ))),
          ∑ c ∈ Y, Real.exp (0 * T'.load M' (S.tupleSupp c)) *
            2 ^ (c.1 + 1) * W o c ≤ C * Q * X ^ N * ε) ∧
        (∀ sel o P E V, (∀ f ∈ E, ‖T'.diff V f‖ < 4 * u') →
          Summable fun c => ‖S.smoothSummand T' sel o P E c V‖) ∧
        ∀ sel o P E V, (∀ f ∈ E, ‖T'.diff V f‖ < 4 * u') →
          ∀ j ≤ r, ∀ A : Fin j → G' → Skew n,
            Summable fun c => ‖iteratedFDeriv ℝ j
              (fun v : Fin j → ℝ => S.smoothSummand T' sel o P E c (rotateSpins A v V))
              0 (fun i => Pi.single i 1)‖) :
    TupleDomain X r := by
  have hX := hLg.normal.big
  have hb1 := hLg.normal.strength
  have he : 0 < X.eps := by unfold StepData.eps; positivity
  have he1 : X.eps ≤ 1 := by
    unfold StepData.eps
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hb1)
  have hy2 : X.eps * X.big ^ (2 * D) ≤ 1 := by
    refine le_trans ?_ hLg.small
    rw [mul_assoc, mul_comm X.eps]
    exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  have hy1 : X.eps * X.big ^ D ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by omega)) he.le).trans hy2
  have hy0 : 0 < X.eps * X.big ^ D := by positivity
  have hsite := siteLe_expMult hb hK hX he hmD hy1
  have hsmall : C * K * X.big ^ N * (4 * K / X.big ^ D) ≤ 1 := by
    have h1 : 4 * C * K ^ 2 ≤ X.big := by
      have h3 := (le_max_right 1 (4 * C' * K ^ 2)).trans hLg.range.1
      have h4 : 4 * C * K ^ 2 ≤ 4 * C' * K ^ 2 := by gcongr
      unfold StepData.big
      linarith [hLg.one_le_p]
    rw [mul_div_assoc', div_le_one (by positivity)]
    calc
      C * K * X.big ^ N * (4 * K) = X.big ^ N * (4 * C * K ^ 2) := by ring
      _ ≤ X.big ^ N * X.big := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = X.big ^ (N + 1) := (pow_succ _ _).symm
      _ ≤ X.big ^ D := pow_le_pow_right₀ hX hND
  have hu : 0 < X.u' := hLg.ratioU.1.trans_le hLg.ratioU.2.1
  have hM1 : 1 ≤ X.M' := by
    have h := (le_max_left 1 (4 * C' * K ^ 2)).trans hLg.range.2
    exact_mod_cast h
  have hMX : (X.M' : ℝ) ≤ X.big := by
    have h3 : (X.M' : ℝ) ≤ X.M := by exact_mod_cast hLg.ratioM.1
    unfold StepData.big
    linarith [hLg.one_le_p]
  let : Countable G := X.T.countable
  let : Countable G' := X.T'.countable
  let t : StepLabel G G' → ℝ := expMult (X.eps * X.big ^ D) X.eps X.p
  obtain ⟨W, hW, hj, hsum, _, _⟩ := hLog 𝕜 n G' (StepLabel G G') X.selections X.T'
    X.u' X.M' K X.big (4 * K / X.big ^ D) a t hLocal hu hM1 hMX hK ha
    (one_le_expMult hy0 hy1 he he1) hsite (by positivity) hsmall
  refine ⟨hu, hLocal, ⟨K,m,a,ha⟩, W, hW, ?_, hj⟩
  intro o Y
  refine (Finset.sum_le_sum fun c _ => ?_).trans ((hsum o Y).trans hsmall)
  apply le_mul_of_one_le_left (hW o c)
  simp only [zero_mul, Real.exp_zero, one_mul]
  exact one_le_pow₀ (by norm_num)

theorem tupleDomain_uniform (hL : SelectionsLocal.Stmt) (hB : SelectionBound.Stmt)
    (hS : LargeStep.Stmt) (n : ℕ) (Cl : StepClass) (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    ForDiskSteps n Cl fun _ _ r _ _ X => TupleDomain X r := by
  classical
  obtain ⟨s, hs, hLog⟩ := LogTupleBounds.proof 0 le_rfl
  choose C N hC hLog using hLog
  let C' (m : ℕ) := ∑ r ∈ Finset.range 9, C r m
  let N' (m : ℕ) := ∑ r ∈ Finset.range 9, N r m
  have hC' (r m : ℕ) (hr : r ≤ 8) : C r m ≤ C' m :=
    Finset.single_le_sum (f := fun i => C i m) (fun i _ => zero_le_one.trans (hC i m))
      (Finset.mem_range.mpr (by omega))
  have hN' (r m : ℕ) (hr : r ≤ 8) : N r m ≤ N' m :=
    Finset.single_le_sum (f := fun i => N i m) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  let D (m : ℕ) := m + N' m + 1
  have hRaw := (hB n Cl s hn hCl hs).atAccuracy 11
  have hReady : ForDiskSteps n Cl fun _ _ r _ _ X =>
      X.selections.IsLocal X.T' X.u' → TupleDomain X r := by
    refine hRaw.step hS hn (fun m => 2 * D m) (fun _ => 0)
      (fun m K => 4 * C' m * K ^ 2) (fun _ K => K) (fun _ _ h => h) ?_
    intro m K X₀ hK hLg hRaw 𝕜 _ G G' _ _ X r δ κ hX hR hLocal
    subst hX
    obtain ⟨a,ha,hsite⟩ := hRaw 𝕜 G G' X r δ κ rfl hR
    have hr := hR.order
    exact tuple_envelope X hK (hC' r m hr) (by dsimp [D]; omega)
      (by dsimp [D]; have := hN' r m hr; omega) hLg hLocal ha hsite (hLog r m)
  have hBoth := ForDiskSteps.and (by omega : 2 ≤ n) (hL n Cl hn hCl) hReady
    (by intro 𝕜 _ G G' _ _ X m m' K K' r δ κ _ _ _ _ _ h; exact h)
    (by intro 𝕜 _ G G' _ _ X m m' K K' r δ κ _ _ _ _ _ h; exact h)
  exact Uniformly.mono (by omega) hBoth fun _ _ _ _ _ h 𝕜 _ G G' _ _ X r δ κ hX hR =>
    (h 𝕜 G G' X r δ κ hX hR).2 (h 𝕜 G G' X r δ κ hX hR).1

end SigmaModel.HolomorphicJets
