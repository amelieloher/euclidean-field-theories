module

public import SigmaModel.Statements.Exp.Assembly
public import SigmaModel.Statements.Exp.Local
public import SigmaModel.Statements.Exp.Terms
public import SigmaModel.Statements.Exp.Weights

/-!
# Assembly of Lemma l.exp.weights (paper, L1539-L1676)

`selectionBound`: `SelectionBound` follows from the bounds of the exponents
(`Statements/Exp/Terms.lean`) and from `SelectionIntegral`. The proof distributes the powers `r + 1`
of each kind over the orders two, four and at least six (L1660-L1666), and absorbs powers of `X_*`
in the exceptional bounds.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel

/-! ### Conjunctions of bounds for steps -/

/-- A property of steps is monotone in the power and in the constant, on regular steps. -/
def IsMonotoneForDiskSteps (n : ℕ) (Q : ∀ {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G]
    [AddCommGroup G'], ℕ → ℝ → ℕ → ℝ → ℝ → StepOn 𝕜 n G G' → Prop) : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (G G' : Type) [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
    (m m' : ℕ) (K K' : ℝ) (r : ℕ) (δ κ : ℝ), X.IsNormal → X.IsRegular r K δ κ true →
      m ≤ m' → 1 ≤ K → K ≤ K' → Q m K r δ κ X → Q m' K' r δ κ X

theorem ForStepsFrom.and {L₀ n : ℕ} {Cl : StepClass}
    {Q Q' : ∀ {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G'],
      ℕ → ℝ → ℕ → ℝ → ℝ → StepOn 𝕜 n G G' → Prop} (hn : 2 ≤ n)
    (hL₀ : 1 ≤ L₀) (h : ForStepsFrom L₀ n Cl Q)
    (h' : ForStepsFrom L₀ n Cl Q') (hQ : IsMonotoneForDiskSteps n Q)
    (hQ' : IsMonotoneForDiskSteps n Q') :
    ForStepsFrom L₀ n Cl fun m K r δ κ X => Q m K r δ κ X ∧ Q' m K r δ κ X := by
  refine (UniformlyFrom.and hn hL₀ h h' ?_ ?_).mono hn hL₀ ?_
  · intro m m' K K' X₀ hN hm h1 hK h 𝕜 _ G G' _ _ X r δ κ hX hR
    subst hX
    exact hQ 𝕜 G G' X m m' K K' r δ κ hN (hR.mono hK) hm h1 hK (h 𝕜 G G' X r δ κ rfl (hR.mono hK))
  · intro m m' K K' X₀ hN hm h1 hK h 𝕜 _ G G' _ _ X r δ κ hX hR
    subst hX
    exact hQ' 𝕜 G G' X m m' K K' r δ κ hN (hR.mono hK) hm h1 hK (h 𝕜 G G' X r δ κ rfl (hR.mono hK))
  · rintro m K X₀ _ _ ⟨h, h'⟩ 𝕜 _ G G' _ _ X r δ κ hX hR
    exact ⟨h 𝕜 G G' X r δ κ hX hR, h' 𝕜 G G' X r δ κ hX hR⟩

theorem ForDiskSteps.and {n : ℕ} {Cl : StepClass}
    {Q Q' : ∀ {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G'],
      ℕ → ℝ → ℕ → ℝ → ℝ → StepOn 𝕜 n G G' → Prop} (hn : 2 ≤ n) (h : ForDiskSteps n Cl Q)
    (h' : ForDiskSteps n Cl Q') (hQ : IsMonotoneForDiskSteps n Q)
    (hQ' : IsMonotoneForDiskSteps n Q') :
    ForDiskSteps n Cl fun m K r δ κ X => Q m K r δ κ X ∧ Q' m K r δ κ X := by
  obtain ⟨L₀, h⟩ := Uniformly.exists_from h
  obtain ⟨L₁, h'⟩ := Uniformly.exists_from h'
  let L := max (max L₀ L₁) 1
  have hL₀ : L₀ ≤ L := (le_max_left L₀ L₁).trans (le_max_left _ _)
  have hL₁ : L₁ ≤ L := (le_max_right L₀ L₁).trans (le_max_left _ _)
  exact (ForStepsFrom.and hn (le_max_right _ _) (h.raise hL₀) (h'.raise hL₁) hQ hQ').toUniformly

theorem IsMonotoneForDiskSteps.and {n : ℕ}
    {Q Q' : ∀ {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G'],
      ℕ → ℝ → ℕ → ℝ → ℝ → StepOn 𝕜 n G G' → Prop} (hQ : IsMonotoneForDiskSteps n Q)
    (hQ' : IsMonotoneForDiskSteps n Q') :
    IsMonotoneForDiskSteps n fun m K r δ κ X => Q m K r δ κ X ∧ Q' m K r δ κ X :=
  fun 𝕜 _ G G' _ _ X m m' K K' r δ κ hN hR hm h1 hK h =>
    ⟨hQ 𝕜 G G' X m m' K K' r δ κ hN hR hm h1 hK h.1,
      hQ' 𝕜 G G' X m m' K K' r δ κ hN hR hm h1 hK h.2⟩

/-! ### Site norms of the powers of one kind -/

section Sites

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' Λ : Type} [AddCommGroup G] [AddCommGroup G']

theorem StepOn.KindLe.mono {X : StepOn 𝕜 n G G'} {r : ℕ} {κ : TermKind} {t ρ ρ' : ℝ}
    (h : X.KindLe r κ t ρ) (hρ : ρ ≤ ρ') : X.KindLe r κ t ρ' := by
  obtain ⟨w, h1, h2⟩ := h
  exact ⟨w, h1, fun y Y hY => (h2 y Y hY).trans hρ⟩

theorem SiteLe.sum {ι : Type} {T' : Periods G'} {M' : ℕ} {s : ℝ} {supp : Λ → Finset G'}
    (I : Finset ι) {a : ι → Λ → ℝ} {N : ι → ℝ} (h : ∀ i ∈ I, SiteLe T' M' s supp (a i) (N i)) :
    SiteLe T' M' s supp (fun l => ∑ i ∈ I, a i l) (∑ i ∈ I, N i) := by
  intro y Y hY
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i hi => h i hi y Y hY

/-- One value is at most the site norm, for nonempty supports. -/
theorem SiteLe.apply_le {T' : Periods G'} {M' : ℕ} {s ρ : ℝ} {supp : Λ → Finset G'} {a : Λ → ℝ}
    (h : SiteLe T' M' s supp a ρ) (hs : 0 ≤ s) (ha : ∀ l, 0 ≤ a l) (l : Λ)
    (hl : (supp l).Nonempty) : a l ≤ ρ := by
  obtain ⟨y, hy⟩ := hl
  have h1 := h y {l} (by simpa using hy)
  rw [Finset.sum_singleton] at h1
  exact (le_mul_of_one_le_left (ha l) (Real.one_le_exp (by positivity))).trans h1

open Classical in
/-- The site norm of the bounds `K w^{r+1}` of one kind and one power. -/
theorem siteLe_term {X : StepOn 𝕜 n G G'} {κ : TermKind} {t ρ K p : ℝ}
    {w : TermKind → G' → Finset G' → ℝ} {N : Finset G → Finset (EdgeOf G) → ℝ}
    (h : SiteLe X.T' X.M' t (fun p : G' × Finset G' => X.supp (.term κ p.1 p.2 0))
      (fun p => w κ p.1 p.2) ρ) (ht : 0 ≤ t) (hw : ∀ o P, 0 ≤ w κ o P) (hK : 0 ≤ K) (r : Fin 3) :
    SiteLe X.T' X.M' t X.supp
      (fun l => if ∃ o P, l = .term κ o P r then labelBound K p w N l else 0)
      (K * ρ ^ ((r : ℕ) + 1)) := by
  intro y Y hY
  let f : G' × Finset G' → StepLabel G G' := fun q => .term κ q.1 q.2 r
  have hf : Function.Injective f := by
    rintro ⟨o, P⟩ ⟨o', P'⟩ h
    simpa [f] using h
  let Y' : Finset (G' × Finset G') := Y.preimage f hf.injOn
  let g : G' × Finset G' → ℝ := fun q =>
    Real.exp (t * X.T'.load X.M' (X.supp (.term κ q.1 q.2 0))) * w κ q.1 q.2
  have hg : ∀ q, 0 ≤ g q := fun q => mul_nonneg (Real.exp_nonneg _) (hw _ _)
  have hsum : ∑ q ∈ Y', g q ≤ ρ := h y Y' fun q hq => by
    have h1 : f q ∈ Y := Finset.mem_preimage.1 hq
    exact hY (f q) h1
  have hsub : Y'.image f ⊆ Y := by
    intro l hl
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hl
    exact Finset.mem_preimage.1 hq
  rw [← Finset.sum_subset hsub, Finset.sum_image hf.injOn]
  · have hρ : 0 ≤ ρ := (Finset.sum_nonneg fun q _ => hg q).trans hsum
    calc _ ≤ ∑ q ∈ Y', K * ρ ^ (r : ℕ) * g q := by
          refine Finset.sum_le_sum fun q hq => ?_
          have h1 : (∃ o P, f q = StepLabel.term κ o P r) := ⟨q.1, q.2, rfl⟩
          beta_reduce
          rw [ite_eq_left h1]
          have h2 : g q ≤ ρ := (Finset.single_le_sum (fun q _ => hg q) hq).trans hsum
          have h3 : w κ q.1 q.2 ≤ g q :=
            le_mul_of_one_le_left (hw _ _) (Real.one_le_exp (by positivity))
          have h4 : w κ q.1 q.2 ^ (r : ℕ) ≤ ρ ^ (r : ℕ) :=
            pow_le_pow_left₀ (hw _ _) (h3.trans h2) _
          change Real.exp (t * X.T'.load X.M' (X.supp (.term κ q.1 q.2 0))) *
            (K * w κ q.1 q.2 ^ ((r : ℕ) + 1)) ≤ _
          calc _ = K * w κ q.1 q.2 ^ (r : ℕ) * g q := by simp only [g, pow_succ]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hK) (hg q)
      _ = K * ρ ^ (r : ℕ) * ∑ q ∈ Y', g q := (Finset.mul_sum _ _ _).symm
      _ ≤ K * ρ ^ (r : ℕ) * ρ := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by rw [pow_succ]; ring
  · intro l hl hl'
    beta_reduce
    rw [ite_eq_right, mul_zero]
    rintro ⟨o, P, rfl⟩
    exact hl' (Finset.mem_image.2 ⟨(o, P), Finset.mem_preimage.2 hl, rfl⟩)

open Classical in
/-- The site norm of the bounds of the old labels. -/
theorem siteLe_old {X : StepOn 𝕜 n G G'} {t ρ K p : ℝ} {w : TermKind → G' → Finset G' → ℝ}
    {N : Finset G → Finset (EdgeOf G) → ℝ}
    (h : SiteLe X.T' X.M' t (fun α : Finset G × Finset (EdgeOf G) => X.supp (.old α.1 α.2))
      (fun α => N α.1 α.2) ρ) (hK : 0 ≤ K) :
    SiteLe X.T' X.M' t X.supp
      (fun l => if ∃ P J, l = .old P J then labelBound K p w N l else 0) (K * ρ) := by
  intro y Y hY
  let f : Finset G × Finset (EdgeOf G) → StepLabel G G' := fun q => .old q.1 q.2
  have hf : Function.Injective f := by
    rintro ⟨o, P⟩ ⟨o', P'⟩ h
    simpa [f] using h
  let Y' : Finset (Finset G × Finset (EdgeOf G)) := Y.preimage f hf.injOn
  have hsum := h y Y' fun q hq => hY (f q) (Finset.mem_preimage.1 hq)
  have hsub : Y'.image f ⊆ Y := by
    intro l hl
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hl
    exact Finset.mem_preimage.1 hq
  rw [← Finset.sum_subset hsub, Finset.sum_image hf.injOn]
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hsum hK)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have h1 : (∃ P J, f q = StepLabel.old P J) := ⟨q.1, q.2, rfl⟩
    beta_reduce
    rw [ite_eq_left h1]
    simp only [f, labelBound]
    ring
  · intro l hl hl'
    beta_reduce
    rw [ite_eq_right, mul_zero]
    rintro ⟨o, P, rfl⟩
    exact hl' (Finset.mem_image.2 ⟨(o, P), Finset.mem_preimage.2 hl, rfl⟩)

open Classical in
/-- The site norm of the labels with one position. -/
theorem siteLe_single {X : StepOn 𝕜 n G G'} {t K q : ℝ} {m : ℕ} (ht : 0 ≤ t) (hq : 0 ≤ q)
    (h : ∀ l : StepLabel G G', l.IsSingle →
      X.T'.Connected (X.supp l) ∧ (X.T'.load X.M' (X.supp l) : ℝ) ≤ K)
    (h' : ∀ (y : G') (Y : Finset (StepLabel G G')), (∀ l ∈ Y, l.IsSingle ∧ y ∈ X.supp l) →
      (Y.card : ℝ) ≤ K * X.big ^ m) :
    SiteLe X.T' X.M' t X.supp (fun l => if l.IsSingle then q else 0)
      (Real.exp (t * K) * q * (K * X.big ^ m)) := by
  intro y Y hY
  have h1 := h' y (Y.filter StepLabel.IsSingle) fun l hl =>
    ⟨(Finset.mem_filter.1 hl).2, hY l (Finset.mem_filter.1 hl).1⟩
  calc _ = ∑ l ∈ Y.filter StepLabel.IsSingle, Real.exp (t * X.T'.load X.M' (X.supp l)) * q := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun l _ => by by_cases hl : l.IsSingle <;> simp [hl]
    _ ≤ ∑ _l ∈ Y.filter StepLabel.IsSingle, Real.exp (t * K) * q := by
        refine Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_right ?_ hq
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (h l (Finset.mem_filter.1 hl).2).2 ht)
    _ = Real.exp (t * K) * q * (Y.filter StepLabel.IsSingle).card := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

end Sites

/-- The site norms of the kinds: `g^{order}` for ordinary kinds, with the amplitude `δ` for the old
smooth errors, and `g^A` for exceptional kinds. -/
noncomputable def kindSize (K B e δ : ℝ) (A : ℕ) : TermKind → ℝ
  | .res => K * e ^ A
  | .tail => K * e ^ A
  | .smooth => K * B * δ
  | .loc => K * B * e ^ 2
  | .mat j => K * B * e ^ (2 * ((j : ℕ) + 1))
  | .poly j => K * B * e ^ (2 * ((j : ℕ) + 1))

theorem kindSize_le {K B e δ : ℝ} {A : ℕ} (hK : 0 ≤ K) (hB : 0 ≤ B) (hδ : δ ≤ e ^ 4)
    {κ : TermKind} (hκ : ¬ κ.IsExceptional) : kindSize K B e δ A κ ≤ K * B * e ^ κ.order := by
  have h : 0 ≤ K * B := mul_nonneg hK hB
  cases κ with
  | smooth => exact mul_le_mul_of_nonneg_left hδ h
  | res => exact absurd (Or.inl rfl) hκ
  | tail => exact absurd (Or.inr rfl) hκ
  | _ => exact le_rfl

theorem kindSize_nonneg {K B e δ : ℝ} {A : ℕ} (hK : 0 ≤ K) (hB : 0 ≤ B) (he : 0 ≤ e) (hδ : 0 ≤ δ)
    (κ : TermKind) : 0 ≤ kindSize K B e δ A κ := by
  cases κ <;> simp only [kindSize] <;> positivity

/-! ### All kinds with one constant -/

/-- The bounds of all kinds, of the old weights and of the labels with one position, with one
constant. -/
def StepOn.HasKinds {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (t : ℝ) (A m : ℕ) (K : ℝ) (r : ℕ) (δ : ℝ) : Prop :=
  ∀ κ, X.KindLe r κ t (kindSize K (X.big ^ m) X.eps δ A κ)

theorem kindSize_mono {K K' B B' e δ : ℝ} {A : ℕ} (hK : K ≤ K') (hK0 : 0 ≤ K) (hB : B ≤ B')
    (hB0 : 0 ≤ B) (he : 0 ≤ e) (hδ : 0 ≤ δ) (κ : TermKind) :
    kindSize K B e δ A κ ≤ kindSize K' B' e δ A κ := by
  have h : K * B ≤ K' * B' := mul_le_mul hK hB hB0 (hK0.trans hK)
  cases κ <;> simp only [kindSize] <;> gcongr

theorem kinds_of {n : ℕ} {Cl : StepClass} {t : ℝ} (hn : 3 ≤ n) (hCl : Cl.IsValid)
    (ht : 0 ≤ t)
    (h1 : LocalTerms.Stmt) (h2 : MatrixTerms.Stmt) (h3 : ResidualTerms.Stmt) (h4 : TailTerms.Stmt)
    (h5 : PolynomialTerms.Stmt) (h6 : SmoothTerms.Stmt) :
    ForStepsForAccuracy n Cl fun A {_} _ {_ _} _ _ m K r δ _ X =>
      X.HasKinds t A m K r δ := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨L₁, e1⟩ := Uniformly.exists_from (h1 n Cl t hn hCl ht)
  obtain ⟨L₂, e2⟩ := Uniformly.exists_from (h2 n Cl t hn hCl ht)
  obtain ⟨L₃, e3⟩ := h3 n Cl t hn hCl ht
  obtain ⟨L₄, e4⟩ := h4 n Cl t hn hCl ht
  obtain ⟨L₅, e5⟩ := Uniformly.exists_from (h5 n Cl t hn hCl ht)
  obtain ⟨L₆, e6⟩ := Uniformly.exists_from (h6 n Cl t hn hCl ht)
  let L := max (max (max L₁ L₂) (max L₃ L₄)) (max (max L₅ L₆) 1)
  have hL : 1 ≤ L := by dsimp [L]; omega
  refine ⟨L, fun A => ?_⟩
  -- each statement gives the kinds in a set, and is monotone
  let Q : (TermKind → Prop) → ∀ {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G]
      [AddCommGroup G'], ℕ → ℝ → ℕ → ℝ → ℝ → StepOn 𝕜 n G G' → Prop :=
    fun S _ _ _ _ _ _ m K r δ _ X => ∀ κ, S κ → X.KindLe r κ t (kindSize K (X.big ^ m) X.eps δ A κ)
  have hQ : ∀ S, IsMonotoneForDiskSteps n (Q S) := by
    intro S 𝕜 _ G G' _ _ X m m' K K' r δ κ hN hR hm h1 hK h k hk
    have hb : 1 ≤ X.big := hN.big
    exact (h k hk).mono (kindSize_mono hK (by linarith) (pow_le_pow_right₀ hb hm) (by positivity)
      (by unfold StepData.eps; positivity) hR.small.1 k)
  have a1 : ForStepsFrom L n Cl (Q fun κ => κ = .loc) :=
    (e1.raise (show L₁ ≤ L by dsimp [L]; omega)).mono hn2 hL
      fun m K X₀ _ _ h 𝕜 _ G G' _ _ X r δ κ hX hR k hk => by
        subst hk; exact h 𝕜 G G' X r δ κ hX hR
  have a2 : ForStepsFrom L n Cl (Q fun κ => ∃ j, κ = .mat j) :=
    (e2.raise (show L₂ ≤ L by dsimp [L]; omega)).mono hn2 hL
      fun m K X₀ _ _ h 𝕜 _ G G' _ _ X r δ κ hX hR k hk => by
        obtain ⟨j, rfl⟩ := hk; exact h 𝕜 G G' X r δ κ hX hR j
  have a3 : ForStepsFrom L n Cl (Q fun κ => κ = .res) :=
    ((e3 A).raise (show L₃ ≤ L by dsimp [L]; omega)).mono hn2 hL
      fun m K X₀ _ _ h 𝕜 _ G G' _ _ X r δ κ hX hR k hk => by
        subst hk; exact h 𝕜 G G' X r δ κ hX hR
  have a4 : ForStepsFrom L n Cl (Q fun κ => κ = .tail) :=
    ((e4 A).raise (show L₄ ≤ L by dsimp [L]; omega)).mono hn2 hL
      fun m K X₀ _ _ h 𝕜 _ G G' _ _ X r δ κ hX hR k hk => by
        subst hk; exact h 𝕜 G G' X r δ κ hX hR
  have a5 : ForStepsFrom L n Cl (Q fun κ => ∃ j, κ = .poly j) :=
    (e5.raise (show L₅ ≤ L by dsimp [L]; omega)).mono hn2 hL
      fun m K X₀ _ _ h 𝕜 _ G G' _ _ X r δ κ hX hR k hk => by
        obtain ⟨j, rfl⟩ := hk; exact h 𝕜 G G' X r δ κ hX hR j
  have a6 : ForStepsFrom L n Cl (Q fun κ => κ = .smooth) :=
    (e6.raise (show L₆ ≤ L by dsimp [L]; omega)).mono hn2 hL
      fun m K X₀ _ _ h 𝕜 _ G G' _ _ X r δ κ hX hR k hk => by
        subst hk; exact h 𝕜 G G' X r δ κ hX hR
  have b2 := ForStepsFrom.and hn2 hL a1 a2 (hQ _) (hQ _)
  have b3 := ForStepsFrom.and hn2 hL b2 a3 ((hQ _).and (hQ _)) (hQ _)
  have b4 := ForStepsFrom.and hn2 hL b3 a4 (((hQ _).and (hQ _)).and (hQ _)) (hQ _)
  have b5 := ForStepsFrom.and hn2 hL b4 a5 ((((hQ _).and (hQ _)).and (hQ _)).and (hQ _)) (hQ _)
  have b6 := ForStepsFrom.and hn2 hL b5 a6
    (((((hQ _).and (hQ _)).and (hQ _)).and (hQ _)).and (hQ _)) (hQ _)
  refine b6.mono hn2 hL fun m K X₀ _ _ h 𝕜 _ G G' _ _ X r δ κ hX hR k => ?_
  obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := h 𝕜 G G' X r δ κ hX hR
  cases k with
  | loc => exact c1 _ rfl
  | mat j => exact c2 _ ⟨j, rfl⟩
  | res => exact c3 _ rfl
  | tail => exact c4 _ rfl
  | poly j => exact c5 _ ⟨j, rfl⟩
  | smooth => exact c6 _ rfl

/-! ### The bounds of the factors -/

section Bounds

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

omit [AddCommGroup G] [AddCommGroup G'] in
theorem labelBound_mono {K K' p : ℝ} {w : TermKind → G' → Finset G' → ℝ}
    {N : Finset G → Finset (EdgeOf G) → ℝ} (hK : 0 < K) (hK' : K ≤ K') (hw : ∀ κ o P, 0 ≤ w κ o P)
    (hN : ∀ P J, 0 ≤ N P J) (l : StepLabel G G') :
    labelBound K p w N l ≤ labelBound K' p w N l := by
  have h : Real.exp (-p ^ 2 / K) ≤ Real.exp (-p ^ 2 / K') := by
    refine Real.exp_le_exp.2 ?_
    rw [neg_div, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg p) hK hK')
  cases l with
  | old P J => exact mul_le_mul_of_nonneg_right hK' (hN P J)
  | term κ o P r => exact mul_le_mul_of_nonneg_right hK' (pow_nonneg (hw κ o P) _)
  | _ => exact h

omit [AddCommGroup G] [AddCommGroup G'] in
theorem labelBound_nonneg {K p : ℝ} {w : TermKind → G' → Finset G' → ℝ}
    {N : Finset G → Finset (EdgeOf G) → ℝ} (hK : 0 ≤ K) (hw : ∀ κ o P, 0 ≤ w κ o P)
    (hN : ∀ P J, 0 ≤ N P J) (l : StepLabel G G') : 0 ≤ labelBound K p w N l := by
  cases l with
  | old P J => exact mul_nonneg hK (hN P J)
  | term κ o P r => exact mul_nonneg hK (pow_nonneg (hw κ o P) _)
  | _ => exact Real.exp_nonneg _

/-- Larger bounds of the factors with the same zeros. -/
theorem Selections.HasBounds.mono_bound {Λ : Type} {S : Selections 𝕜 n G' Λ} {T' : Periods G'}
    {u' : ℝ}
    {r M' : ℕ} {Q X : ℝ} {m : ℕ} {a a' : Λ → ℝ} (h : S.HasBounds T' u' r M' Q X m a) (hX : 0 ≤ X)
    (hQ : 0 ≤ Q) (ha : ∀ l, a l ≤ a' l) (h0 : ∀ l, a' l ≠ 0 → a l ≠ 0) :
    S.HasBounds T' u' r M' Q X m a' := by
  have key : ∀ C : Finset Λ, Q * (X + ∑ l ∈ C, (T'.load M' (S.supp l) : ℝ)) ^ m * ∏ l ∈ C, a l ≤
      Q * (X + ∑ l ∈ C, (T'.load M' (S.supp l) : ℝ)) ^ m * ∏ l ∈ C, a' l := by
    intro C
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun l _ => h.nonneg l) fun l _ => ha l)
      (by positivity)
  refine ⟨fun l => (h.nonneg l).trans (ha l), fun l hl => h.conn l (h0 l hl), h.smooth,
    fun C hC o ho => ?_, fun C hC V hV => (h.value C hC V hV).trans (key C)⟩
  obtain ⟨b, hb, h2⟩ := h.jet C hC o ho
  exact ⟨b, hb.trans (key C), h2⟩

open Classical in
/-- The part of the bounds of the powers `r + 1` of one kind. -/
noncomputable def termPart (a : StepLabel G G' → ℝ) (κ : TermKind) (r : Fin 3)
    (l : StepLabel G G') : ℝ := if ∃ o P, l = .term κ o P r then a l else 0

open Classical in
/-- The part of the bounds of the old labels. -/
noncomputable def termOld (a : StepLabel G G' → ℝ) (l : StepLabel G G') : ℝ :=
  if ∃ P J, l = .old P J then a l else 0

open Classical in
/-- The value `q` on the labels with one position. -/
noncomputable def termSingle (q : ℝ) (l : StepLabel G G') : ℝ := if l.IsSingle then q else 0

open Classical in
/-- Site norm of the ordinary factors whose orders satisfy `J` (L1660-L1666). -/
theorem siteLe_ordinary {X : StepOn 𝕜 n G G'} {t K B δ : ℝ} {a : StepLabel G G' → ℝ} {A : ℕ}
    (h : ∀ κ r, SiteLe X.T' X.M' t X.supp (termPart a κ r)
      (K * kindSize K B X.eps δ A κ ^ ((r : ℕ) + 1)))
    (ha : ∀ l, 0 ≤ a l) (hK : 1 ≤ K) (hB : 1 ≤ B) (he : 0 ≤ X.eps) (he1 : X.eps ≤ 1) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ X.eps ^ 4) (J : ℕ → Prop) (ω : ℕ) (hJ : ∀ j, J j → ω ≤ j) :
    SiteLe X.T' X.M' t X.supp (fun l => if ¬ l.IsExceptional ∧ J l.order then a l else 0)
      (27 * (K ^ 4 * B ^ 3 * X.eps ^ ω)) := by
  let I : Finset (TermKind × Fin 3) :=
    Finset.univ.filter fun i => ¬ i.1.IsExceptional ∧ J (((i.2 : ℕ) + 1) * i.1.order)
  have hT : ∀ (i : TermKind × Fin 3) l, 0 ≤ termPart a i.1 i.2 l := fun i l => by
    unfold termPart; split_ifs; exacts [ha l, le_rfl]
  have hsum := SiteLe.sum I (a := fun i : TermKind × Fin 3 => termPart a i.1 i.2) fun i _ =>
      h i.1 i.2
  refine hsum.mono le_rfl (fun l => ?_) (fun l => Finset.sum_nonneg fun i _ => hT i l) ?_
  · split_ifs with hl
    · cases l with
      | term κ o P r =>
        have hi : (κ, r) ∈ I := Finset.mem_filter.2 ⟨Finset.mem_univ _, hl.1, hl.2⟩
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun i _ => hT i _) hi)
        unfold termPart
        rw [ite_eq_left ⟨o, P, rfl⟩]
      | _ => exact absurd trivial hl.1
    · exact Finset.sum_nonneg fun i _ => hT i l
  · have hKB : 1 ≤ K * B := one_le_mul_of_one_le_of_one_le hK hB
    have hc : (I.card : ℝ) ≤ 27 := by
      have : I.card ≤ Fintype.card (TermKind × Fin 3) := Finset.card_le_univ _
      have h27 : Fintype.card (TermKind × Fin 3) = 27 := by decide
      exact_mod_cast h27 ▸ this
    refine (Finset.sum_le_card_nsmul I _ (K ^ 4 * B ^ 3 * X.eps ^ ω) fun i hi => ?_).trans ?_
    · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hi
      have h3 := kindSize_le (A := A) (by linarith : 0 ≤ K) (by linarith : 0 ≤ B) hδ h1
      have h4 : (i.2 : ℕ) + 1 ≤ 3 := i.2.2
      calc K * kindSize K B X.eps δ A i.1 ^ ((i.2 : ℕ) + 1)
          ≤ K * (K * B * X.eps ^ i.1.order) ^ ((i.2 : ℕ) + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (kindSize_nonneg (by linarith)
              (by linarith) he hδ0 _) h3 _) (by linarith)
        _ = K * (K * B) ^ ((i.2 : ℕ) + 1) * X.eps ^ (((i.2 : ℕ) + 1) * i.1.order) := by
            rw [mul_pow, ← pow_mul, mul_comm i.1.order, mul_assoc]
        _ ≤ K * (K * B) ^ 3 * X.eps ^ ω := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hKB h4) (by linarith))
              (pow_le_pow_of_le_one he he1 (hJ _ h2)) (by positivity) (by positivity)
        _ = _ := by ring
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)

end Bounds

open Classical in
/-- Site norm of the exceptional factors (L1527, L1666-L1668), from four bounds by `e^A`. -/
theorem siteLe_exceptional {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G]
    [AddCommGroup G'] {X : StepOn 𝕜 n G G'} {t K B δ e q ρ : ℝ} {A : ℕ}
    {w : TermKind → G' → Finset G' → ℝ} {N : Finset G → Finset (EdgeOf G) → ℝ}
    (h : ∀ κ r, SiteLe X.T' X.M' t X.supp (termPart (labelBound K X.p w N) κ r)
      (K * kindSize K B X.eps δ (A + 1) κ ^ ((r : ℕ) + 1)))
    (hold : SiteLe X.T' X.M' t X.supp (termOld (labelBound K X.p w N)) (K * ρ))
    (hsingle : SiteLe X.T' X.M' t X.supp (termSingle q) e)
    (ha : ∀ l, 0 ≤ labelBound K X.p w N l) (hq0 : 0 ≤ q)
    (hq : Real.exp (√X.p) * Real.exp (-X.p ^ 2 / K) ≤ q) (hK : 1 ≤ K) (he : 0 ≤ X.eps)
    (hρ : K * ρ ≤ X.eps ^ A) (heA : e ≤ X.eps ^ A) (hKe : K * X.eps ^ (A + 1) ≤ 1)
    (he1 : X.eps ≤ 1) :
    SiteLe X.T' X.M' t X.supp (fun l => if l.IsExceptional then
      Real.exp (l.outs.card * √X.p) * labelBound K X.p w N l else 0) (8 * K ^ 2 * X.eps ^ A) := by
  have hT : ∀ κ r l, 0 ≤ termPart (labelBound K X.p w N) κ r l := fun κ r l => by
    unfold termPart; split_ifs; exacts [ha l, le_rfl]
  have hO : ∀ l, 0 ≤ termOld (labelBound K X.p w N) l := fun l => by
    unfold termOld; split_ifs; exacts [ha l, le_rfl]
  have hS : ∀ l : StepLabel G G', 0 ≤ termSingle q l := fun l => by
    unfold termSingle; split_ifs; exacts [hq0, le_rfl]
  have s1 := SiteLe.sum Finset.univ fun r _ => h .res r
  have s2 := SiteLe.sum Finset.univ fun r _ => h .tail r
  have hsum := ((hsingle.add hold).add s1).add s2
  have n1 : ∀ κ l, 0 ≤ ∑ r, termPart (labelBound K X.p w N) κ r l := fun κ l =>
    Finset.sum_nonneg fun r _ => hT κ r l
  have hp : 1 ≤ Real.exp √X.p := Real.one_le_exp (Real.sqrt_nonneg _)
  refine hsum.mono le_rfl (fun l => ?_) (fun l => add_nonneg (add_nonneg (add_nonneg (hS l) (hO l))
    (n1 _ l)) (n1 _ l)) ?_
  · have g1 := hS l
    have g2 := hO l
    have g3 := n1 .res l
    have g4 := n1 .tail l
    split_ifs with hl
    · by_cases hs : l.IsSingle
      · have h1 : Real.exp (l.outs.card * √X.p) * labelBound K X.p w N l ≤ termSingle q l := by
          unfold termSingle
          rw [ite_eq_left hs]
          refine le_trans ?_ hq
          have hc : (l.outs.card : ℝ) ≤ 1 := by
            cases l <;> simp [StepLabel.outs]
          have h2 : labelBound K X.p w N l = Real.exp (-X.p ^ 2 / K) := by
            cases l <;> first | rfl | exact absurd hs id
          rw [h2]
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _)
          exact mul_le_of_le_one_left (Real.sqrt_nonneg _) hc
        linarith
      · cases l with
        | old P J =>
          have h1 : termOld (labelBound K X.p w N) (.old P J : StepLabel G G') =
              labelBound K X.p w N (.old P J) := by
            unfold termOld; rw [ite_eq_left ⟨P, J, rfl⟩]
          simp only [StepLabel.outs, Finset.card_empty, Nat.cast_zero, zero_mul, Real.exp_zero,
            one_mul]
          linarith
        | term κ o P r =>
          have h1 : termPart (labelBound K X.p w N) κ r (.term κ o P r : StepLabel G G') =
              labelBound K X.p w N (.term κ o P r) := by
            unfold termPart; rw [ite_eq_left ⟨o, P, rfl⟩]
          have h2 : termPart (labelBound K X.p w N) κ r (.term κ o P r : StepLabel G G') ≤
              ∑ r', termPart (labelBound K X.p w N) κ r' (.term κ o P r) :=
            Finset.single_le_sum (f := fun r' =>
              termPart (labelBound K X.p w N) κ r' (.term κ o P r))
              (fun r' _ => hT κ r' _) (Finset.mem_univ r)
          simp only [StepLabel.outs, Finset.card_empty, Nat.cast_zero, zero_mul, Real.exp_zero,
            one_mul]
          rcases hl with rfl | rfl <;> linarith
        | _ => exact absurd trivial hs
    · linarith
  · have h1 : ∀ r : Fin 3, K * (K * X.eps ^ (A + 1)) ^ ((r : ℕ) + 1) ≤ K ^ 2 * X.eps ^ A := by
      intro r
      have h2 : 0 ≤ K * X.eps ^ (A + 1) := by positivity
      calc K * (K * X.eps ^ (A + 1)) ^ ((r : ℕ) + 1) ≤ K * (K * X.eps ^ (A + 1)) :=
            mul_le_mul_of_nonneg_left (pow_le_of_le_one h2 hKe (Nat.succ_ne_zero _)) (by linarith)
        _ = K ^ 2 * X.eps ^ A * X.eps := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) he1
    have h3 := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin 3)) _ _ fun r _ => h1 r
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    have h4 : 1 * X.eps ^ A ≤ K ^ 2 * X.eps ^ A :=
      mul_le_mul_of_nonneg_right (one_le_pow₀ hK) (by positivity)
    simp only [kindSize]
    push_cast at h3
    linarith

/-! ### The lemma -/

theorem oldMono {n : ℕ} {s : ℝ} : IsMonotoneForDiskSteps n fun {_} _ {G _} _ _ m K _ _ κ X =>
    ∃ N : Finset G → Finset (EdgeOf G) → ℝ,
      (∀ P J, 0 ≤ N P J) ∧ (∀ P J q, ‖X.K P J q‖ ≤ N P J) ∧
      (∀ P J, N P J ≠ 0 → X.T'.Connected (X.supp (.old P J))) ∧
      SiteLe X.T' X.M' s (fun α : Finset G × Finset (EdgeOf G) => X.supp (.old α.1 α.2))
        (fun α => N α.1 α.2) (K * X.big ^ m * κ) := by
  rintro 𝕜 _ G G' _ _ X m m' K K' r δ κ hN hR hm h1 hK ⟨N, a1, a2, a3, a4⟩
  refine ⟨N, a1, a2, a3, a4.mono le_rfl (fun _ => le_rfl) (fun _ => a1 _ _) ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul hK (pow_le_pow_right₀ hN.big hm)
    (pow_nonneg (zero_le_one.trans hN.big) _) (by linarith)) hR.small'.1

theorem singleMono {n : ℕ} : IsMonotoneForDiskSteps n fun {_} _ {G G'} _ _ m K _ _ _ X =>
    (∀ l : StepLabel G G', l.IsSingle →
      X.T'.Connected (X.supp l) ∧ (X.T'.load X.M' (X.supp l) : ℝ) ≤ K) ∧
    ∀ (y : G') (Y : Finset (StepLabel G G')), (∀ l ∈ Y, l.IsSingle ∧ y ∈ X.supp l) →
      (Y.card : ℝ) ≤ K * X.big ^ m := by
  rintro 𝕜 _ G G' _ _ X m m' K K' r δ κ hN hR hm h1 hK ⟨a1, a2⟩
  refine ⟨fun l hl => ⟨(a1 l hl).1, (a1 l hl).2.trans hK⟩, fun y Y hY => (a2 y Y hY).trans ?_⟩
  exact mul_le_mul hK (pow_le_pow_right₀ hN.big hm) (pow_nonneg (zero_le_one.trans hN.big) _)
    (by linarith)

theorem integralMono {n : ℕ} : IsMonotoneForDiskSteps n fun {_} _ {G G'} _ _ m K r _ _ X =>
    ∀ (w : TermKind → G' → Finset G' → ℝ) (N : Finset G → Finset (EdgeOf G) → ℝ),
      (∀ κ, X.KindBound r κ (w κ)) → (∀ κ o P, w κ o P ≤ 1) → (∀ P J, 0 ≤ N P J) →
      (∀ P J q, ‖X.K P J q‖ ≤ N P J) →
      (∀ P J, N P J ≠ 0 → X.T'.Connected (X.supp (.old P J))) →
        X.selections.HasBounds X.T' X.u' r X.M' K X.big m (labelBound K X.p w N) := by
  intro 𝕜 _ G G' _ _ X m m' K K' r δ κ hN hR hm h1 hK h w N a1 a2 a3 a4 a5
  have hw : ∀ κ o P, 0 ≤ w κ o P := fun κ => (a1 κ).nonneg
  have hK0 : 0 < K := by linarith
  refine ((h w N a1 a2 a3 a4 a5).mono hN.big hK0.le hK hm).mono_bound (zero_le_one.trans hN.big)
    (by linarith) (labelBound_mono hK0 hK hw a3) fun l hl => ?_
  cases l with
  | old P J => exact mul_ne_zero hK0.ne' (right_ne_zero_of_mul hl)
  | term κ o P r => exact mul_ne_zero hK0.ne' (right_ne_zero_of_mul hl)
  | _ => exact (Real.exp_pos _).ne'

section Integrals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

private theorem integralEnvelope_mono (X : StepOn 𝕜 n G G') {m m' : ℕ} {K K' : ℝ}
    {w : TermKind → G' → Finset G' → ℝ} {N : Finset G → Finset (EdgeOf G) → ℝ}
    (hX : 1 ≤ X.big) (hm : m ≤ m') (hK : 0 < K) (hKK' : K ≤ K')
    (hw : ∀ κ o P, 0 ≤ w κ o P) (hN : ∀ P J, 0 ≤ N P J) (C : Finset (StepLabel G G')) :
    let x := X.big + ∑ l ∈ C, (X.T'.load X.M' (X.supp l) : ℝ)
    K * x ^ m * ∏ l ∈ C, labelBound K X.p w N l ≤
      K' * x ^ m' * ∏ l ∈ C, labelBound K' X.p w N l := by
  dsimp only
  have hx : 1 ≤ X.big + ∑ l ∈ C, (X.T'.load X.M' (X.supp l) : ℝ) :=
    le_add_of_le_of_nonneg hX (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have hprod : (∏ l ∈ C, labelBound K X.p w N l) ≤ ∏ l ∈ C, labelBound K' X.p w N l :=
    Finset.prod_le_prod₀ (fun l _ => labelBound_nonneg hK.le hw hN l)
      (fun l _ => labelBound_mono hK hKK' hw hN l)
  exact mul_le_mul
    (mul_le_mul hKK' (pow_le_pow_right₀ hx hm) (by positivity) (hK.le.trans hKK'))
    hprod (Finset.prod_nonneg fun l _ => labelBound_nonneg hK.le hw hN l)
    (mul_nonneg (hK.le.trans hKK') (pow_nonneg (zero_le_one.trans hx) _))

end Integrals

/-- Assemble the integrated bound from the unmarked jets, marked values and support geometry
(l.exp.weights, L1547–L1559, L1660–L1676). -/
theorem selectionIntegral (hBase : SelectionIntegralBase.Stmt)
    (hMember : SelectionIntegralMember.Stmt) (hSingle : SingleLabels.Stmt) :
    SelectionIntegral.Stmt := by
  intro n Cl hn hCl
  have hn₂ : 2 ≤ n := by omega
  have hb := hBase n Cl hn hCl
  have hv := hMember n Cl hn hCl
  have hm := hSingle n Cl hn hCl
  refine ((ForDiskSteps.and hn₂ hb hv ?base ?member).and hn₂ hm ?both singleMono).mono hn₂ ?finish
  case' both => refine IsMonotoneForDiskSteps.and ?base' ?member'
  case finish =>
    intro m K X₀ hX hK h 𝕜 _ G G' _ _ X r δ κ hData hR w N hw hcut hN hn hconn
    obtain ⟨⟨hBase, hMember⟩, hsingle⟩ := h 𝕜 G G' X r δ κ hData hR
    obtain ⟨hs, hj⟩ := hBase w N hw hcut hN hn hconn
    have hPositions := hsingle.1
    refine ⟨labelBound_nonneg (by linarith) (fun k => (hw k).nonneg) hN, ?_, hs, hj,
      hMember w N hw hcut hN hn hconn⟩
    intro l hl
    cases l with
    | old P J => exact hconn P J (right_ne_zero_of_mul hl)
    | term k o P r =>
      have hw' : w k o P ≠ 0 := by
        intro hzero
        exact hl (by simp [labelBound, hzero, pow_succ])
      exact (hw k).conn o P hw'
    | fineMark e long => exact (hPositions (.fineMark e long) trivial).1
    | blockMark Y => exact (hPositions (.blockMark Y) trivial).1
    | outMark f => exact (hPositions (.outMark f) trivial).1
    | prof a => exact (hPositions (.prof a) trivial).1
    | chart o => exact (hPositions (.chart o) trivial).1
  all_goals
    intro 𝕜 _ G G' _ _ X m m' K K' r δ κ hX _ hmm hK hKK' h w N hw hcut hN hn hconn
    first
    | obtain ⟨hs, hj⟩ := h w N hw hcut hN hn hconn
      refine ⟨hs, fun C hC o ho => ?_⟩
      obtain ⟨b, hb, hb'⟩ := hj C hC o ho
      exact ⟨b, hb.trans (integralEnvelope_mono X hX.big hmm (by linarith) hKK'
        (fun k => (hw k).nonneg) hN C), hb'⟩
    | intro C hC V hV
      exact (h w N hw hcut hN hn hconn C hC V hV).trans
        (integralEnvelope_mono X hX.big hmm (by linarith) hKK' (fun k => (hw k).nonneg) hN C)

/-- **l.exp.weights from the bounds of the exponents** (L1539-L1676). -/
theorem selectionBound (hS : LargeStep.Stmt) (hT : SelectionTests.Stmt) (h1 : LocalTerms.Stmt)
    (h2 : MatrixTerms.Stmt) (h3 : ResidualTerms.Stmt) (h4 : TailTerms.Stmt)
    (h5 : PolynomialTerms.Stmt) (h6 : SmoothTerms.Stmt) (hO : OldLabels.Stmt)
    (hM : SingleLabels.Stmt) (hI : SelectionIntegral.Stmt) : SelectionBound.Stmt := by
  classical
  intro n Cl s hn hCl hs
  have hn2 : 2 ≤ n := by omega
  obtain ⟨Lk, hkin⟩ := kinds_of hn hCl hs h1 h2 h3 h4 h5 h6
  obtain ⟨Lo, hOld⟩ := Uniformly.exists_from (hO n Cl s hn hCl hs)
  obtain ⟨Lm, hMark⟩ := Uniformly.exists_from (hM n Cl hn hCl)
  obtain ⟨Li, hInt⟩ := Uniformly.exists_from (hI n Cl hn hCl)
  let L := max (max Lk Lo) (max (max Lm Li) 2)
  have hL₂ : 2 ≤ L := by dsimp [L]; omega
  have hL : 1 ≤ L := by omega
  refine ⟨L, fun A => ?_⟩
  have hk := (hkin (A + 1)).raise (show Lk ≤ L by dsimp [L]; omega)
  have ho := hOld.raise (show Lo ≤ L by dsimp [L]; omega)
  have hj := hMark.raise (show Lm ≤ L by dsimp [L]; omega)
  have hi := hInt.raise (show Li ≤ L by dsimp [L]; omega)
  have m1 : IsMonotoneForDiskSteps n fun m K r δ _ X => X.HasKinds s (A + 1) m K r δ := by
    intro 𝕜 _ G G' _ _ X m m' K K' r δ κ hN hR hm h1 hK h k
    exact (h k).mono (kindSize_mono hK (by linarith) (pow_le_pow_right₀ hN.big hm)
      (pow_nonneg (zero_le_one.trans hN.big) _) (by unfold StepData.eps; positivity) hR.small.1 k)
  have h := ForStepsFrom.and hn2 hL
    (ForStepsFrom.and hn2 hL (ForStepsFrom.and hn2 hL hk ho m1 ?_) hj (m1.and ?_) ?_)
    hi ((m1.and ?_).and ?_) ?_
  rotate_left
  · exact oldMono
  · exact oldMono
  · exact singleMono
  · exact oldMono
  · exact singleMono
  · exact integralMono
  refine h.step hS hn hL₂ (fun m => A + m) (fun m => 3 * m)
    (fun _ K => 2 * K + Real.exp (s * K) * K + K ^ 2) (fun _ K => 40 * K ^ 4) ?_ ?_
  · intro _ K hK
    have : 1 ≤ K ^ 4 := one_le_pow₀ hK
    linarith
  rintro m K X₀ hK hLg h 𝕜 _ G G' _ _ X r δ κ rfl hR
  have hK4 : K ≤ 40 * K ^ 4 := by
    have := le_self_pow₀ hK (show 4 ≠ 0 by norm_num)
    linarith
  have hN := hLg.normal
  have hX : 1 ≤ X.big := hN.big
  have hb : 1 ≤ X.b := hN.strength
  have he : 0 < X.eps := by unfold StepData.eps; positivity
  have he1 : X.eps ≤ 1 := by
    unfold StepData.eps
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hb)
  have he2 : X.eps ^ 2 = X.b⁻¹ := by
    unfold StepData.eps
    rw [inv_pow, Real.sq_sqrt (by linarith)]
  have hδ : δ ≤ X.eps ^ 4 := by
    have h1 : X.eps ^ 4 = (X.b ^ 2)⁻¹ := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, he2, inv_pow]
    rw [h1]
    exact hR.small.2
  have hδ0 : 0 ≤ δ := hR.small.1
  obtain ⟨⟨⟨hkin, hold⟩, hsingle⟩, hint⟩ := h 𝕜 G G' X r δ κ rfl (hR.mono hK4)
  choose w hw hwS using hkin
  obtain ⟨N, hN0, hNK, hNc, hNS⟩ := hold
  obtain ⟨hs1, hs2⟩ := hsingle
  set B := X.big ^ m with hBdef
  have hB : 1 ≤ B := one_le_pow₀ hX
  -- the large constant
  set K₁ := max 1 (2 * K + Real.exp (s * K) * K + K ^ 2) with hK₁
  have hexp : 0 ≤ Real.exp (s * K) * K := by positivity
  have hsq : 0 ≤ K ^ 2 := by positivity
  have hle : 2 * K + Real.exp (s * K) * K + K ^ 2 ≤ K₁ := le_max_right _ _
  have k1 : 2 * K ≤ K₁ := by linarith
  have k2 : Real.exp (s * K) * K ≤ K₁ := by linarith
  have k3 : K ^ 2 ≤ K₁ := by linarith
  have hK₁0 : 0 < K₁ := by linarith
  have hBS : B ≤ X.big ^ (A + m) := pow_le_pow_right₀ hX (by omega)
  have hsmall : K * B * X.eps ≤ 1 := by
    refine le_trans ?_ hLg.small
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hBS (by linarith) hK₁0.le) he.le
  -- `1 ≤ e^A b^{A+m}`
  have hbA : 1 ≤ X.eps ^ A * X.b ^ (A + m) := by
    have h1 : 1 ≤ X.eps * X.b := by
      have h2 : X.eps * X.b = √X.b := by
        unfold StepData.eps
        rw [inv_mul_eq_div, Real.div_sqrt]
      rw [h2]
      exact Real.one_le_sqrt.2 hb
    calc (1 : ℝ) ≤ (X.eps * X.b) ^ A * X.b ^ m := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1)
          (one_le_pow₀ hb)
      _ = _ := by rw [mul_pow, pow_add, mul_assoc]
  have beat : ∀ c x : ℝ, 0 ≤ c → 0 ≤ x → c ≤ K₁ →
      K₁ * X.big ^ (A + m) * X.b ^ (A + m) * x ≤ 1 → c * B * x ≤ X.eps ^ A := by
    intro c x hc hx hcK h1
    have h2 : c * B * x * X.b ^ (A + m) ≤ 1 := by
      refine le_trans ?_ h1
      calc c * B * x * X.b ^ (A + m) = c * B * X.b ^ (A + m) * x := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul hcK hBS (by linarith) hK₁0.le) (by positivity)) hx
    calc c * B * x ≤ c * B * x * (X.eps ^ A * X.b ^ (A + m)) :=
          le_mul_of_one_le_right (by positivity) hbA
      _ = c * B * x * X.b ^ (A + m) * X.eps ^ A := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) h2
  -- the bounds of the exponents are at most one
  have hsize : ∀ k, kindSize K B X.eps δ (A + 1) k ≤ 1 := by
    intro k
    refine le_trans ?_ hsmall
    have h1 : ∀ j : ℕ, j ≠ 0 → X.eps ^ j ≤ X.eps := fun j hj => pow_le_of_le_one he.le he1 hj
    have h2 : 0 ≤ K * B := by positivity
    have h3 : K * X.eps ^ (A + 1) ≤ K * B * X.eps :=
      mul_le_mul (le_mul_of_one_le_right (by linarith) hB) (h1 _ (Nat.succ_ne_zero _))
        (by positivity) h2
    cases k with
    | res => exact h3
    | tail => exact h3
    | smooth => exact mul_le_mul_of_nonneg_left (hδ.trans (h1 _ (by norm_num))) h2
    | loc => exact mul_le_mul_of_nonneg_left (h1 _ (by norm_num)) h2
    | mat j => exact mul_le_mul_of_nonneg_left (h1 _ (by omega)) h2
    | poly j => exact mul_le_mul_of_nonneg_left (h1 _ (by omega)) h2
  have hw0 : ∀ k o P, 0 ≤ w k o P := fun k => (hw k).nonneg
  have hw1 : ∀ k o P, w k o P ≤ 1 := fun k o P => (SiteLe.apply_le (hwS k) hs
    (fun p => hw0 k p.1 p.2) (o, P) ((hT 𝕜 n G G' X).1 _)).trans (hsize k)
  have hbounds := hint w N hw hw1 hN0 hNK hNc
  have ha := fun l => labelBound_nonneg (p := X.p) (by linarith : 0 ≤ K) hw0 hN0 l
  have hpart : ∀ k i, SiteLe X.T' X.M' s X.supp (termPart (labelBound K X.p w N) k i)
      (K * kindSize K B X.eps δ (A + 1) k ^ ((i : ℕ) + 1)) := fun k i =>
    siteLe_term (hwS k) hs (hw0 k) (by linarith) i
  have hB3 : X.big ^ (3 * m) = B ^ 3 := by rw [hBdef, ← pow_mul, mul_comm]
  have hK24 : K ^ 2 ≤ K ^ 4 := pow_le_pow_right₀ hK (by norm_num)
  have ord := fun (J : ℕ → Prop) ω hJ => siteLe_ordinary (X := X) (t := s) hpart ha hK hB he.le he1
    hδ0 hδ J ω hJ
  have up : ∀ ω : ℕ, 27 * (K ^ 4 * B ^ 3 * X.eps ^ ω) ≤
      40 * K ^ 4 * X.big ^ (3 * m) * X.eps ^ ω := by
    intro ω
    rw [hB3]
    have : 0 ≤ K ^ 4 * B ^ 3 * X.eps ^ ω := by positivity
    linarith
  have fin : ∀ (J : ℕ → Prop) (l : StepLabel G G'),
      0 ≤ if ¬ l.IsExceptional ∧ J l.order then labelBound K X.p w N l else 0 := fun J l => by
    split_ifs
    exacts [ha l, le_rfl]
  refine ⟨labelBound K X.p w N, hbounds.mono hX (by linarith) hK4 (by omega), ?_, ?_, ?_, ?_,
    fun i => ?_⟩
  · exact (ord (· = 2) 2 fun j hj => hj.ge).mono le_rfl (fun _ => le_of_eq (by congr))
        (fin (· = 2)) (up 2)
  · exact (ord (· = 4) 4 fun j hj => hj.ge).mono le_rfl (fun _ => le_of_eq (by congr))
        (fin (· = 4)) (up 4)
  · exact (ord (6 ≤ ·) 6 fun j hj => hj).mono le_rfl (fun _ => le_of_eq (by congr))
        (fin (6 ≤ ·)) (up 6)
  · -- exceptional factors
    have hp1 : K₁ ≤ X.p := by
      refine le_trans ?_ hLg.cost
      refine le_mul_of_one_le_right hK₁0.le (one_le_pow₀ ?_)
      exact (le_max_left _ _).trans hLg.range.1
    have hp0 : 1 ≤ X.p := hLg.one_le_p
    have hq : Real.exp √X.p * Real.exp (-X.p ^ 2 / K) ≤ Real.exp (-X.p ^ 2 / K₁) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 : √X.p ≤ X.p := by
        rw [Real.sqrt_le_left (by linarith)]
        exact le_self_pow₀ hp0 (by norm_num)
      have h2 : X.p ≤ X.p ^ 2 / (2 * K) := by
        rw [le_div_iff₀ (by linarith), sq]
        exact mul_le_mul_of_nonneg_left (k1.trans hp1) (by linarith)
      have h3 : X.p ^ 2 / K₁ ≤ X.p ^ 2 / (2 * K) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) k1
      have h4 : X.p ^ 2 / K = X.p ^ 2 / (2 * K) + X.p ^ 2 / (2 * K) := by field_simp; ring
      rw [neg_div, neg_div, h4]
      linarith
    have b1 := siteLe_single (X := X) (q := Real.exp (-X.p ^ 2 / K₁)) hs (Real.exp_nonneg _) hs1 hs2
    have b2 : Real.exp (s * K) * Real.exp (-X.p ^ 2 / K₁) * (K * B) ≤ X.eps ^ A := by
      refine le_trans (le_of_eq ?_) (beat (Real.exp (s * K) * K) _ hexp (Real.exp_nonneg _) k2
        hLg.gauss)
      ring
    have b3 : K * (K * B * κ) ≤ X.eps ^ A := by
      refine le_trans (le_of_eq ?_) (beat (K ^ 2) κ hsq hR.small'.1 k3 ?_)
      · ring
      · exact (mul_le_mul_of_nonneg_left hR.small'.2 (by positivity)).trans hLg.weight
    refine (siteLe_exceptional hpart (siteLe_old hNS (by linarith)) b1 ha (Real.exp_nonneg _) hq hK
      he.le b3 b2 (hsize .res) he1).mono le_rfl (fun _ => le_rfl) (fun l => ?_) ?_
    · split_ifs
      exacts [mul_nonneg (Real.exp_nonneg _) (ha l), le_rfl]
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith
  · refine (hpart .smooth i).mono le_rfl (fun _ => le_rfl) (fun l => ?_) ?_
    · unfold termPart; split_ifs
      exacts [ha l, le_rfl]
    · have hKB : 1 ≤ K * B := one_le_mul_of_one_le_of_one_le hK hB
      have hi : (i : ℕ) + 1 ≤ 3 := i.2
      calc K * (K * B * δ) ^ ((i : ℕ) + 1) = K * (K * B) ^ ((i : ℕ) + 1) * δ ^ ((i : ℕ) + 1) := by
            rw [mul_pow, mul_assoc]
        _ ≤ K * (K * B) ^ 3 * δ ^ ((i : ℕ) + 1) := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hKB hi) (by linarith)) (by positivity)
        _ = K ^ 4 * B ^ 3 * δ ^ ((i : ℕ) + 1) := by ring
        _ ≤ _ := by
          rw [hB3]
          have : 0 ≤ K ^ 4 * B ^ 3 * δ ^ ((i : ℕ) + 1) := by positivity
          linarith

end SigmaModel

