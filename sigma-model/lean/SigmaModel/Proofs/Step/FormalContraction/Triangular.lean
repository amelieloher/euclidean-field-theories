module

public import SigmaModel.Proofs.Step.FormalContraction.BoxInputs
public import SigmaModel.Proofs.Step.FormalContraction.MapBounds

/-!
# Triangular invariant-box construction
L1986 and L6853–L6857. The previously controlled families form the input
to the next slot. The own-slot comparison uses half the difference norm.
-/

@[expose] public section

namespace SigmaModel.FormalContraction

open Classical

noncomputable def before (a : PolyCoef) (p : ℕ × ℕ) : PolyCoef :=
  fun j h => if polyRank (j,h) < polyRank p then a j h else 0

noncomputable def replaceSlot (a a' : PolyCoef) (p : ℕ × ℕ) : PolyCoef :=
  fun j h => if (j,h)=p then a' j h else a j h

theorem before_eq (a : PolyCoef) {p q : ℕ × ℕ} (h : polyRank q < polyRank p) :
    before a p q.1 q.2 = a q.1 q.2 := by simp [before,h]

theorem before_zero (a : PolyCoef) (p : ℕ × ℕ) : before a p p.1 p.2 = 0 := by simp [before]

theorem replaceSlot_eq (a a' : PolyCoef) {p q : ℕ × ℕ} (h : q ≠ p) :
    replaceSlot a a' p q.1 q.2 = a q.1 q.2 := by simp [replaceSlot,h]

theorem replaceSlot_at (a a' : PolyCoef) (p : ℕ × ℕ) :
    replaceSlot a a' p p.1 p.2 = a' p.1 p.2 := by simp [replaceSlot]

theorem before_box {σ U : ℕ × ℕ → ℝ} {a : PolyCoef} (ha : InBox σ U a)
    (hU : ∀ p ∈ polyOrders, 0 ≤ U p) (p : ℕ × ℕ) : InBox σ U (before a p) := by
  intro q hq
  by_cases h : polyRank q < polyRank p
  · rw [before_eq a h]
    exact ha q hq
  · simp only [before,ite_eq_right h]
    exact bound_mono (bound_zero _ _) (hU q hq)

theorem replaceSlot_box {σ U : ℕ × ℕ → ℝ} {a a' : PolyCoef}
    (ha : InBox σ U a) (ha' : InBox σ U a') (p : ℕ × ℕ) : InBox σ U (replaceSlot a a' p) := by
  intro q hq
  by_cases h : q = p
  · subst q
    rw [replaceSlot_at]
    exact ha' p hq
  · rw [replaceSlot_eq _ _ h]
    exact ha q hq

theorem prefix_box {σ : ℕ × ℕ → ℝ} {a : PolyCoef} {A : ℕ × ℕ → ℝ}
    (ha : InBox σ A a) (_hA : ∀ q ∈ polyOrders, 0 ≤ A q) (p : ℕ × ℕ)
    {τ U : ℝ} (hτ : ∀ q ∈ polyOrders, polyRank q < polyRank p → τ ≤ σ q)
    (hU : 0 ≤ U) (hAB : ∀ q ∈ polyOrders, polyRank q < polyRank p → A q ≤ U) :
    InBox (fun _ => τ) (fun _ => U) (before a p) := by
  intro q hq
  by_cases h : polyRank q < polyRank p
  · rw [before_eq _ h]
    exact bound_mono (bound_rate_mono (ha q hq) (hτ q hq h)) (hAB q hq h)
  · simp only [before,ite_eq_right h]
    exact bound_mono (bound_zero _ _) hU

theorem before_sub (a a' : PolyCoef) (p : ℕ × ℕ) :
    before a p-before a' p = before (a-a') p := by
  funext j h r
  simp only [before,Pi.sub_apply]
  split_ifs <;> simp

theorem before_diff_box {σ N : ℕ × ℕ → ℝ} {a a' : PolyCoef}
    (ha : InBox σ N (a-a')) (p : ℕ × ℕ)
    {τ t : ℝ} (hτ : ∀ q ∈ polyOrders, polyRank q < polyRank p → τ ≤ σ q)
    (ht : 0 ≤ t) :
    InBox (fun _ => τ) (fun _ => t+∑ q ∈ polyOrders.filter
      (fun q => polyRank q < polyRank p), N q) (before a p-before a' p) := by
  have hN q hq := bound_nonneg (ha q hq)
  have hsum : 0 ≤ ∑ q ∈ polyOrders.filter (fun q => polyRank q < polyRank p), N q :=
    Finset.sum_nonneg fun q hq => hN q (Finset.mem_filter.mp hq).1
  rw [before_sub]
  apply prefix_box ha hN p hτ (add_nonneg ht hsum)
  intro q hq hlt
  exact (Finset.single_le_sum (fun a ha => hN a (Finset.mem_filter.mp ha).1)
    (Finset.mem_filter.mpr ⟨hq,hlt⟩)).trans (by linarith)

/-- The contraction estimate at the chosen rates and side interval. -/
def HalfAt (𝒞 : StepClass) (n ℓ₀ Λ : ℕ) (σ : ℕ × ℕ → ℝ) : Prop :=
  ∀ (g : StepGrid) (sym : Finset (Bool × Bool × Bool)), ℓ₀ ≤ g.side → g.side ≤ Λ →
    ∀ (O : StepOps Lattice Lattice) (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ) (ε ε' : EdgeCoef),
      O.IsAdapted 𝒞 g sym κ C ε ε' →
      ∀ (U : ℝ) (a a' : PolyCoef), InBox σ (fun _ => U) a → InBox σ (fun _ => U) a' →
        ∀ p ∈ polyOrders, (∀ q ∈ polyOrders, polyRank q < polyRank p →
          a q.1 q.2 = a' q.1 q.2) → ∀ t : ℝ,
          FamilyLe (σ p) t (a p.1 p.2-a' p.1 p.2) →
            FamilyLe (σ p) (t/2)
              ((boxOutput 𝒞 n g sym O a).poly p.1 p.2-
                (boxOutput 𝒞 n g sym O a').poly p.1 p.2)

/-- The rate used for each prefix is large enough for all its retained families. -/
def PrefixRates (σ τ : ℕ × ℕ → ℝ) : Prop :=
  ∀ p ∈ polyOrders, ∀ q ∈ polyOrders, polyRank q < polyRank p → τ p ≤ σ q

private theorem prefix_box_uniform {σ : ℕ × ℕ → ℝ} {a : PolyCoef} {U : ℝ}
    (ha : InBox σ (fun _ => U) a) (hU : 0 ≤ U) (p : ℕ × ℕ)
    {τ : ℝ} (hτ : ∀ q ∈ polyOrders, polyRank q < polyRank p → τ ≤ σ q) :
    InBox (fun _ => τ) (fun _ => U) (before a p) :=
  prefix_box ha (fun _ _ => hU) p hτ hU (fun _ _ _ => le_rfl)

theorem triangular_comparison (𝒞 : StepClass) (n ℓ₀ Λ : ℕ) (c' : ℝ)
    (σ τ : ℕ × ℕ → ℝ) (τmin δ : ℝ)
    (hRates : PrefixRates σ τ) (hmin : ∀ p ∈ polyOrders, τmin ≤ σ p)
    (hMap : ∀ p ∈ polyOrders, MapBoundsAt 𝒞 n ℓ₀ Λ c' (τ p) (σ p))
    (hAll : MapBoundsAt 𝒞 n ℓ₀ Λ c' τmin δ)
    (hHalf : HalfAt 𝒞 n ℓ₀ Λ σ) (hFormula : DiagonalFormulaAt 𝒞 n ℓ₀ Λ σ)
    (hDiag : DiagonalComparisonAt 𝒞 n ℓ₀ Λ σ c') :
    FormalStepComparison 𝒞 n ℓ₀ Λ c' σ (fun sym sym' _ => sym = sym') := by
  intro U hU
  have hMp (p : polyOrders) := hMap p.val p.property U hU
  choose L hLpos hL using hMp
  obtain ⟨Lall,hLall,hAllU⟩ := hAll U hU
  obtain ⟨D,hD,hDU⟩ := hDiag U hU
  let K := 1+Lall+D+∑ p : polyOrders,L p
  have hsum : 0 ≤ ∑ p : polyOrders,L p :=
    Finset.sum_nonneg fun p _ => (hLpos p).le
  have hK : 0 < K := by
    change 0 < 1+Lall+D+∑ p : polyOrders,L p
    linarith
  have hKL (p : polyOrders) : L p+D ≤ K := by
    have hh := Finset.single_le_sum (fun p _ => (hLpos p).le) (Finset.mem_univ p)
    change L p+D ≤ 1+Lall+D+∑ p : polyOrders,L p
    linarith
  have hKall : Lall ≤ K := by
    change Lall ≤ 1+Lall+D+∑ p : polyOrders,L p
    linarith
  refine ⟨K,hK,?_⟩
  intro g sym sym' hℓ hΛ O O' κ κ' C C' ε ε' ε₁ ε₁' hO hO'
    a a' t N hsym ha ha' ht hdiff hdiffA
  subst sym'
  have hN q hq := bound_nonneg (hdiffA q hq)
  let R := fun O a => boxOutput 𝒞 n g sym O a
  dsimp only
  rw [boxInput_eq,boxInput_eq]
  change (∀ p ∈ polyOrders, FamilyLe (σ p) _ ((R O a).poly p.1 p.2-
    (R O' a').poly p.1 p.2)) ∧ |(R O a).α-(R O' a').α|+
      |(R O a).ζ-(R O' a').ζ| ≤ _
  constructor
  · intro p hp
    let b := replaceSlot a a' p
    let S := t+∑ q ∈ polyOrders.filter (fun q => polyRank q < polyRank p), N q
    have hS : 0 ≤ S := add_nonneg ht (Finset.sum_nonneg fun q hq => hN q
      (Finset.mem_filter.mp hq).1)
    have htS : t ≤ S := le_add_of_nonneg_right (Finset.sum_nonneg fun q hq =>
      hN q (Finset.mem_filter.mp hq).1)
    have hb := replaceSlot_box ha ha' p
    have hpa := before_box ha (fun _ _ => hU.le) p
    have hpa' := before_box ha' (fun _ _ => hU.le) p
    have hAeq : ∀ q ∈ polyOrders, polyRank q < polyRank p → a q.1 q.2 = b q.1 q.2 := by
      intro q _ hq
      exact (replaceSlot_eq a a' (fun he => (Nat.lt_irrefl _) (he ▸ hq))).symm
    have hHalf' := hHalf g sym hℓ hΛ O κ C ε ε' hO U a b ha hb p hp hAeq (N p)
      (by simpa only [b,replaceSlot_at,Pi.sub_apply] using hdiffA p hp)
    have hFb := hFormula g sym hℓ hΛ O κ C ε ε' hO U b (before a p) hb hpa p hp
      (fun q hq hlt => by rw [before_eq a hlt,← hAeq q hq hlt])
    have hFa' := hFormula g sym hℓ hΛ O' κ' C' ε₁ ε₁' hO' U a' (before a' p)
      ha' hpa' p hp (fun q _ hlt => (before_eq a' hlt).symm)
    rw [show b p.1 p.2 = a' p.1 p.2 from replaceSlot_at ..,before_zero,sub_zero] at hFb
    rw [before_zero,sub_zero] at hFa'
    have hprefa := prefix_box_uniform ha hU.le p (hRates p hp)
    have hprefa' := prefix_box_uniform ha' hU.le p (hRates p hp)
    have hP := ((hL ⟨p,hp⟩) g sym hℓ hΛ O κ C ε ε' hO (before a p) hprefa).2.2
      O' κ' C' ε₁ ε₁' hO' (before a' p) S hS hprefa' (smallOn_bound_mono hdiff htS)
      (before_diff_box hdiffA p (hRates p hp) ht)
    have hPref := hP.1 p hp
    rw [boxInput_eq,boxInput_eq] at hPref
    have hDiag' := hDU g sym hℓ hΛ O O' κ κ' C C' ε ε' ε₁ ε₁' hO hO' p hp
      (a' p.1 p.2) t (ha' p hp) ht hdiff
    have he : (R O a).poly p.1 p.2-(R O' a').poly p.1 p.2 =
        ((R O a).poly p.1 p.2-(R O b).poly p.1 p.2) +
        ((R O (before a p)).poly p.1 p.2-(R O' (before a' p)).poly p.1 p.2) +
        (diagonalFamily 𝒞 n g sym O p (a' p.1 p.2)-
          diagonalFamily 𝒞 n g sym O' p (a' p.1 p.2)) := by
      rw [← hFb,← hFa']
      dsimp [R]
      abel
    rw [he]
    apply bound_mono (bound_add (bound_add hHalf' hPref) hDiag')
    have hsum : L ⟨p,hp⟩*S+D*t ≤ K*S := by
      calc
        _ ≤ L ⟨p,hp⟩*S+D*S := add_le_add_right (mul_le_mul_of_nonneg_left htS hD.le) _
        _ = (L ⟨p,hp⟩+D)*S := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hKL _) hS
    dsimp [S] at hsum ⊢
    linarith
  · have hfull (a : PolyCoef) (h : InBox σ (fun _ => U) a) :
      InBox (fun _ => τmin) (fun _ => U) a := fun p hp => bound_rate_mono (h p hp) (hmin p hp)
    let S := t+∑ q ∈ polyOrders, N q
    have hS : 0 ≤ S := add_nonneg ht (Finset.sum_nonneg hN)
    have htS : t ≤ S := le_add_of_nonneg_right (Finset.sum_nonneg hN)
    have hdiff' : InBox (fun _ => τmin) (fun _ => S) (a-a') := by
      intro p hp
      exact bound_mono (bound_rate_mono (hdiffA p hp) (hmin p hp))
        ((Finset.single_le_sum hN hp).trans (by dsimp [S]; linarith))
    have hs := (hAllU g sym hℓ hΛ O κ C ε ε' hO a (hfull a ha)).2.2 O' κ' C' ε₁ ε₁' hO'
      a' S hS (hfull a' ha') (smallOn_bound_mono hdiff htS) hdiff'
    rw [boxInput_eq,boxInput_eq] at hs
    exact hs.2.trans (mul_le_mul_of_nonneg_right hKall hS)

end SigmaModel.FormalContraction
