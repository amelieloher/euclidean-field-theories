module

public import SigmaModel.Proofs.Step.FormalContraction.Triangular

/-!
# Choice of rates and invariant family bounds
L1943–L1944, L1986 and L6853–L6857. The five bounds are chosen successively.
-/

public section

namespace SigmaModel.FormalContraction

open Classical

private def byRank (a b c d e : ℝ) (p : ℕ × ℕ) : ℝ :=
  if polyRank p = 0 then a else if polyRank p = 1 then b else
    if polyRank p = 2 then c else if polyRank p = 3 then d else e

private theorem rank_cases {p : ℕ × ℕ} (hp : p ∈ polyOrders) :
    p = (1,2) ∨ p = (1,1) ∨ p = (2,3) ∨ p = (2,2) ∨ p = (2,1) := by
  simpa only [polyOrders,Finset.mem_insert,Finset.mem_singleton] using hp

theorem select_rates (𝒞 : StepClass) (n ℓ₀ Λ : ℕ) (c' s : ℝ) (hs : 0 < s)
    (hMap : ∀ τ : ℝ, 0 < τ → ∃ δ : ℝ, 0 < δ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ δ →
      MapBoundsAt 𝒞 n ℓ₀ Λ c' τ σ) :
    ∃ (σ τ : ℕ × ℕ → ℝ) (τmin δ : ℝ), (∀ p, 0 < σ p ∧ σ p ≤ s) ∧
      FormalRatesDecrease σ ∧ PrefixRates σ τ ∧ (∀ p ∈ polyOrders, τmin ≤ σ p) ∧
      (∀ p ∈ polyOrders, MapBoundsAt 𝒞 n ℓ₀ Λ c' (τ p) (σ p)) ∧
      MapBoundsAt 𝒞 n ℓ₀ Λ c' τmin δ := by
  obtain ⟨d0,hd0,h0⟩ := hMap 1 one_pos
  let s0 := min s d0 / 2
  have hs0 : 0 < s0 := div_pos (lt_min hs hd0) (by norm_num)
  have hs0s : s0 ≤ s := by
    dsimp [s0]
    linarith [min_le_left s d0]
  have hs0d : s0 ≤ d0 := by dsimp [s0]; linarith [min_le_right s d0]
  obtain ⟨d1,hd1,h1⟩ := hMap s0 hs0
  let s1 := min s0 d1 / 2
  have hs1 : 0 < s1 := div_pos (lt_min hs0 hd1) (by norm_num)
  have h10 : s1 < s0 := by dsimp [s1]; linarith [min_le_left s0 d1]
  have hs1d : s1 ≤ d1 := by dsimp [s1]; linarith [min_le_right s0 d1]
  obtain ⟨d2,hd2,h2⟩ := hMap s1 hs1
  let s2 := min s1 d2 / 2
  have hs2 : 0 < s2 := div_pos (lt_min hs1 hd2) (by norm_num)
  have h21 : s2 < s1 := by dsimp [s2]; linarith [min_le_left s1 d2]
  have hs2d : s2 ≤ d2 := by dsimp [s2]; linarith [min_le_right s1 d2]
  obtain ⟨d3,hd3,h3⟩ := hMap s2 hs2
  let s3 := min s2 d3 / 2
  have hs3 : 0 < s3 := div_pos (lt_min hs2 hd3) (by norm_num)
  have h32 : s3 < s2 := by dsimp [s3]; linarith [min_le_left s2 d3]
  have hs3d : s3 ≤ d3 := by dsimp [s3]; linarith [min_le_right s2 d3]
  obtain ⟨d4,hd4,h4⟩ := hMap s3 hs3
  let s4 := min s3 d4 / 2
  have hs4 : 0 < s4 := div_pos (lt_min hs3 hd4) (by norm_num)
  have h43 : s4 < s3 := by dsimp [s4]; linarith [min_le_left s3 d4]
  have hs4d : s4 ≤ d4 := by dsimp [s4]; linarith [min_le_right s3 d4]
  obtain ⟨d,hd,h⟩ := hMap s4 hs4
  refine ⟨byRank s0 s1 s2 s3 s4,byRank 1 s0 s1 s2 s3,s4,d,?_,?_,?_,?_,?_,h d hd le_rfl⟩
  · intro p
    unfold byRank
    split_ifs <;> constructor <;> linarith
  · intro p hp q hq hlt
    rcases rank_cases hp with rfl|rfl|rfl|rfl|rfl <;>
      rcases rank_cases hq with rfl|rfl|rfl|rfl|rfl <;>
      norm_num [polyRank] at hlt <;> norm_num [polyRank,byRank] <;> linarith
  · intro p hp q hq hlt
    rcases rank_cases hp with rfl|rfl|rfl|rfl|rfl <;>
      rcases rank_cases hq with rfl|rfl|rfl|rfl|rfl <;>
      norm_num [polyRank] at hlt <;> norm_num [polyRank,byRank] <;> linarith
  · intro p hp
    rcases rank_cases hp with rfl|rfl|rfl|rfl|rfl <;>
      norm_num [polyRank,byRank] <;> linarith
  · intro p hp
    rcases rank_cases hp with rfl|rfl|rfl|rfl|rfl
    · exact h0 s0 hs0 hs0d
    · exact h1 s1 hs1 hs1d
    · exact h2 s2 hs2 hs2d
    · exact h3 s3 hs3 hs3d
    · exact h4 s4 hs4 hs4d

private theorem choose_bounds (M : (ℕ × ℕ) → ℝ → ℝ)
    (hM : ∀ p, ∀ U : ℝ, 0 < U → 0 < M p U) :
    ∃ A : ℕ × ℕ → ℝ, (∀ p, 0 ≤ A p) ∧ ∀ p ∈ polyOrders,
      A p = 2*M p (1+∑ q ∈ polyOrders.filter (fun q => polyRank q < polyRank p), A q) := by
  let A0 := 2*M (1,2) 1
  have h0 : 0 ≤ A0 := by dsimp [A0]; linarith [hM (1,2) 1 one_pos]
  let A1 := 2*M (1,1) (1+A0)
  have h1 : 0 ≤ A1 := by dsimp [A1]; linarith [hM (1,1) (1+A0) (by linarith)]
  let A2 := 2*M (2,3) (1+A0+A1)
  have h2 : 0 ≤ A2 := by dsimp [A2]; linarith [hM (2,3) (1+A0+A1) (by linarith)]
  let A3 := 2*M (2,2) (1+A0+A1+A2)
  have h3 : 0 ≤ A3 := by dsimp [A3]; linarith [hM (2,2) (1+A0+A1+A2) (by linarith)]
  let A4 := 2*M (2,1) (1+A0+A1+A2+A3)
  have h4 : 0 ≤ A4 := by dsimp [A4]; linarith [hM (2,1) (1+A0+A1+A2+A3) (by linarith)]
  refine ⟨byRank A0 A1 A2 A3 A4,?_,?_⟩
  · intro p
    unfold byRank
    split_ifs <;> assumption
  · intro p hp
    have he0 : polyOrders.filter (fun q => polyRank q < polyRank (1,2)) = ∅ := by decide
    have he1 : polyOrders.filter (fun q => polyRank q < polyRank (1,1)) = {(1,2)} := by decide
    have he2 : polyOrders.filter (fun q => polyRank q < polyRank (2,3)) =
      {(1,2),(1,1)} := by decide
    have he3 : polyOrders.filter (fun q => polyRank q < polyRank (2,2)) =
      {(1,2),(1,1),(2,3)} := by decide
    have he4 : polyOrders.filter (fun q => polyRank q < polyRank (2,1)) =
      {(1,2),(1,1),(2,3),(2,2)} := by decide
    rcases rank_cases hp with rfl|rfl|rfl|rfl|rfl <;>
      simp only [he0,he1,he2,he3,he4,Finset.sum_empty,Finset.sum_singleton] <;>
      norm_num [byRank,polyRank,Finset.sum_insert] <;>
      first
      | rfl
      | (dsimp only [A0,A1,A2,A3,A4]; congr 2; ring)

theorem invariant_box (𝒞 : StepClass) (n ℓ₀ Λ : ℕ) (c' : ℝ)
    (σ τ : ℕ × ℕ → ℝ) (τmin δ : ℝ) (hσ : ∀ p, 0 < σ p)
    (hDecrease : FormalRatesDecrease σ) (hRates : PrefixRates σ τ)
    (hmin : ∀ p ∈ polyOrders, τmin ≤ σ p)
    (hMap : ∀ p ∈ polyOrders, MapBoundsAt 𝒞 n ℓ₀ Λ c' (τ p) (σ p))
    (hAll : MapBoundsAt 𝒞 n ℓ₀ Λ c' τmin δ)
    (hHalf : HalfAt 𝒞 n ℓ₀ Λ σ)
    (hCompare : FormalStepComparison 𝒞 n ℓ₀ Λ c' σ (fun sym sym' _ => sym = sym')) :
    ∃ (A : ℕ × ℕ → ℝ) (K : ℝ), (∀ p, 0 < σ p ∧ 0 ≤ A p) ∧ 0 < K ∧
      FormalRatesDecrease σ ∧
      FormalStepComparison 𝒞 n ℓ₀ Λ c' σ (fun sym sym' _ => sym = sym') ∧
      ∀ (g : StepGrid) (sym : Finset (Bool × Bool × Bool)), ℓ₀ ≤ g.side → g.side ≤ Λ →
        ∀ (O : StepOps Lattice Lattice) (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ)
          (ε ε' : EdgeCoef), O.IsAdapted 𝒞 g sym κ C ε ε' → ∀ a : PolyCoef, InBox σ A a →
          let R := formalStep (formalInput n 𝒞.c₀ sym g O a Periods.plane Periods.plane)
          InBox σ A R.poly ∧ |R.d₂| + |R.d₄| + |R.α| + |R.ζ| ≤ K ∧
          ∀ (O₁ : StepOps Lattice Lattice) (κ₁ : Lattice → ℝ) (C₁ : Lattice → Lattice → ℝ)
            (ε₁ ε₁' : EdgeCoef), O₁.IsAdapted 𝒞 g sym κ₁ C₁ ε₁ ε₁' →
            ∀ (a₁ : PolyCoef) (t : ℝ) (N : ℕ × ℕ → ℝ), InBox σ A a₁ → 0 ≤ t →
              (O.sub O₁).SmallOn g Periods.plane Periods.plane c' t → InBox σ N (a-a₁) →
              let R₁ := formalStep (formalInput n 𝒞.c₀ sym g O₁ a₁ Periods.plane Periods.plane)
              (∀ p ∈ polyOrders, FamilyLe (σ p) (N p / 2 + K * (t +
                  ∑ q ∈ polyOrders.filter fun q => polyRank q < polyRank p, N q))
                (R.poly p.1 p.2 - R₁.poly p.1 p.2)) ∧
              |R.α - R₁.α| + |R.ζ - R₁.ζ| ≤ K * (t + ∑ q ∈ polyOrders, N q) := by
  have hM (p : ℕ × ℕ) (U : ℝ) (hU : 0 < U) : ∃ M : ℝ, 0 < M ∧
      ∀ hp : p ∈ polyOrders, ∀ (g : StepGrid) (sym : Finset (Bool × Bool × Bool)),
      ℓ₀ ≤ g.side → g.side ≤ Λ → ∀ (O : StepOps Lattice Lattice) (κ : Lattice → ℝ)
        (C : Lattice → Lattice → ℝ) (ε ε' : EdgeCoef), O.IsAdapted 𝒞 g sym κ C ε ε' →
        ∀ a : PolyCoef, InBox (fun _ => τ p) (fun _ => U) a →
          FamilyLe (σ p) M ((boxOutput 𝒞 n g sym O a).poly p.1 p.2) := by
    by_cases hp : p ∈ polyOrders
    · obtain ⟨L,hL,hB⟩ := hMap p hp U hU
      refine ⟨L,hL,?_⟩
      intro _ g sym hℓ hΛ O κ C ε ε' hO a ha
      have hh := (hB g sym hℓ hΛ O κ C ε ε' hO a ha).1 p hp
      rw [boxInput_eq] at hh
      exact hh
    · exact ⟨1,one_pos,fun h => False.elim (hp h)⟩
  let M := fun p U => if h : 0 < U then (hM p U h).choose else 1
  have hMpos (p : ℕ × ℕ) (U : ℝ) (hU : 0 < U) : 0 < M p U := by
    simp only [M,dite_eq_left hU]
    exact (hM p U hU).choose_spec.1
  obtain ⟨A,hA,hAE⟩ := choose_bounds M hMpos
  let U := 1+∑ p ∈ polyOrders,A p
  have hU : 0 < U := by
    dsimp [U]
    linarith [Finset.sum_nonneg (s := polyOrders) fun p _ => hA p]
  have hAU : ∀ a, InBox σ A a → InBox σ (fun _ => U) a := by
    intro a ha p hp
    apply bound_mono (ha p hp)
    exact (Finset.single_le_sum (fun q _ => hA q) hp).trans (by dsimp [U]; linarith)
  obtain ⟨L,hL,hB⟩ := hAll U hU
  obtain ⟨J,hJ,hComp⟩ := hCompare U hU
  let K := max L J
  refine ⟨A,K,fun p => ⟨hσ p,hA p⟩,hL.trans_le (le_max_left _ _),hDecrease,hCompare,?_⟩
  intro g sym hℓ hΛ O κ C ε ε' hO a ha
  dsimp only
  constructor
  · intro p hp
    let V := 1+∑ q ∈ polyOrders.filter (fun q => polyRank q < polyRank p), A q
    have hV : 0 < V := by
      dsimp [V]
      linarith [Finset.sum_nonneg (s := polyOrders.filter fun q => polyRank q < polyRank p)
        fun q _ => hA q]
    have ha' := before_box ha (fun p _ => hA p) p
    have hpref := prefix_box ha (fun p _ => hA p) p (hRates p hp) hV.le
      (fun q hq hlt => (Finset.single_le_sum (fun q _ => hA q)
        (Finset.mem_filter.mpr ⟨hq,hlt⟩)).trans (by dsimp [V]; linarith))
    have hP := (hM p V hV).choose_spec.2 hp g sym hℓ hΛ O κ C ε ε' hO (before a p) hpref
    have he : (hM p V hV).choose = M p V := by simp [M,hV]
    rw [he] at hP
    have hD := hHalf g sym hℓ hΛ O κ C ε ε' hO U a (before a p)
      (hAU a ha) (hAU _ ha') p hp (fun q _ hlt => (before_eq a hlt).symm) (A p)
      (by rw [before_zero,sub_zero]; exact ha p hp)
    rw [boxInput_eq]
    change FamilyLe (σ p) (A p) ((boxOutput 𝒞 n g sym O a).poly p.1 p.2)
    have hsum := bound_add hD hP
    rw [sub_add_cancel] at hsum
    exact bound_mono hsum (by have hh := hAE p hp; change A p = 2*M p V at hh; linarith)
  · have hf : InBox (fun _ => τmin) (fun _ => U) a :=
      fun p hp => bound_rate_mono (hAU a ha p hp) (hmin p hp)
    refine ⟨(hB g sym hℓ hΛ O κ C ε ε' hO a hf).2.1.trans (le_max_left _ _),?_⟩
    intro O' κ' C' ε₁ ε₁' hO' a' t N ha' ht hdiff hdiffA
    have h := hComp g sym sym hℓ hΛ O O' κ κ' C C' ε ε' ε₁ ε₁' hO hO'
      a a' t N rfl (hAU a ha) (hAU a' ha') ht hdiff hdiffA
    have hN q hq := bound_nonneg (hdiffA q hq)
    refine ⟨fun p hp => bound_mono (h.1 p hp) ?_,h.2.trans ?_⟩
    · exact add_le_add_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (add_nonneg ht (Finset.sum_nonneg fun q hq => hN q (Finset.mem_filter.mp hq).1))) _
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg ht (Finset.sum_nonneg hN))

end SigmaModel.FormalContraction
