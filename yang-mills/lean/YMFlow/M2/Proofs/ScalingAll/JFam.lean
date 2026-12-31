module

public import YMFlow.M2.Statements.Linear
public import YMFlow.M1.Statements.Gauss

/-!
# l.scaling: the kernels `J_{m,j}`, `m ≤ ∞`, as one family

The index `Idx p = ℕ ⊕ {K_∞}`: `jm (inl m) j = J_{m,j}` (M1 `Jmulti`), `jm (inr K∞) j = J_∞^j` (S6 `Jinfj`),
the single steps `Js` and the forms `Kc` whose minimiser maps they are. With KmAll and Fluctuation: all `Kc`
are in one class (e.class), so the single steps decay uniformly; LiftAll gives `BodyOf` for every `jm i j`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

/-- The index of the families: a finite `m` or a limit `K_∞`. -/
abbrev Idx (p : BlockParams) : Type := ℕ ⊕ {K : Kern // IsKinf p K}

/-- The forms of the single steps: `K_{m+n}`, or `K_∞`. -/
def Kc (p : BlockParams) : Idx p → ℕ → Kern
  | .inl m, n => Kseq p (m + n)
  | .inr K, _ => K.1

/-- The single steps `J_{m+n}`, or `J_∞`. -/
def Js (p : BlockParams) (i : Idx p) (n : ℕ) : Kern := (Kc p i n).jmap p

/-- The composed kernels `J_{m,j}`, or `J_∞^j`. -/
def jm (p : BlockParams) : Idx p → ℕ → Kern
  | .inl m, j => Jmulti p m j
  | .inr K, j => Jinfj p K.1 j

theorem jm_zero (p : BlockParams) (i : Idx p) : jm p i 0 = Kern.idK := by
  cases i <;> rfl

theorem jm_succ (p : BlockParams) (i : Idx p) (j : ℕ) : jm p i (j + 1) = (jm p i j).comp (Js p i j) := by
  cases i <;> rfl

theorem mem_JFam_iff {p : BlockParams} {j : ℕ} {J : Kern} :
    J ∈ YMFlow.M2.ScalingAll.JFam p j ↔ ∃ i : Idx p, J = jm p i j := by
  constructor
  · rintro (⟨m, rfl⟩ | ⟨K, hK, rfl⟩)
    · exact ⟨.inl m, rfl⟩
    · exact ⟨.inr ⟨K, hK⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    cases i with
    | inl m => exact Or.inl ⟨m, rfl⟩
    | inr K => exact Or.inr ⟨K.1, K.2, rfl⟩

/-- The forms `K_m` (or `K_∞`) of the long step: `Km i = Kc i 0`, `Kmj i j = Kc i j`. -/
theorem lift_body {N : ℕ} {ε : ℝ} {K : Construction N ε} (hL : YMFlow.M2.LiftAll.Stmt N ε K) :
    ∃ cL CL : ℝ, 0 < cL ∧ 0 < CL ∧ ∀ (i : Idx K.params) (j : ℕ),
      YMFlow.M2.LiftAll.BodyOf K.params cL CL (Kc K.params i 0) (Kc K.params i j) (jm K.params i j) j := by
  obtain ⟨c, C, hc, hC, h⟩ := hL
  refine ⟨c, C, hc, hC, fun i j => ?_⟩
  cases i with
  | inl m => simpa [Kc, jm] using (h j).1 m
  | inr Ki => exact (h j).2 Ki.1 Ki.2

/-- All forms `Kc i n` lie in one class (e.class) `(η, ν)` (KmAll (i)-(ii), (iv)). -/
theorem class_all {N : ℕ} {ε : ℝ} {K : Construction N ε} (hKm : YMFlow.M2.KmAll.Stmt N ε K) :
    ∃ η ν : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < ν ∧ ∀ (i : Idx K.params) (n : ℕ), InClass η ν (Kc K.params i n) := by
  obtain ⟨-, -, c, ν, C, hc, hc1, hν, -, hm, -, ⟨G, hG⟩, hinf⟩ := hKm
  refine ⟨c, ν, hc, hc1, hν, fun i n => ?_⟩
  cases i with
  | inl m => exact ((hm (m + n) 0).1).2.1
  | inr Ki => exact ((hinf Ki.1 G Ki.2 hG).1).2.1

/-- Uniform decay of the single steps (Fluctuation (i) on the class of `class_all`). -/
theorem single_decay {N : ℕ} {ε : ℝ} {K : Construction N ε} (hKm : YMFlow.M2.KmAll.Stmt N ε K)
    (hFl : YMFlow.Fluctuation.Stmt N ε K) :
    ∃ c0 C0 : ℝ, 0 < c0 ∧ 0 < C0 ∧ ∀ (i : Idx K.params) (n : ℕ) (e f : Link ℤ),
      |Js K.params i n e f| ≤ C0 * Real.exp (-(c0 * (pdist e.1 (coarseZ K.params.b f.1) : ℝ))) := by
  obtain ⟨η, ν, hη, hη1, hν, hcl⟩ := class_all hKm
  obtain ⟨c, C, hc, hB⟩ := hFl η ν hη hη1 hν
  refine ⟨c, max C 1, hc, lt_of_lt_of_le one_pos (le_max_right _ _), fun i n e f => ?_⟩
  refine ((hB _ (hcl i n)).1.2.2.2.2.1 e f).trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

end YMFlow.M2.Proofs.ScalingAll
