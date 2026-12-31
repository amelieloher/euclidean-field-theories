module

public import SigmaModel.Statements.Bg.Sphere.Rotations

/-!
# b.rotation-calculus

Ordered words of rotation derivatives against successive flows and against derivatives along one exponential.
-/

@[expose] public section


namespace SigmaModel.Bg

/-- Successive site rotations. The head of the word moves the configuration first. -/
noncomputable def rotFlow {ι : Type*} [DecidableEq ι] {n : ℕ} :
    (w : List (ι × (Amb n →L[ℝ] Amb n))) → (Fin w.length → ℝ) → (ι → Amb n) → ι → Amb n
  | [], _, q => q
  | (x, A) :: w, a, q =>
      rotFlow w (fun j => a j.succ) (Function.update q x (NormedSpace.exp (a 0 • A) (q x)))

/-- The mixed derivative of successive site rotations at time zero is the ordered word, with the head first; at any
time it is a word with conjugated letters (L3002–L3021, L4100). -/
def RotWordFlow.Stmt : Prop :=
  ∀ {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (w : List (ι × (Amb n →L[ℝ] Amb n))) (F : (ι → Amb n) → E) (q : ι → Amb n),
    (∀ c ∈ w, SpinSkew c.2) →
    (ContDiff ℝ w.length F →
      iteratedFDeriv ℝ w.length (fun a => F (rotFlow w a q)) 0 (fun j => Pi.single j 1) =
        rotWord w F q) ∧
    ∀ (m : ℕ), ContDiff ℝ m F → ∀ (a : Fin w.length → ℝ) (j : Fin m → Fin w.length),
      ∃ w' : List (ι × (Amb n →L[ℝ] Amb n)), w'.length = m ∧
        (∀ c ∈ w', SpinSkew c.2 ∧ ∃ i, c.1 = (w.get (j i)).1 ∧ ‖c.2‖ = ‖(w.get (j i)).2‖) ∧
        iteratedFDeriv ℝ m (fun a => F (rotFlow w a q)) a (fun i => Pi.single (j i) 1) =
          rotWord w' F (rotFlow w a q)

/-- Ordered words from the mixed derivatives in the norm of the smooth errors, where all sites move
(L1074–L1078, L3002, L3269). The weight of the paper is `s x = u (1 + dist x o) ^ 8`. -/
def RotWordSymmetric.Stmt : Prop :=
  ∀ r : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
      (n : ℕ) (F : (ι → Amb n) → E) (q : ι → Amb n) (s : ι → ℝ) (K N : ℝ),
      ContDiffAt ℝ r F q → 1 ≤ K → (∀ x, 0 ≤ s x ∧ s x ≤ K) →
      (∀ m ≤ r, ∀ A : Fin m → ι → Amb n →L[ℝ] Amb n,
        (∀ j x, SpinSkew (A j x) ∧ ‖A j x‖ ≤ s x) →
        ‖iteratedFDeriv ℝ m (fun z : Fin m → ℝ => F (fun x => NormedSpace.exp (∑ j, z j • A j x) (q x))) 0
          (fun j => Pi.single j 1)‖ ≤ N) →
      ∀ w : List (ι × (Amb n →L[ℝ] Amb n)), w.length = r →
        (∀ c ∈ w, SpinSkew c.2 ∧ ‖c.2‖ ≤ s c.1) → ‖rotWord w F q‖ ≤ C * K ^ r * N

end SigmaModel.Bg
