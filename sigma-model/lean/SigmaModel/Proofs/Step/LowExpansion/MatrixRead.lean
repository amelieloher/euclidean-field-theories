module

public import SigmaModel.Proofs.Step.LowExpansion.HighParts
public import SigmaModel.Proofs.Tools.TorusDist.Distance
public import SigmaModel.Proofs.Obs.Energy.PrecisionKernel
public import SigmaModel.Defs.Exp.Terms

/-! Restriction of the short radial and tangent products to a finite window (L2040–L2055). -/

@[expose] public section

namespace SigmaModel.LowExpansionAux

open Classical

/-- Self-distance in a period group. -/
theorem periods_dist_self {G : Type} [AddCommGroup G] (T : Periods G) (x : G) :
    T.dist x x = 0 :=
  le_antisymm ((ObsEnergy.dist_le T (z := 0) (by simp)).trans (by simp [euclNorm]))
    (ObsEnergy.dist_nonneg T x x)

/-- A sum with support in a finite restriction is its sum over subtype indices. -/
theorem tsum_eq_subtype_sum {J A : Type} [AddCommMonoid A] [TopologicalSpace A]
    [T2Space A] [ContinuousAdd A] (S : Finset J) (f : J → A) (h : ∀ j ∉ S, f j = 0) :
    (∑' j, f j) = ∑ j : S, f j := by
  rw [tsum_eq_sum h]
  exact (Finset.sum_attach S f).symm

namespace FormalInput

variable {X X' : Type} [AddCommGroup X] [AddCommGroup X'] {n : ℕ}
  (I : SigmaModel.FormalInput X X') (φ : Leg X X' → Amb n) (t : ℝ)
  (S : Finset X)

noncomputable def restrictedC : Matrix S S ℝ := fun x y => I.ops.cov x y

noncomputable def restrictedH : Matrix S S ℝ := fun x y => I.prec x y

noncomputable def restrictedN : Matrix S S ℝ := fun x y => pathRadial I φ x y t

noncomputable def restrictedMixed (U : X → ℝ → Amb n) (w : S) : ℝ :=
  ∑ x : S, I.prec x w • inner ℝ (pathRef I φ w t) (U x t)

/-- All sites at most five kernel links from the first argument fit into the matrix window. -/
structure MatrixReadDomain (o : X) (ρ : ℝ) : Prop where
  nonneg : 0 ≤ ρ
  region : ∀ y, I.fine.dist o y ≤ 5*ρ → y ∈ S
  cov : ∀ x y, I.ops.cov x y ≠ 0 → I.fine.dist x y ≤ ρ
  prec : ∀ x y, I.prec x y ≠ 0 → I.fine.dist x y ≤ ρ

variable {I S} {o : X} {ρ : ℝ} (D : MatrixReadDomain I S o ρ)

include D in
theorem covRadial_read (a b : S) (ha : I.fine.dist o a ≤ 4*ρ) :
    (restrictedC I S * restrictedN I φ t S) a b = pathCovRadial I φ a b t := by
  rw [Matrix.mul_apply]
  unfold restrictedC restrictedN pathCovRadial
  symm
  apply tsum_eq_subtype_sum S
  intro z hz
  have hc : I.ops.cov a z = 0 := by
    by_contra hn
    apply hz
    apply D.region
    exact (Tools.dist_triangle I.fine o a z).trans (by linarith [D.cov a z hn])
  simp [hc]

include D in
theorem covRadial_near {a b : X} (h : pathCovRadial I φ a b t ≠ 0) :
    I.fine.dist a b ≤ 2*ρ := by
  by_contra! hn
  apply h
  have hz (z : X) : I.ops.cov a z = 0 ∨ I.prec z b = 0 := by
    by_cases hc : I.ops.cov a z = 0
    · exact Or.inl hc
    · right
      by_contra hp
      have h' := (Tools.dist_triangle I.fine a z b).trans
        (add_le_add (D.cov a z hc) (D.prec z b hp))
      linarith
  exact congrFun (covRadial_zero I φ hz).1 t

include D in
theorem restrictedMixed_read (U : X → ℝ → Amb n) (a : S)
    (ha : I.fine.dist o a ≤ 4*ρ) :
    restrictedMixed I φ t S U a = pathMixed I φ U a t := by
  unfold restrictedMixed pathMixed
  symm
  apply tsum_eq_subtype_sum S
  intro z hz
  have hp : I.prec z a = 0 := by
    by_contra hn
    apply hz
    apply D.region
    have hdist := D.prec z a hn
    rw [Tools.dist_symm] at hdist
    exact (Tools.dist_triangle I.fine o a z).trans (by linarith)
  simp [hp]

include D in
theorem trace_read (x : S) (hx : (x : X) = o) :
    (restrictedC I S * restrictedN I φ t S) x x = pathCovRadial I φ o o t ∧
    ((restrictedC I S * restrictedN I φ t S)^2) x x = traceHigh I φ o t := by
  have hxx : I.fine.dist o (x : X) ≤ 4*ρ := by
    rw [hx]
    rw [periods_dist_self]
    linarith [D.nonneg]
  refine ⟨by rw [covRadial_read φ t D x x hxx,hx],?_⟩
  rw [pow_two,Matrix.mul_apply,traceHigh]
  have he : (∑' z, pathCovRadial I φ o z t * pathCovRadial I φ z o t) =
      ∑ z : S, pathCovRadial I φ o z t * pathCovRadial I φ z o t := by
    apply tsum_eq_subtype_sum S
    intro z hz
    have h0 : pathCovRadial I φ o z t = 0 := by
      by_contra hn
      exact hz (D.region z ((covRadial_near φ t D hn).trans (by linarith [D.nonneg])))
    simp [h0]
  rw [he]
  apply Finset.sum_congr rfl
  intro z _
  rw [covRadial_read φ t D x z hxx,hx]
  by_cases hz : pathCovRadial I φ o z t = 0
  · simp [hz]
  · have hd := covRadial_near φ t D hz
    rw [covRadial_read φ t D z x (hd.trans (by linarith [D.nonneg])),hx]

end FormalInput

end SigmaModel.LowExpansionAux
