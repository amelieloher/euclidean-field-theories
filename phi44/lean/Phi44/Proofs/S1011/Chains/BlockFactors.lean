module

public import Phi44.Statements.S7b.CumulantBounds
import Phi44.Proofs.S1011.Chains.Factors
import Phi44.Proofs.Foundations.Fnd.Cumul.Basic
import Phi44.Proofs.S7b.Calc.Parameter
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Applying the local factor estimate to a block containing field coordinates
and scalar perturbations (paper lines 3521–3523). -/

open Finset MeasureTheory Real
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

private theorem chains_growth_self {k : ℕ} (r : ℝ) (z : TorusField N)
    (ys : Fin k → TorusSite N) (x : TorusSite N) (hx : ∀ i, ys i = x) :
    Real.exp |z x| ≤ envGrowth r 1 ys z := by
  have hself : torusDist x x = 0 := by simp [torusDist, cdist]
  have hsum : ∑ i, torusDist x (ys i) = 0 := by simp [hx, hself]
  unfold envGrowth
  simp only [Pi.one_apply, one_mul]
  have h := single_le_sum (f := fun a => Real.exp (-r * ∑ i, torusDist a (ys i)) *
    ∑ u, Real.exp (-r * torusDist a u + |z u|))
    (fun a _ => mul_nonneg (Real.exp_nonneg _) (sum_nonneg fun _ _ => Real.exp_nonneg _))
    (mem_univ x)
  rw [hsum, mul_zero, Real.exp_zero, one_mul] at h
  refine le_trans ?_ h
  have hh := single_le_sum (f := fun u => Real.exp (-r * torusDist x u + |z u|))
    (fun _ _ => Real.exp_nonneg _) (mem_univ x)
  simpa only [hself, mul_zero, zero_add] using hh

private theorem chains_coordinate_factor {r p : ℝ} (hp : 1 ≤ p) :
    IsLocalFactor r p 1 (1 : TorusField N) (fun z (ys : Fin 1 → TorusSite N) => z (ys 0)) := by
  classical
  refine ⟨fun ys => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TorusSite N => ℝ) (ys 0)).differentiable,
    by simp, zero_le_one, ?_⟩
  intro i hi z us ys
  simp only [one_ne_zero, ite_false] at hi
  rcases hi with rfl | rfl
  · have hentry : derivEntry 0 (fun ψ : TorusField N => ψ (ys 0)) z us = z (ys 0) :=
      iteratedFDeriv_zero_apply _
    rw [hentry, one_mul]
    refine le_trans ?_ (chains_growth_self r (p • z) _ (ys 0) ?_)
    · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (zero_le_one.trans hp)]
      exact ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)).trans
        (Real.exp_le_exp.mpr (le_mul_of_one_le_left (abs_nonneg _) hp))
    · intro i
      induction i using Fin.addCases with
      | left i => exact i.elim0
      | right i => simp only [Fin.append_right, Fin.fin_one_eq_zero i]
  · have he : derivEntry 1 (fun ψ : TorusField N => ψ (ys 0)) z us =
        (Pi.single (us 0) (1 : ℝ) : TorusField N) (ys 0) := by
      change iteratedFDeriv ℝ 1 (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : TorusSite N => ℝ) (ys 0)) z _ = _
      rw [iteratedFDeriv_one_apply, ContinuousLinearMap.fderiv, ContinuousLinearMap.proj_apply]
    rw [he, one_mul, Pi.single_apply]
    split_ifs with h
    · rw [abs_one]
      refine (Real.one_le_exp (abs_nonneg _)).trans (chains_growth_self r (p • z) _ (ys 0) ?_)
      intro i
      induction i using Fin.addCases with
      | left i => simpa only [Fin.append_left, Fin.fin_one_eq_zero i] using h.symm
      | right i => simp only [Fin.append_right, Fin.fin_one_eq_zero i]
    · rw [abs_zero]
      exact sum_nonneg fun x _ => mul_nonneg (by simpa only [Pi.one_apply, one_mul] using Real.exp_nonneg _)
        (sum_nonneg fun _ _ => Real.exp_nonneg _)

private theorem chains_scaled_coordinate_factor {t : ℕ} (ht : t = 1) {r s : ℝ} (hs : 0 ≤ s)
    (i : Fin t) :
    IsLocalFactor r 1 s (1 : TorusField N) (fun φ (ys : Fin t → TorusSite N) => s * φ (ys i)) := by
  subst t
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  have h := chains_coordinate_factor (N := N) (r := r) (p := 1) le_rfl
  refine ⟨fun ys => (h.differentiable ys).const_mul _, fun h' => (by omega : False).elim, hs, ?_⟩
  intro m hm φ us ys
  have hD : ContDiff ℝ m (fun ψ : TorusField N => ψ (ys 0)) := contDiff_apply ℝ ℝ _
  change |iteratedFDeriv ℝ m (s • (fun ψ : TorusField N => ψ (ys 0))) φ
    (fun j => Pi.single (us j) 1)| ≤ _
  rw [iteratedFDeriv_const_smul_apply (a := s) hD.contDiffAt, smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg hs]
  apply mul_le_mul_of_nonneg_left _ hs
  simpa only [one_mul, derivEntry] using h.bound m hm φ us ys

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- The factor data in a cumulant block, with one index for each contracted field
and zero indices for the perturbations. The envelope keeps the coarse sites of
all contractions and the exact product of sizes. -/
public theorem chains_block_local_bound {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {V : TorusField (b * n) → ℝ} {c r C : ℝ}
    (p : TorusField n) (indexed : ι → Bool)
    (hEst : ∀ (l k : ℕ), l = Fintype.card ι → k = (univ.filter (fun j => indexed j)).card →
      ∀ (n' : Fin l → ℕ) (e : (Σ j, Fin (n' j)) ≃ Fin k) (s : Fin l → ℝ)
      (F : (j : Fin l) → TorusField (b * n) → (Fin (n' j) → TorusSite (b * n)) → ℝ)
      (A : Fin k → Matrix (TorusSite (b * n)) (TorusSite n) ℝ),
      (∀ j, IsLocalFactor r 1 (s j) 1 (F j)) →
      (∀ i x y, |A i x y| ≤ exp (-c * torusDist x (scaleSite b y) / b)) →
      ∀ y : Fin k → TorusSite n,
      |jointCumulant (conditionalLaw b V p) (contractedFactor e A y F)| ≤
        C * (∏ j, s j) * envGrowth (cumulantRate c l k) 1 y p)
    (G : ι → TorusField (b * n) → ℝ) (s : ι → ℝ) (hs : ∀ j, 0 ≤ s j)
    (A : ι → Matrix (TorusSite (b * n)) (TorusSite n) ℝ) (y : ι → TorusSite n)
    (hA : ∀ j, indexed j → ∀ x z, |A j x z| ≤ exp (-c * torusDist x (scaleSite b z) / b))
    (hField : ∀ j, indexed j → ∀ φ, G j φ = s j * ∑ x, φ x * A j x (y j))
    (hScalar : ∀ j, ¬indexed j →
      IsLocalFactor r 1 (s j) (1 : TorusField (b * n)) (fun φ (_ : Fin 0 → TorusSite (b * n)) => G j φ))
    (hProb : IsProbabilityMeasure (conditionalLaw b V p))
    (hMom : HasJointMoments (conditionalLaw b V p) G) :
    ∃ ys : Fin (univ.filter (fun j => indexed j)).card → TorusSite n,
      (∀ j, indexed j → ∃ i, ys i = y j) ∧
      |jointCumulant (conditionalLaw b V p) G| ≤
        C * (∏ j, s j) * envGrowth (cumulantRate c (Fintype.card ι) (univ.filter
          (fun j => indexed j)).card) 1 ys p := by
  classical
  let l := Fintype.card ι
  let k := (univ.filter (fun j => indexed j)).card
  let e₀ : Fin l ≃ ι := (Fintype.equivFin ι).symm
  let a (j : Fin l) := if indexed (e₀ j) then 1 else 0
  have hec : Fintype.card (Σ j, Fin (a j)) = k := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, a]
    rw [e₀.sum_comp (fun j => if indexed j then (1 : ℕ) else 0)]
    simp only [k, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  let e : (Σ j, Fin (a j)) ≃ Fin k := Fintype.equivFinOfCardEq hec
  let ys (i : Fin k) := y (e₀ (e.symm i).1)
  let A' (i : Fin k) := A (e₀ (e.symm i).1)
  have heI (j : Fin l) (i : Fin (a j)) : indexed (e₀ j) := by
    by_contra h
    have ha : a j = 0 := by simp only [a, ite_eq_right h]
    exact (Fin.cast ha i).elim0
  have hA' (i x z) : |A' i x z| ≤ exp (-c * torusDist x (scaleSite b z) / b) :=
    hA _ (heI (e.symm i).1 (e.symm i).2) x z
  let s' (j : Fin l) := s (e₀ j)
  let F (j : Fin l) (φ : TorusField (b * n)) (I : Fin (a j) → TorusSite (b * n)) :=
    if h : indexed (e₀ j) then s' j * φ (I ⟨0, by simp only [a, ite_eq_left h]; decide⟩) else G (e₀ j) φ
  have hF (j : Fin l) : IsLocalFactor r 1 (s' j) 1 (F j) := by
    by_cases hj : indexed (e₀ j)
    · have hrank : a j = 1 := ite_eq_left hj
      simpa only [F, dite_eq_left hj] using
        (chains_scaled_coordinate_factor (r := r) hrank (hs (e₀ j)) ⟨0, by rw [hrank]; decide⟩)
    · have hRank : a j = 0 := ite_eq_right hj
      have hh := hScalar _ hj
      refine ⟨fun _ => ?_, fun _ _ => ?_, hs _, ?_⟩
      · simpa only [F, dite_eq_right hj] using hh.differentiable Fin.elim0
      · simpa only [F, dite_eq_right hj] using hh.differentiable_fderiv rfl Fin.elim0
      · intro d hd φ us I
        rw [hRank, ite_eq_left rfl] at hd
        have hcast : envGrowth r (1 : TorusField (b * n)) (Fin.append us I) φ =
            envGrowth r 1 (Fin.append us (Fin.elim0 : Fin 0 → TorusSite (b * n))) φ := by
          unfold envGrowth
          refine sum_congr rfl fun x _ => ?_
          rw [Fin.sum_univ_add, Fin.sum_univ_add]
          have : IsEmpty (Fin (a j)) := by rw [hRank]; infer_instance
          simp only [sum_of_isEmpty, Fin.append_left]
        rw [one_smul, hcast]
        simpa only [one_smul, F, dite_eq_right hj] using hh.bound d (by simpa only [ite_true] using hd) φ us Fin.elim0
  have hFactor : contractedFactor e A' ys F = fun j => G (e₀ j) := by
    funext j φ
    by_cases hj : indexed (e₀ j)
    · have hRank : a j = 1 := ite_eq_left hj
      let i : Fin (a j) := ⟨0, by rw [hRank]; decide⟩
      have : Subsingleton (Fin (a j)) := by rw [hRank]; infer_instance
      let e₁ : (Fin (a j) → TorusSite (b * n)) ≃ TorusSite (b * n) :=
        ⟨fun I => I i, fun x _ => x,
          fun I => funext fun t => congrArg I (Subsingleton.elim _ _), fun _ => rfl⟩
      rw [contractedFactor, contract, ← e₁.symm.sum_comp, hField _ hj]
      simp only [F, dite_eq_left hj, Finset.mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [prod_eq_single i (fun j' _ hne => (hne (Subsingleton.elim _ _)).elim) (by simp)]
      simp only [A', ys, Equiv.symm_apply_apply]
      change (s' j * φ x) * A (e₀ j) x (y (e₀ j)) = _
      ring
    · have hRank : a j = 0 := ite_eq_right hj
      have : IsEmpty (Fin (a j)) := by rw [hRank]; infer_instance
      simp only [contractedFactor, contract, prod_of_isEmpty, mul_one, F, dite_eq_right hj]
      exact Fintype.sum_unique _
  refine ⟨ys, ?_, ?_⟩
  · intro j hj
    let j' := e₀.symm j
    have hRank : a j' = 1 := by simp only [a, j', Equiv.apply_symm_apply, ite_eq_left hj]
    let i : Fin (a j') := ⟨0, by rw [hRank]; decide⟩
    exact ⟨e ⟨j', i⟩, by simp only [ys, Equiv.symm_apply_apply, j', Equiv.apply_symm_apply]⟩
  · have hh := hEst l k rfl rfl a e s' F A' hF hA' ys
    have heq := jointCumulantReindex (TorusField (b * n)) ι (Fin l)
      (conditionalLaw b V p) G e₀ inferInstance hMom
    simpa only [hFactor, heq, s', e₀.prod_comp] using hh

end Phi44.Proofs
