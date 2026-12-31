module

public import Phi44.Statements.S7b.WeightedCumulants
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Scalar energy factors and five block observations

The instantiation of Corollary 7.12 used in paper lines 1467, 1511
and 1513 has scalar energy factors followed by five rank-one factors.
-/

open Filter MeasureTheory Finset
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

private theorem ordFive_growth_self {k : ℕ} (r : ℝ) (z : TorusField N)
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

private theorem ordFive_coordinate_factor {r p : ℝ} (hp : 1 ≤ p) :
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
    refine le_trans ?_ (ordFive_growth_self r (p • z) _ (ys 0) ?_)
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
      refine (Real.one_le_exp (abs_nonneg _)).trans (ordFive_growth_self r (p • z) _ (ys 0) ?_)
      intro i
      induction i using Fin.addCases with
      | left i => simpa only [Fin.append_left, Fin.fin_one_eq_zero i] using h.symm
      | right i => simp only [Fin.append_right, Fin.fin_one_eq_zero i]
    · rw [abs_zero]
      exact sum_nonneg fun x _ => mul_nonneg (by simpa only [Pi.one_apply, one_mul] using Real.exp_nonneg _)
        (sum_nonneg fun _ _ => Real.exp_nonneg _)

private def ordFive_rank (l : ℕ) : Fin (l + 5) → ℕ :=
  Fin.addCases (fun _ : Fin l => 0) (fun _ : Fin 5 => 1)

private theorem ordFive_rank_left {l : ℕ} (j : Fin l) : ordFive_rank l (Fin.castAdd 5 j) = 0 :=
  Fin.addCases_left j

private theorem ordFive_rank_right {l : ℕ} (j : Fin 5) : ordFive_rank l (Fin.natAdd l j) = 1 :=
  Fin.addCases_right j

private noncomputable def ordFive_correspondence (l : ℕ) : (Σ j, Fin (ordFive_rank l j)) ≃ Fin 5 :=
  Equiv.ofBijective
    (fun p => Fin.addCases (motive := fun j => Fin (ordFive_rank l j) → Fin 5)
      (fun j k => Fin.elim0 (Fin.cast (ordFive_rank_left j) k))
      (fun j _ => j) p.1 p.2)
    (by
      constructor
      · rintro ⟨j, a⟩ ⟨k, d⟩
        induction j using Fin.addCases with
        | left j => exact (Fin.elim0 (Fin.cast (ordFive_rank_left j) a))
        | right j =>
          induction k using Fin.addCases with
          | left k => exact (Fin.elim0 (Fin.cast (ordFive_rank_left k) d))
          | right k =>
            simp only [Fin.addCases_right]
            intro h
            subst k
            congr 1
            have : Subsingleton (Fin (ordFive_rank l (Fin.natAdd l j))) := by
              simp only [ordFive_rank, Fin.addCases_right]
              infer_instance
            exact Subsingleton.elim _ _
      · intro j
        refine ⟨⟨Fin.natAdd l j, Fin.cast (ordFive_rank_right j).symm 0⟩, ?_⟩
        simp only [Fin.addCases_right])

private theorem ordFive_correspondence_right {l : ℕ} (j : Fin 5)
    (i : Fin (ordFive_rank l (Fin.natAdd l j))) :
    ordFive_correspondence l ⟨Fin.natAdd l j, i⟩ = j := by
  change Fin.addCases (motive := fun j => Fin (ordFive_rank l j) → Fin 5)
    (fun j k => Fin.elim0 (Fin.cast (ordFive_rank_left j) k)) (fun j _ => j)
    (Fin.natAdd l j) i = j
  rw [Fin.addCases_right]

private theorem ordFive_scalar_factor_cast {r p s : ℝ} {w : TorusField N}
    {F : TorusField N → ℝ}
    (hF : IsLocalFactor r p s w (fun z (_ : Fin 0 → TorusSite N) => F z))
    {n : ℕ} (hn : n = 0) :
    IsLocalFactor r p s w (fun z (_ : Fin n → TorusSite N) => F z) := by
  subst n
  exact hF

private theorem ordFive_coordinate_factor_cast {r p : ℝ} (hp : 1 ≤ p)
    {n : ℕ} (hn : n = 1) :
    IsLocalFactor r p 1 (1 : TorusField N)
      (fun z (ys : Fin n → TorusSite N) => z (ys (Fin.cast hn.symm 0))) := by
  subst n
  simpa only [Fin.cast_eq_self] using (ordFive_coordinate_factor (N := N) (r := r) hp)

/-- Corollary 7.12 with any finite tuple of scalar factors and five
observations of the block field. -/
public theorem ordFive_weighted_factors {b : ℕ} [NeZero b] {c₀ r p C : ℝ}
    (hp : 1 ≤ p) {l : ℕ} (V : TorusField (b * N) → ℝ)
    (w : TorusField (b * N)) (wbar : TorusField N)
    (hEstimate :
      ∀ σ : Fin (l + 5) → ℝ, (∀ j, σ j = 0 ∨ σ j = 1 / 2 ∨ σ j = 1) → ∑ j, σ j ≤ 1 →
      ∀ (n : Fin (l + 5) → ℕ) (e : (Σ j, Fin (n j)) ≃ Fin 5) (s : Fin (l + 5) → ℝ)
      (F : (j : Fin (l + 5)) → TorusField (b * N) → (Fin (n j) → TorusSite (b * N)) → ℝ)
      (A : Fin 5 → Matrix (TorusSite (b * N)) (TorusSite N) ℝ),
      (∀ j, IsLocalFactor r p (s j) (fun x => w x ^ σ j) (F j)) →
      (∀ i x y, |A i x y| ≤ Real.exp (-c₀ * torusDist x (scaleSite b y) / b)) →
      ∀ (z' : TorusField N) (ys : Fin 5 → TorusSite N),
        HasGibbsDensity (conditionalPotential b V z') ∧
        HasJointMoments (conditionalLaw b V z') (contractedFactor e A ys F) ∧
        |jointCumulant (conditionalLaw b V z') (contractedFactor e A ys F)| ≤
          C * (∏ j, s j) * envGrowth (cumulantRate c₀ (l + 5) 5 / 2) (fun x => wbar x ^ ∑ j, σ j) ys z')
    (hT : ∀ x y, |blockAvg b N y x| ≤ Real.exp (-c₀ * torusDist x (scaleSite b y) / b))
    (σ s : Fin l → ℝ) (hσ : ∀ j, σ j = 0 ∨ σ j = 1 / 2 ∨ σ j = 1)
    (hσsum : ∑ j, σ j ≤ 1)
    (F : Fin l → TorusField (b * N) → ℝ)
    (hF : ∀ j, IsLocalFactor r p (s j) (fun x => w x ^ σ j)
      (fun z (_ : Fin 0 → TorusSite (b * N)) => F j z))
    (z' : TorusField N) (ys : Fin 5 → TorusSite N) :
    |jointCumulant (conditionalLaw b V z') (Fin.append F fun j z => (blockAvg b N *ᵥ z) (ys j))| ≤
      C * (∏ j, s j) * envGrowth (cumulantRate c₀ (l + 5) 5 / 2) (fun x => wbar x ^ ∑ j, σ j) ys z' := by
  classical
  let e := ordFive_correspondence l
  let na := ordFive_rank l
  let A : Fin 5 → Matrix (TorusSite (b * N)) (TorusSite N) ℝ := fun _ => (blockAvg b N)ᵀ
  let sa : Fin (l + 5) → ℝ := Fin.append s 1
  let σa : Fin (l + 5) → ℝ := Fin.append σ 0
  let Fa : (j : Fin (l + 5)) → TorusField (b * N) → (Fin (na j) → TorusSite (b * N)) → ℝ :=
    Fin.addCases (motive := fun j => TorusField (b * N) → (Fin (na j) → TorusSite (b * N)) → ℝ)
      (fun j z _ => F j z)
      (fun j z xs => z (xs (Fin.cast (ordFive_rank_right j).symm 0)))
  have ha (j : Fin (l + 5)) : σa j = 0 ∨ σa j = 1 / 2 ∨ σa j = 1 := by
    induction j using Fin.addCases with
    | left j => simpa only [σa, Fin.append_left] using hσ j
    | right j => exact Or.inl (Fin.append_right _ _ j)
  have hs : ∑ j, σa j = ∑ j, σ j := by simp [σa, Fin.sum_univ_add]
  have hsa : ∏ j, sa j = ∏ j, s j := by simp [sa, Fin.prod_univ_add]
  have hFa : ∀ j, IsLocalFactor r p (sa j) (fun x => w x ^ σa j) (Fa j) := by
    intro j
    induction j using Fin.addCases with
    | left j =>
      simpa only [Fa, sa, σa, Fin.addCases_left, Fin.append_left] using
        ordFive_scalar_factor_cast (hF j) (ordFive_rank_left j)
    | right j =>
      simpa only [Fa, sa, σa, Fin.addCases_right, Fin.append_right,
        Pi.zero_apply, Pi.one_apply, Real.rpow_zero, na,
        show (1 : TorusField (b * N)) = (fun _ => 1) from rfl] using
          (ordFive_coordinate_factor_cast (N := b * N) (r := r) hp (ordFive_rank_right j))

  have he : contractedFactor e A ys Fa = Fin.append F (fun j z => (blockAvg b N *ᵥ z) (ys j)) := by
    funext j z
    induction j using Fin.addCases with
    | left j =>
      simp only [contractedFactor, contract, Fa, Fin.addCases_left, Fin.append_left]
      have hzero : na (Fin.castAdd 5 j) = 0 := ordFive_rank_left j
      have : IsEmpty (Fin (na (Fin.castAdd 5 j))) := by rw [hzero]; infer_instance
      simp
    | right j =>
      simp only [contractedFactor, contract, Fa, Fin.addCases_right, Fin.append_right]
      -- A sum over a one-index tensor is a sum over sites.
      have hone : na (Fin.natAdd l j) = 1 := ordFive_rank_right j
      let i : Fin (na (Fin.natAdd l j)) := Fin.cast hone.symm 0
      have hsub : Subsingleton (Fin (na (Fin.natAdd l j))) := by rw [hone]; infer_instance
      let eb : (Fin (na (Fin.natAdd l j)) → TorusSite (b * N)) ≃ TorusSite (b * N) :=
        ⟨fun f => f i, fun x _ => x, fun f => funext fun k => congrArg f (Subsingleton.elim i k), fun _ => rfl⟩
      rw [← eb.symm.sum_comp]
      simp only [A, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
      refine sum_congr rfl fun x _ => ?_
      rw [Finset.prod_eq_single i (fun k _ hk => (hk (Subsingleton.elim _ _)).elim) (by simp)]
      change z x * blockAvg b N (ys (e ⟨Fin.natAdd l j, i⟩)) x = _
      rw [ordFive_correspondence_right, mul_comm]

  have h := (hEstimate σa ha (hs.symm ▸ hσsum) na e sa Fa A hFa (fun _ x y => hT x y) z' ys).2.2
  rwa [he, hsa, hs] at h

end Phi44.Proofs
