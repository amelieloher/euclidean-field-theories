module

public import SigmaModel.Defs.Euclid.Parameters
public import SigmaModel.Defs.Stiff.Locality
public import SigmaModel.Proofs.Compact.Minimum.Geometry
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# General lemmas used for `PairFreeEnergy` (P2:L2692–2694)
Smoothness of iterated parameter derivatives, the mean value inequality along one coordinate,
moments in a smaller exponent, the distance to the changed set, and the expansion of a jet in the
coordinate directions.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff
open scoped ENNReal NNReal

namespace SigmaModel.PairFreeEnergy

/-- Iterated parameter derivatives of a smooth function on an open set are smooth. -/
theorem contDiffOn_paramPartial {κ : Type} [Fintype κ] [DecidableEq κ] {F : (κ → ℝ) → ℝ}
    {U : Set (κ → ℝ)} (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) (J : List κ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (euclidParamPartial F J) U := by
  induction J with
  | nil => exact hF
  | cons k J ih =>
    change ContDiffOn ℝ (⊤ : ℕ∞)
      (fun θ => fderiv ℝ (euclidParamPartial F J) θ (Pi.single k 1)) U
    exact (ih.fderiv_of_isOpen hU (by exact_mod_cast le_top)).clm_apply contDiffOn_const

/-- A bound for the derivative in one coordinate along its segment from 0 to 1. -/
theorem abs_sub_le_of_coordDeriv {κ : Type} [Fintype κ] [DecidableEq κ] (k : κ)
    {G : (κ → ℝ) → ℝ} {U : Set (κ → ℝ)} (hU : IsOpen U) (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U)
    (hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, Pi.single k t ∈ U) {C : ℝ}
    (hC : ∀ t ∈ Set.Icc (0 : ℝ) 1, |Bg.coordDeriv k G (Pi.single k t)| ≤ C) :
    |G (Pi.single k 1) - G (Pi.single k 0)| ≤ C := by
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (Pi.single k s : κ → ℝ)) (Pi.single k 1) t := by
    intro t
    have e : (fun s : ℝ => (Pi.single k s : κ → ℝ)) = fun s => s • Pi.single k 1 := by
      funext s
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [e]
    simpa using (hasDerivAt_id t).smul_const (Pi.single k (1 : ℝ) : κ → ℝ)
  have hder : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s => G (Pi.single k s))
      (Bg.coordDeriv k G (Pi.single k t)) t := by
    intro t ht
    have h := ((hG.contDiffAt (hU.mem_nhds (hp t ht))).differentiableAt (by simp)).hasFDerivAt
    exact h.comp_hasDerivAt t (hline t)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun s => G (Pi.single k s)) (f' := fun t => Bg.coordDeriv k G (Pi.single k t)) (C := C)
    (fun t ht => (hder t ht).hasDerivWithinAt)
    (fun t ht => by
      rw [Real.norm_eq_abs]
      exact hC t (Set.Ico_subset_Icc_self ht))
  rwa [Real.norm_eq_abs] at h

/-- Moments in a smaller exponent under a probability measure. -/
theorem memLp_mono_exponent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p q : ℝ≥0} (hpq : p ≤ q) {f : Ω → ℝ}
    (hf : MemLp f (q : ℝ≥0∞) μ) :
    MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤ euclidLp μ q f := by
  have h : (p : ℝ≥0∞) ≤ (q : ℝ≥0∞) := by exact_mod_cast hpq
  refine ⟨hf.mono_exponent h, ENNReal.toReal_mono hf.eLpNorm_ne_top ?_⟩
  exact eLpNorm_le_eLpNorm_of_exponent_le h

theorem changedDist_nonneg {R n : ℕ} (V V' : Config (Site R R) n) (Y : Site R R) :
    0 ≤ changedDist V V' Y :=
  Real.iInf_nonneg fun _ => Nat.cast_nonneg _

private theorem changedDist_le_add {R n : ℕ} (V V' : Config (Site R R) n) (Y Y' : Site R R) :
    changedDist V V' Y ≤ changedDist V V' Y' + siteDist Y Y' := by
  unfold changedDist
  rcases isEmpty_or_nonempty {Z // V Z ≠ V' Z} with h | h
  · simp
  · rw [← sub_le_iff_le_add]
    refine le_ciInf fun Z => ?_
    rw [sub_le_iff_le_add]
    refine (ciInf_le ⟨0, ?_⟩ Z).trans ?_
    · rintro _ ⟨W, rfl⟩
      exact Nat.cast_nonneg _
    · rw [add_comm]
      exact_mod_cast Bg.PathGeometry.dist_triangle Y Y' Z.1

/-- The distance to the changed set is 1-Lipschitz. -/
theorem abs_changedDist_sub_le {R n : ℕ} (V V' : Config (Site R R) n) (Y Y' : Site R R) :
    |changedDist V V' Y - changedDist V V' Y'| ≤ siteDist Y Y' := by
  have h₁ := changedDist_le_add V V' Y Y'
  have h₂ := changedDist_le_add V V' Y' Y
  rw [Bg.PathGeometry.dist_comm Y' Y] at h₂
  rw [abs_le]
  constructor <;> linarith

/-- A jet is multilinear in its directions. -/
theorem jet_eq_sum_basis {X : Type} [Fintype X] [DecidableEq X] {n m : ℕ} (F : Config X n → ℝ)
    (q : Config X n) (I : Fin m → X) (v : Fin m → Amb n) :
    jet F q I v = ∑ σ : Fin m → Fin n,
      (∏ j, v j (σ j)) * jet F q I (fun j => EuclideanSpace.single (σ j) 1) := by
  unfold jet
  set M := iteratedFDeriv ℝ m (normalizedExtension F) (fun x => (q x : Amb n))
  have hv : (fun j => (Pi.single (I j) (v j) : X → Amb n)) = fun j =>
      ∑ k, v j k • (Pi.single (I j) (EuclideanSpace.single k (1 : ℝ)) : X → Amb n) := by
    funext j
    have e : v j = ∑ k, v j k • EuclideanSpace.single k (1 : ℝ) := by
      ext i
      simp [Pi.single_apply]
    calc (Pi.single (I j) (v j) : X → Amb n)
        = LinearMap.single ℝ (fun _ : X => Amb n) (I j)
            (∑ k, v j k • EuclideanSpace.single k (1 : ℝ)) := by rw [← e]; rfl
      _ = _ := by
        rw [map_sum]
        simp only [map_smul]
        rfl
  rw [hv, M.map_sum]
  exact Finset.sum_congr rfl fun σ _ => M.map_smul_univ _ _

/-- A comparison of two jets at all coordinate directions gives one at all unit directions. -/
theorem abs_jet_sub_le_of_basis {X : Type} [Fintype X] [DecidableEq X] {n m : ℕ}
    (F₀ F₁ : Config X n → ℝ) (q₀ q₁ : Config X n) (I : Fin m → X) (v : Fin m → Amb n)
    (hv : ∀ i, ‖v i‖ ≤ 1) {A : ℝ}
    (h : ∀ σ : Fin m → Fin n,
      |jet F₁ q₁ I (fun i => EuclideanSpace.single (σ i) 1) -
        jet F₀ q₀ I (fun i => EuclideanSpace.single (σ i) 1)| ≤ A) :
    |jet F₁ q₁ I v - jet F₀ q₀ I v| ≤ (n : ℝ)^m * A := by
  rw [jet_eq_sum_basis F₁, jet_eq_sum_basis F₀, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => A) fun σ _ => ?_).trans_eq (by simp)
  rw [← mul_sub, abs_mul]
  have hc : |∏ j, v j (σ j)| ≤ 1 := by
    rw [Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (v j) (σ j)).trans (hv j)
  exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (h σ)

end SigmaModel.PairFreeEnergy
