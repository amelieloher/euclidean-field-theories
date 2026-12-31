module

public import YMFlow.M2.Statements.Contraction
import YMFlow.Lib.Gaussian.PJ3
import YMFlow.Lib.Haar.Haar02

/-!
# l.smoothing: the coordinates of `Z_m` on a finite set of links (10:118)

For a centred Gaussian field `Z` with covariance `Γ(e,e')δ_{ab}` (M1 `IsCentredGaussianField`), the law
of its coordinates on a finite set `S` of links is `multivariateGaussian 0 (covMatOn Γ S)` (the law of
M1 is given for a list of links; it is reindexed). `Z` vanishes on the links where `Γ` vanishes, and the
matrix `covMatOn Γ S` is at least `c` on the sets of free links where `⟨g,Γg⟩ ≥ c‖g‖²`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

namespace YMFlow.M2.Proofs.Smoothing

open YMFlow YMFlow.M2

variable {N : ℕ}

/-! ## Coordinates on a finite set -/

/-! ## The law of the coordinates -/

variable {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} {Z : Ω₀ → Field ℤ (Lie N)} {Γ : Kern}

/-- `Z` vanishes almost surely on the links `f` with `Γ(f,f) = 0`. -/
theorem ae_eq_zero_of_gamma [IsProbabilityMeasure P] (hZ : IsCentredGaussianField P Z (scalarCov Γ))
    (T : Set (Link ℤ)) (hT : ∀ f ∈ T, Γ f f = 0) : ∀ᵐ ω ∂P, ∀ f ∈ T, Z ω f = 0 := by
  classical
  rw [ae_all_iff]
  intro f
  by_cases hf : f ∈ T
  · obtain ⟨_, hmap⟩ := Lib.Haar.map_coordOn hZ {f}
    have h0 : covMatOn (N := N) Γ {f} = 0 := by
      ext ⟨⟨s, hs⟩, a⟩ ⟨⟨s', hs'⟩, b⟩
      simp only [Finset.mem_singleton] at hs hs'
      subst hs hs'
      simp [covMatOn, hT _ hf]
    rw [h0, Lib.Gaussian.multivariateGaussian_zero] at hmap
    have hm : ∀ᵐ ω ∂P, Lib.Haar.coordOn {f} (Z ω) = 0 := by
      have h1 : ∀ᵐ y ∂(P.map fun ω => Lib.Haar.coordOn {f} (Z ω)), y = 0 := by
        rw [hmap]; exact (ae_dirac_iff (measurableSet_eq_fun measurable_id measurable_const)).2 rfl
      exact (ae_map_iff ((Lib.Haar.measurable_coordOn {f}).comp hZ.1).aemeasurable
        (measurableSet_eq_fun measurable_id measurable_const)).1 h1
    filter_upwards [hm] with ω hω _
    rw [← Lib.Haar.fieldOnCoord_coordOn {f} (Z ω) (Finset.mem_singleton_self f), hω]
    simp [fieldOnCoord]
  · exact Filter.Eventually.of_forall fun ω h => absurd h hf

/-! ## The lower bound of the covariance on free links -/

/-- On a finite set of free links, `⟨x, covMatOn Γ S x⟩ ≥ c|x|²` if `⟨g,Γg⟩ ≥ c‖g‖²` on `ℓ²_𝒯`. -/
theorem covMatOn_lower {b : ℕ} {c : ℝ} (hΓ : ∀ g : Field ℤ ℝ, FreeL2 b g → c * l2sq g ≤ Γ.pair g g)
    {S : Finset (Link ℤ)} (hS : ∀ f ∈ S, ¬ inTree b f) (x : EuclideanSpace ℝ (S × LieIdx N)) :
    c * ‖x‖ ^ 2 ≤ ⟪x, toEuclideanCLM (𝕜 := ℝ) (covMatOn (N := N) Γ S) x⟫ := by
  classical
  rw [inner_toEuclideanCLM]
  set F : LieIdx N → Link ℤ → ℝ := fun a f => if h : f ∈ S then x (⟨f, h⟩, a) else 0
  have hF : ∀ a f, F a f ≠ 0 → f ∈ S := fun a f hf => by
    by_contra h; exact hf (by simp [F, h])
  set g : LieIdx N → (Link ℤ →₀ ℝ) := fun a => Finsupp.onFinset S (F a) (hF a)
  have hgS : ∀ a, (g a).support ⊆ S := fun a => Finsupp.support_onFinset_subset
  have hgF : ∀ a f, g a f = F a f := fun a f => Finsupp.onFinset_apply
  have hsumS : ∀ (h : Link ℤ → ℝ), ∑ f ∈ S, h f = ∑ s : S, h s.1 := fun h =>
    (Finset.sum_coe_sort S h).symm
  have hfree : ∀ a, FreeL2 b (g a) := fun a => by
    refine ⟨summable_of_ne_finset_zero (s := S) fun f hf => ?_, fun f hf => ?_⟩
    · rw [hgF]; simp [F, hf]
    · rw [hgF]
      have : f ∉ S := fun h => hS f h hf
      simp [F, this]
  have hl2 : ∀ a, l2sq (g a) = ∑ s : S, x (s, a) ^ 2 := fun a => by
    unfold l2sq
    rw [tsum_eq_sum (s := S) fun f hf => by rw [hgF]; simp [F, hf], hsumS]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hgF]; simp [F]
  have hpair : ∀ a, Γ.pair (g a) (g a) = ∑ s : S, ∑ s' : S, x (s, a) * Γ s s' * x (s', a) := fun a => by
    rw [Kern.pair_eq_quad, Kern.quad]
    have hz : ∀ f ∈ S, f ∉ (g a).support → ∑ e' ∈ (g a).support, g a f * Γ f e' * g a e' = 0 :=
      fun f _ hf => by
        rw [Finsupp.notMem_support_iff.1 hf]; simp
    rw [Finset.sum_subset (hgS a) hz, hsumS]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hz' : ∀ f ∈ S, f ∉ (g a).support → g a s * Γ s f * g a f = 0 := fun f _ hf => by
      rw [Finsupp.notMem_support_iff.1 hf, mul_zero]
    rw [Finset.sum_subset (hgS a) hz', hsumS]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [hgF, hgF]; simp [F]
  have hnorm : ‖x‖ ^ 2 = ∑ a, ∑ s : S, x (s, a) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
    simp
  have hquad : (WithLp.ofLp x) ⬝ᵥ covMatOn (N := N) Γ S *ᵥ (WithLp.ofLp x) =
      ∑ a, ∑ s : S, ∑ s' : S, x (s, a) * Γ s s' * x (s', a) := by
    simp only [dotProduct, mulVec, covMatOn, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    simp [ite_mul, Finset.sum_ite_eq, mul_assoc]
  rw [hnorm, hquad, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => by rw [← hl2, ← hpair]; exact hΓ _ (hfree a)

end YMFlow.M2.Proofs.Smoothing
