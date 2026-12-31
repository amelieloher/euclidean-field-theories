module

public import SigmaModel.Proofs.Euclid.Flow.InverseJets
public import SigmaModel.Proofs.Euclid.Flow.PathComposition
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Jets

/-!
# Vector source as a function of the continuous forcing path
For EuclidVectorHeatEquation, P2:L2581–2584, L2616, L2635.
-/

public section

open Finset Set

namespace SigmaModel.EuclidVectorHeatTools

noncomputable section

private theorem finite_polynomial_growth {E I : Type*} [NormedAddCommGroup E] [Fintype I]
    (a : I → E → ℝ)
    (h : ∀ i, ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ x, a i x ≤ C * (1+‖x‖)^k) :
    ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ i x, a i x ≤ C * (1+‖x‖)^k := by
  choose C k hC hb using h
  refine ⟨∑ i, C i, ∑ i, k i, sum_nonneg fun i _ => hC i, fun i x => ?_⟩
  refine (hb i x).trans (mul_le_mul ?_ ?_ (by positivity) (sum_nonneg fun j _ => hC j))
  · exact single_le_sum (fun j _ => hC j) (mem_univ i)
  · exact pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg x))
      (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))

section Algebra

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A]

private theorem polynomial_mul {f g : E → A}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hf' : ∀ r : ℕ, ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
      ∀ x, ‖iteratedFDeriv ℝ r f x‖ ≤ C*(1+‖x‖)^k)
    (hg' : ∀ r : ℕ, ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
      ∀ x, ‖iteratedFDeriv ℝ r g x‖ ≤ C*(1+‖x‖)^k) (r : ℕ) :
    ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
      ∀ x, ‖iteratedFDeriv ℝ r (fun x => f x * g x) x‖ ≤ C*(1+‖x‖)^k := by
  obtain ⟨C,k,hC,hf0⟩ := finite_polynomial_growth
    (fun i : Fin (r+1) => fun x => ‖iteratedFDeriv ℝ i.val f x‖) (fun i => hf' i.val)
  obtain ⟨D,l,hD,hg0⟩ := finite_polynomial_growth
    (fun i : Fin (r+1) => fun x => ‖iteratedFDeriv ℝ i.val g x‖) (fun i => hg' i.val)
  refine ⟨(∑ i ∈ range (r+1), (r.choose i : ℝ)) * C * D, k+l, by positivity, fun x => ?_⟩
  refine (norm_iteratedFDeriv_mul_le hf hg x (by simp)).trans ?_
  rw [show (∑ i ∈ range (r+1), (r.choose i : ℝ)) * C * D * (1+‖x‖)^(k+l) =
      ∑ i ∈ range (r+1), (r.choose i : ℝ) * (C*(1+‖x‖)^k) * (D*(1+‖x‖)^l) by
    rw [sum_mul, sum_mul, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [pow_add]
    ring]
  apply sum_le_sum
  intro i hi
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hf0 ⟨i, mem_range.mp hi⟩ x) (by positivity))
    (hg0 ⟨r-i, by omega⟩ x) (norm_nonneg _) (by positivity)

end Algebra

open EuclidFlowTools

variable {K : Type} [TopologicalSpace K] [CompactSpace K]
variable {I : Type} [Fintype I]
local notation "P" => C(K, I → ℝ)
local notation "Q" => C(K, ℝ)

private def componentPath (e : I) : P →L[ℝ] Q :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) e).compLeftContinuous ℝ K

/-- Source times the directional derivative of a smooth path-valued flow. -/
def pathSource (S : P → P) (v : P) (f : (I → ℝ) → I → ℝ)
    (hf : ∀ e, Bg.HasPolynomialJets (fun z => f z e)) (q : P) : Q :=
  ∑ e, componentPath (K := K) e (fderiv ℝ S q v) *
    pathCompose (fun z => f z e) (hf e).1.continuous (S q)

omit [CompactSpace K] in
theorem pathSource_apply (S : P → P) (v : P) (f : (I → ℝ) → I → ℝ)
    (hf : ∀ e, Bg.HasPolynomialJets (fun z => f z e)) (q : P) (t : K) :
    pathSource S v f hf q t = ∑ e, (fderiv ℝ S q v) t e * f (S q t) e := by
  simp [pathSource, componentPath, pathCompose_apply]

theorem pathSource_jets (S : P → P) (v : P) (f : (I → ℝ) → I → ℝ)
    (hf : ∀ e, Bg.HasPolynomialJets (fun z => f z e)) (hS : ContDiff ℝ (⊤ : ℕ∞) S)
    (hSj : ∀ r : ℕ, ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
      ∀ q, ‖iteratedFDeriv ℝ r S q‖ ≤ C*(1+‖q‖)^k) :
    ContDiff ℝ (⊤ : ℕ∞) (pathSource S v f hf) ∧
      ∀ r : ℕ, ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
        ∀ q, ‖iteratedFDeriv ℝ r (pathSource S v f hf) q‖ ≤ C*(1+‖q‖)^k := by
  let A (e : I) (q : P) := componentPath (K := K) e (fderiv ℝ S q v)
  let B (e : I) (q : P) := pathCompose (fun z => f z e) (hf e).1.continuous (S q)
  have hSd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ S) := hS.fderiv_right (by simp)
  have hAs (e : I) : ContDiff ℝ (⊤ : ℕ∞) (A e) :=
    (componentPath (K := K) e).contDiff.comp (hSd.clm_apply (contDiff_const (c := v)))
  have hBs (e : I) : ContDiff ℝ (⊤ : ℕ∞) (B e) :=
    (contDiff_pathCompose (hf e).1).comp hS
  have hAj (e : I) (r : ℕ) : ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
      ∀ q, ‖iteratedFDeriv ℝ r (A e) q‖ ≤ C*(1+‖q‖)^k := by
    obtain ⟨C,k,hC,hb⟩ := hSj (r+1)
    refine ⟨‖componentPath (K := K) e‖ * ‖v‖ * C,k,by positivity,fun q => ?_⟩
    refine ((componentPath (K := K) e).norm_iteratedFDeriv_comp_left
      (hSd.clm_apply (contDiff_const (c := v))).contDiffAt (by simp)).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (norm_iteratedFDeriv_clm_apply_const hSd.contDiffAt (by simp)) (norm_nonneg _)).trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    calc
      _ ≤ ‖componentPath (K := K) e‖ * (‖v‖ * (C*(1+‖q‖)^k)) := by gcongr; exact hb q
      _ = _ := by ring
  have hBj (e : I) (r : ℕ) : ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
      ∀ q, ‖iteratedFDeriv ℝ r (B e) q‖ ≤ C*(1+‖q‖)^k := by
    apply polynomial_comp_at_order (U := Set.univ) isOpen_univ hS
      (contDiff_pathCompose (hf e).1).contDiffOn (subset_univ _) r
      (fun i _ => hSj i)
    intro i _
    obtain ⟨C,k,hC,hb⟩ := (hf e).2 i
    obtain ⟨D,l,hD,hd⟩ := hSj 0
    simp only [norm_iteratedFDeriv_zero] at hd
    refine ⟨C*(1+D)^k,l*k,by positivity,fun q => ?_⟩
    have hs : 1 + ‖S q‖ ≤ (1+D) * (1+‖q‖)^l := by
      have h1 := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg q)) (n := l)
      linarith only [hd q, h1, show (1+D) * (1+‖q‖)^l =
        (1+‖q‖)^l + D * (1+‖q‖)^l by ring]
    have hq := norm_iteratedFDeriv_pathCompose_le (hf e).1 i (S q)
      (B := C * (1+‖S q‖)^k) (by positivity) (fun t =>
        (hb (S q t)).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity)
            (add_le_add_right (ContinuousMap.norm_coe_le_norm (S q) t) _) _) hC))
    calc
      _ ≤ _ := hq
      _ ≤ C * ((1+D)*(1+‖q‖)^l)^k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs _) hC
      _ = _ := by rw [mul_pow, pow_mul]; ring
  have hprod (e : I) := polynomial_mul (hAs e) (hBs e) (hAj e) (hBj e)
  refine ⟨ContDiff.sum (fun e _ => (hAs e).mul (hBs e)), fun r => ?_⟩
  obtain ⟨C,k,hC,hb⟩ := finite_polynomial_growth
    (fun e : I => fun q => ‖iteratedFDeriv ℝ r (fun q => A e q * B e q) q‖)
    (fun e => hprod e r)
  refine ⟨(Fintype.card I : ℝ)*C,k,by positivity,fun q => ?_⟩
  change ‖iteratedFDeriv ℝ r (fun q => ∑ e, A e q * B e q) q‖ ≤ _
  rw [iteratedFDeriv_sum (fun e _ => ((hAs e).mul (hBs e)).of_le (by simp)), Finset.sum_apply]
  calc
    _ ≤ ∑ e, ‖iteratedFDeriv ℝ r (fun q => A e q * B e q) q‖ := norm_sum_le _ _
    _ ≤ ∑ _e : I, C * (1+‖q‖)^k := sum_le_sum fun e _ => hb e q
    _ = _ := by simp; ring

end
end SigmaModel.EuclidVectorHeatTools

