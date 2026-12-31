module

public import KPZ.Proofs.Sec06.Expansion.CenteredOutput
import KPZ.Proofs.Sec06.Expansion.HeightCancellation
import KPZ.Proofs.Sec06.Expansion.Terminal
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation

/-! Product-test cancellation for the finite polynomial (Step 5 of the proof of Theorem 6.4). -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Expansion
open Trial Futures Foundations

public theorem centered_product_unit {l : ℝ≥0∞} {m : ℕ} (f : Fin m → Plane → ℝ)
    (hf : ∀ i, Measurable (f i)) (hp : ∀ i, IsPeriodic l (f i))
    (hB : ∀ i x, |f i x| ≤ 1) :
    (fun X => ∏ i, f i (X i)) ∈ unitTests l m := by
  refine ⟨Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i), ?_, ?_⟩
  · intro β hβ X
    exact Finset.prod_congr rfl fun i _ => hp i (β i) (hβ i) (X i)
  · intro X
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => hB i (X i))

private theorem productTest_eq_blockTest {n₀ n₁ n₂ : ℕ}
    (f : Fin (n₀+n₁+n₂) → Plane → ℝ) :
    (fun X => ∏ i, f i (X i)) = blockTest
      (fun X => ∏ i : Fin n₀, f ((i.castAdd n₁).castAdd n₂) (X i))
      (fun X => ∏ i : Fin n₁, f ((i.natAdd n₀).castAdd n₂) (X i))
      (fun X => ∏ i : Fin n₂, f (i.natAdd (n₀+n₁)) (X i)) := by
  funext X
  rw [Fin.prod_univ_add, Fin.prod_univ_add]
  unfold blockTest
  congr 1
  congr 1
  exact Finset.prod_congr rfl fun i _ => congrArg (fun j => f ((i.castAdd n₁).castAdd n₂) (X j))
    (Fin.ext (by simp))

private theorem torus_mean {l : ℝ≥0∞} {s : ℝ} {f : Plane → ℝ}
    (hf : Measurable f) (hp : IsPeriodic l f) :
    (∫ x, f x ∂torusFreePositionLaw l s) = ∫ x, f x ∂freePositionLaw s := by
  have hm : Measurable (torusRepresentative l) :=
    (measurable_pi_apply (0 : Fin 1)).comp
      ((torusPositionProjection_measurable l 1).comp (measurable_pi_iff.mpr fun _ => measurable_id))
  rw [torusFreePositionLaw,integral_map hm.aemeasurable hf.aestronglyMeasurable]
  have h : IsPeriodicTest l (fun X : Fin 1 → Plane => f (X 0)) :=
    fun β hβ X => hp _ (hβ 0) _
  exact integral_congr_ae (ae_of_all _ fun x =>
    congrFun (periodic_comp_torusPositionProjection h) (fun _ => x))

public theorem PolynomialData.product_zero {η : Mollifier} {K n N n₀ n₁ n₂ r₁ r₂ : ℕ}
    {A : ℝ} {αs : ℕ → ℕ → ℝ} {αo : ℕ → ℕ → ℕ → ℝ} {d T : ℝ} {l : ℝ≥0∞}
    {P : ℕ → PositionMeasures (n₀+n₁+n₂)}
    (D : PolynomialData η K n A αs αo d l T N n₀ n₁ n₂ r₁ r₂ P)
    (hl : 1 ≤ l) (hlt : l < ⊤) (hd : 0 < d) (hd₁ : d ≤ 1)
    (hT : T ∈ Icc 0 1) (hN : 1 ≤ N) (hm : n₀+n₁+n₂ ≤ n)
    (hs : ∀ m q, 3 ≤ αs m q) (ho : ∀ m r q, 3 ≤ αo m r q)
    {j : ℕ} (hj : j ≤ K)
    (f : Fin (n₀+n₁+n₂) → Plane → ℝ)
    (hf : ∀ i, Measurable (f i) ∧ IsPeriodic l (f i) ∧ ∀ x, |f i x| ≤ 1)
    (J : Finset (Fin (n₀+n₁+n₂)))
    (hc : ∀ i ∈ J, ∫ x, f i x ∂observationFreeLaw T
      (ObservationShape.group ⟨n₀,0,n₁,n₂,r₁,r₂⟩ i) = 0)
    (hdeg : 2*j < J.card+r₁+r₂ ∨ j < (if 0 < r₁ then 1 else 0)+(if 0 < r₂ then 1 else 0)) :
    integrateSigned (P j) (fun X => ∏ i, f i (X i)) = 0 := by
  rcases hdeg with hdeg | hdeg
  case inr =>
    rw [D.height_zero hl hlt hd hd₁ hT.1 (zero_lt_one.trans_le (terminalSchedule_bounds hl hlt hT N).1)
      hm (fun q => zero_le_three.trans (ho _ _ q)) hj (.inr hdeg)]
    exact VectorMeasure.integral_zero_vectorMeasure
  let i₀ (i : Fin n₀) := (i.castAdd n₁).castAdd n₂
  let i₁ (i : Fin n₁) := (i.natAdd n₀).castAdd n₂
  let i₂ (i : Fin n₂) := i.natAdd (n₀+n₁)
  let L {m : ℕ} (e : Fin m → Fin (n₀+n₁+n₂)) := Finset.univ.filter (fun i => e i ∈ J)
  have he : J.card = (L i₀).card+(L i₁).card+(L i₂).card := by
    have hh := Fin.sum_univ_add (a := n₀+n₁) (b := n₂)
      (fun i => if i ∈ J then 1 else (0:ℕ))
    rw [Fin.sum_univ_add (a := n₀) (b := n₁)] at hh
    simpa only [L,i₀,i₁,i₂,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one,
      Finset.filter_mem_eq_inter,Finset.univ_inter] using hh
  have hu {m : ℕ} (e : Fin m → Fin (n₀+n₁+n₂)) := centered_product_unit (fun i => f (e i))
    (fun i => (hf _).1) (fun i => (hf _).2.1) (fun i => (hf _).2.2)
  have hm' (i) (hi : i ∈ J) :
      ∫ x, f i x ∂torusFreePositionLaw l (if i.val < n₀ then 1+T else 1) = 0 := by
    rw [torus_mean (hf i).1 (hf i).2.1]
    have h := hc i hi
    unfold observationFreeLaw ObservationShape.group at h
    split_ifs at h ⊢ <;> first | exact h | omega
  rw [productTest_eq_blockTest]
  refine D.blocks_zero hl hlt hd hd₁ hT hN hm hs ho hj (hu i₀) (hu i₁) (hu i₂)
    (CenteredOrder.product (J := L i₀) ?_) (CenteredOrder.product (J := L i₁) ?_)
    (CenteredOrder.product (J := L i₂) ?_) (by omega)
  · intro i hi
    simpa only [i₀,Fin.val_castAdd,ite_eq_left i.isLt] using hm' (i₀ i) (Finset.mem_filter.mp hi).2
  · intro i hi
    have hh := hm' (i₁ i) (Finset.mem_filter.mp hi).2
    rwa [ite_eq_right (by simp [i₁])] at hh
  · intro i hi
    have hh := hm' (i₂ i) (Finset.mem_filter.mp hi).2
    rwa [ite_eq_right (by simp [i₂]; omega)] at hh

end KPZ.Expansion
