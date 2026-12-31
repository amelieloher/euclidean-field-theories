module

public import KPZ.Proofs.Sec06.Expansion.PlaneLimit
public import KPZ.Proofs.Sec06.Expansion.PolynomialData
import KPZ.Proofs.Sec06.Expansion.TorusExpansion
import KPZ.Proofs.Sec06.Expansion.FiniteVariationComparison
import KPZ.Proofs.Sec06.Expansion.WindowRate
import KPZ.Proofs.Sec06.Expansion.Variation
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation
import Mathlib.Data.Finset.Max

/-! Simultaneous cutoff and period limits for the long-initial observation
coefficients (Step 4 of the proof of Theorem 6.4). -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.Expansion

open Foundations

/-- Admissible cutoff and finite period for the torus expansion. -/
@[expose] public def FiniteTorus := {p : ℝ × ℝ≥0∞ // 0 < p.1 ∧ p.1 ≤ 1 ∧ 1 ≤ p.2 ∧ p.2 < ⊤}

private theorem chooseExponentBound (K n : ℕ) (αs : ℕ → ℕ → ℝ) (αo : ℕ → ℕ → ℕ → ℝ) :
    ∃ B ≥ 3, (∀ m ≤ n+2*K, ∀ q < K, αs m q ≤ B) ∧
      ∀ m ≤ n, ∀ r ≤ n, ∀ q < K, αo m r q ≤ B := by
  let f (p : Fin (n+2*K+1) × Fin (n+1) × Fin (K+1)) :=
    max 3 (max (αs p.1.val p.2.2.val) (αo p.1.val p.2.1.val p.2.2.val))
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨f p,le_max_left _ _,?_,?_⟩
  · intro m hm q hq
    let x : Fin (n+2*K+1) × Fin (n+1) × Fin (K+1) :=
      (⟨m,by omega⟩,0,⟨q,by omega⟩)
    exact ((le_max_left (αs m q) (αo m 0 q)).trans (le_max_right 3 _)).trans (hp x (Finset.mem_univ _))
  · intro m hm r hr q hq
    let x : Fin (n+2*K+1) × Fin (n+1) × Fin (K+1) :=
      (⟨m,by omega⟩,⟨r,by omega⟩,⟨q,by omega⟩)
    exact ((le_max_right (αs m q) (αo m r q)).trans (le_max_right 3 _)).trans (hp x (Finset.mem_univ _))

/-- The diagonal sequence of finite tori used to form the plane limit. -/
@[expose] public noncomputable def diagonalTorus {α : ℝ} (hα : 0 ≤ α) (m : ℕ) : FiniteTorus :=
  ⟨(diagonalCutoff α m,diagonalPeriod m),(diagonalWindow hα m).1,
    (diagonalWindow hα m).2.1,(diagonalWindow hα m).2.2.1,(diagonalWindow hα m).2.2.2.1⟩

/-- The long-initial coefficients on finite tori and the plane, with
quantitative comparison and the uniform weak-coupling remainder. The finite
polynomials are retained for the Gaussian moments and cancellations. -/
public theorem longInitialPlanarExpansion (η : Mollifier) (k n : ℕ) :
    ∃ (u₀ C θ rate a₀ αmax : ℝ) (N₀ : ℕ)
      (αs : ℕ → ℕ → ℝ) (αo : ℕ → ℕ → ℕ → ℝ),
      0 < u₀ ∧ 0 < C ∧ 0 < θ ∧ 0 < rate ∧ 1 ≤ a₀ ∧ 3 ≤ αmax ∧ 1 ≤ N₀ ∧
      (∀ m, 3 ≤ αs m 0 ∧ StrictMono (αs m)) ∧ (∀ m r, 3 ≤ αo m r 0 ∧ StrictMono (αo m r)) ∧
    ∀ n₀ n₁ n₂ r₁ r₂ : ℕ,
    let a : ObservationShape := ⟨n₀,0,n₁,n₂,r₁,r₂⟩
    a.size ≤ n →
    ∃ (A : FiniteTorus → Icc (0:ℝ) 1 → ℕ → PositionMeasures a.positions)
      (B : Icc (0:ℝ) 1 → ℕ → PositionMeasures a.positions)
      (P : FiniteTorus → Icc (0:ℝ) 1 → ℕ → ℕ → PositionMeasures a.positions),
    (∀ (p : FiniteTorus) (T : Icc (0:ℝ) 1) N, 1 ≤ N → Nonempty
      (PolynomialData η (k+1) n a₀ αs αo p.val.1 p.val.2 T N n₀ n₁ n₂ r₁ r₂ (P p T N))) ∧
    (∀ p T j, j ≤ k → IsProjectedMeasure p.val.2 (A p T j) ∧
      weightedVariation 1 (A p T j) ≤ ENNReal.ofReal C ∧
      ∀ N ≥ N₀, weightedVariation 1 (P p T N j-A p T j) ≤ ENNReal.ofReal (C * Real.exp (-rate*N))) ∧
    (∀ T j, j ≤ k → weightedVariation 1 (B T j) ≤ ENNReal.ofReal C ∧
      ∀ p : FiniteTorus, weightedVariation 1 (A p T j-(B T j).map (projectPositions p.val.2)) ≤
        ENNReal.ofReal (C*(p.val.1^θ+p.val.2.toReal^(-θ)))) ∧
    (∀ T j, j ≤ k → ∀ hα : 0 ≤ αmax,
      Tendsto (fun m => weightedVariation 1 (A (diagonalTorus hα m) T j-B T j)) atTop (𝓝 0)) ∧
    (∀ (p : FiniteTorus) (T : Icc (0:ℝ) 1) f, Measurable f → IsPeriodicTest p.val.2 f → (∀ X, |f X| ≤ 1) →
      integrateSigned (A p T 0) f = observationFreeIntegral p.val.2 T a f) ∧
    ∀ (p : FiniteTorus) (T : Icc (0:ℝ) 1) (Ω : Type) [MeasurableSpace Ω]
      (Q : Measure Ω) [IsProbabilityMeasure Q] (ξ : NoiseSpace p.val.2 → Ω → ℝ),
      IsRegularWhiteNoise p.val.2 ξ Q → ∀ v, WeakCoupling η u₀ p.val.1 v →
      ∀ μ, IsStationaryLaw η p.val.1 v p.val.2 μ → ∃ ν : PositionMeasures a.positions,
        IsObservation η p.val.1 v μ Q ξ T a ν ∧
        ExpansionError (weightedVariation 1) k C (referenceCoupling η p.val.1 v) ν (A p T) := by
  classical
  let K := k+1
  obtain ⟨u₀,C₀,c,a₀,N,αs,αo,hu₀,hC₀,hc,ha₀,hN,hαs,hαo,htorus⟩ :=
    torusObservationExpansion η k n
  obtain ⟨αmax,hαmax,hmaxs,hmaxo⟩ := chooseExponentBound K n αs αo
  have hα₀ : 0 < αmax := by linarith only [hαmax]
  have hαs' (m q) := (hαs m).1.trans ((hαs m).2.monotone (Nat.zero_le q))
  have hαo' (m r q) := (hαo m r).1.trans ((hαo m r).2.monotone (Nat.zero_le q))
  obtain ⟨N',hN',hcmp⟩ := finitePolynomial_windowVariation η K n ha₀ hα₀.le hc
    hαs' hαo' hmaxs hmaxo
  let N₀ := max N N'
  let M := 2*C₀ + 4*(n:ℝ)+2
  have hM : 0 < M := by positivity
  have hMM : C₀ ≤ M := by dsimp only [M]; linarith only [hC₀, Nat.cast_nonneg (α := ℝ) n]
  let θ := c/αmax
  obtain ⟨U,hU,hchoose⟩ := selectComparisonLength hαmax hc N₀
  let C := M + 2*M*U
  have hCM : M ≤ C := le_add_of_nonneg_right (by positivity)
  have hCC₀ : C₀ ≤ C := hMM.trans hCM
  refine ⟨u₀,C,θ,c,a₀,αmax,N₀,αs,αo,hu₀,hM.trans_le hCM,div_pos hc hα₀,hc,ha₀,hαmax,
    hN.trans (le_max_left _ _),hαs,hαo,?_⟩
  intro n₀ n₁ n₂ r₁ r₂ a ha
  have hm : n₀+n₁+n₂+r₁+r₂ ≤ n := by
    have hh : a.size = n₀+0+n₁+n₂+r₁+r₂ := rfl
    omega
  have hex (p : FiniteTorus) (T : Icc (0:ℝ) 1) :=
    htorus p.val.1 p.property.1 p.property.2.1 p.val.2 p.property.2.2.1 p.property.2.2.2
      T T.property n₀ n₁ n₂ r₁ r₂ ha
  choose P A hdata hclose hnorm hfree hobs using hex
  have hpair (T : Icc (0:ℝ) 1) (j : ℕ) (hj : j ≤ k) (p q : FiniteTorus)
      (m : ℕ) (hm' : N₀ ≤ m)
      (hp : 2*p.val.1 ≤ Real.exp (-(αmax*m))) (hq : 2*q.val.1 ≤ Real.exp (-(αmax*m)))
      (hl : (2:ℝ)^(m+2) ≤ p.val.2.toReal) (hL : (2:ℝ)^(m+2) ≤ q.val.2.toReal) :
      weightedVariation 1 (A p T j - A q T j) ≤ ENNReal.ofReal (M * Real.exp (-c*m)) := by
    have hNₘ : N ≤ m := (le_max_left _ _).trans hm'
    have hN'ₘ : N' ≤ m := (le_max_right _ _).trans hm'
    obtain ⟨D⟩ := hdata p T m (hN.trans hNₘ)
    obtain ⟨E⟩ := hdata q T m (hN.trans hNₘ)
    have h := hcmp p.property.1 p.property.2.1 q.property.1 q.property.2.1 hN'ₘ hp hq
      p.property.2.2.1 p.property.2.2.2 q.property.2.2.1 q.property.2.2.2 hl hL T.property hm
      D E j (by omega)
    rw [show A p T j-A q T j = ((A p T j-P p T m j)+(P p T m j-P q T m j))+
      (P q T m j-A q T j) by abel]
    have hh : weightedVariation 1 (A p T j-P p T m j) ≤ ENNReal.ofReal (C₀*Real.exp (-c*m)) :=
      (ordinaryVariation_comm _ _) ▸ hclose p T j hj m hNₘ
    refine (weightedVariation_add 1 _ _).trans ((add_le_add
      ((weightedVariation_add 1 _ _).trans (add_le_add hh h)) (hclose q T j hj m hNₘ)).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp only [M]
    ring
  have hplane (T : Icc (0:ℝ) 1) (j : ℕ) (hj : j ≤ k) := planeLimit_of_windowComparison
    (N₀ := N₀) (C := M) hα₀.le hc
    (fun d l => if h : 0 < d ∧ d ≤ 1 ∧ 1 ≤ l ∧ l < ⊤ then A ⟨(d,l),h⟩ T j else 0)
    (fun {d} hd hd₁ {l} hl hlt => by
      rw [dite_eq_left ⟨hd,hd₁,hl,hlt⟩]
      exact (hnorm _ T j hj).2.trans (ENNReal.ofReal_le_ofReal hMM))
    (fun {d e} hd hd₁ he he₁ {l L} hl hlt hL hLt m hm' hp hq hl' hL' => by
      rw [dite_eq_left ⟨hd,hd₁,hl,hlt⟩,dite_eq_left ⟨he,he₁,hL,hLt⟩]
      exact hpair T j hj ⟨_,⟨hd,hd₁,hl,hlt⟩⟩ ⟨_,⟨he,he₁,hL,hLt⟩⟩ m hm' hp hq hl' hL')
  choose B₀ hlim hbound hplaneClose using hplane
  let B (T : Icc (0:ℝ) 1) (j : ℕ) := if hj : j ≤ k then B₀ T j hj else 0
  refine ⟨A,B,P,hdata,?_,?_,?_,hfree,?_⟩
  · intro p T j hj
    exact ⟨(hnorm p T j hj).1,(hnorm p T j hj).2.trans (ENNReal.ofReal_le_ofReal hCC₀),
      fun m hm' => (hclose p T j hj m ((le_max_left _ _).trans hm')).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCC₀ (Real.exp_pos _).le))⟩
  · intro T j hj
    simp only [B,dite_eq_left hj]
    refine ⟨(hbound T j hj).trans (ENNReal.ofReal_le_ofReal hCM),fun p => ?_⟩
    have hp := p.property
    have hl : 1 ≤ p.val.2.toReal := by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp.2.2.2.ne hp.2.2.1
    let E := p.val.1^θ+p.val.2.toReal^(-θ)
    have hE : 0 ≤ E := add_nonneg (Real.rpow_nonneg hp.1.le _)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    rcases hchoose hp.1 hl with ⟨m,hm',hd,hl',hr⟩ | he
    · have h := hplaneClose T j hj hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 m hm' hd hl'
      rw [dite_eq_left hp] at h
      have hπ := (projectedPositionVariation.1 p.val.2 hp.2.2.1 hp.2.2.2 a.positions).1
      have hmap := ordinaryVariation_map_le (A p T j-B₀ T j hj) hπ
      let proj : PositionMeasures a.positions →ₗ[ℝ] PositionMeasures a.positions :=
        VectorMeasure.mapₗ (projectPositions p.val.2)
      change weightedVariation 1 (proj (A p T j-B₀ T j hj)) ≤ _ at hmap
      rw [map_sub] at hmap
      change weightedVariation 1 ((A p T j).map (projectPositions p.val.2) -
        (B₀ T j hj).map (projectPositions p.val.2)) ≤ _ at hmap
      rw [(hnorm p T j hj).1] at hmap
      refine hmap.trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
      calc
        _ ≤ M*(U*E) := mul_le_mul_of_nonneg_left hr hM.le
        _ ≤ C*E := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [hM, show 0 ≤ M*U by positivity]) hE
    · have hπ := (projectedPositionVariation.1 p.val.2 hp.2.2.1 hp.2.2.2 a.positions).1
      refine (weightedVariation_sub 1 _ _).trans ((add_le_add
        ((hnorm p T j hj).2.trans (ENNReal.ofReal_le_ofReal hMM))
        ((ordinaryVariation_map_le _ hπ).trans (hbound T j hj))).trans ?_)
      rw [← ENNReal.ofReal_add hM.le hM.le]
      apply ENNReal.ofReal_le_ofReal
      change 1 ≤ U*E at he
      have h := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*M by positivity)
      change M+M ≤ (M+2*M*U)*E
      nlinarith only [h,show 0 ≤ M*E by positivity]
  · intro T j hj hα
    have h := hlim T j hj
    have hh (m : ℕ) :
        (if hp : 0 < diagonalCutoff αmax m ∧ diagonalCutoff αmax m ≤ 1 ∧
          1 ≤ diagonalPeriod m ∧ diagonalPeriod m < ⊤ then
          A ⟨(diagonalCutoff αmax m,diagonalPeriod m),hp⟩ T j else 0) = A (diagonalTorus hα m) T j :=
      dite_eq_left (diagonalTorus hα m).property
    simpa only [B,dite_eq_left hj,hh] using h
  · intro p T Ω _ Q _ ξ hξ v hw μ hμ
    obtain ⟨ν,hν,herr⟩ := hobs p T Ω Q ξ hξ v hw μ hμ
    exact ⟨ν,hν,herr.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCC₀ (pow_nonneg hw.coupling_pos.le _)))⟩

end KPZ.Expansion
