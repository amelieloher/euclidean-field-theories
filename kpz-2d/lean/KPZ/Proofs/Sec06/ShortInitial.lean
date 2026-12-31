module

public import KPZ.Proofs.Sec06.ShortInitial.LongCase
public import KPZ.Statements.Sec06.ObservationExpansion
import KPZ.Proofs.Sec06.ShortInitial.Rate
import KPZ.Proofs.Sec06.ShortInitial.Expectation
import KPZ.Proofs.Sec06.Expansion.GaussianMoment

/-! Step 6 of Theorem 6.4, adjoining the short initial positions. -/

open MeasureTheory KPZ KPZ.ShortInitial
open scoped ENNReal

public theorem KPZ.observationExpansion_of_longInitial (h : KPZ.LongInitialExpansion) :
    KPZ.ObservationExpansion.Stmt := by
  intro η k n
  let N := max (4*k+4) (2*n + n*(2*k+1))
  obtain ⟨u, θ, C, hu, hθ, hC, hlong⟩ := h η (2*k+1) N
  obtain ⟨K, hK, hweight⟩ := weight_comparison hC
  let D₀ := max (max C (coefficientSum k n * (2^n * C)))
    (coefficientSum k n * (2^n * C + 4^N * K * C))
  let H := (((2*k+1 : ℕ) : ℝ)+2) * C
  let D₁ := n * (H + C) + coefficientSum k n * (((k : ℝ)+2) * 2^n * C)
  let D := max D₀ D₁
  have h₀ : D₀ ≤ D := le_max_left _ _
  have hD : C ≤ D := (le_max_left _ _).trans ((le_max_left _ _).trans h₀)
  have hbig : coefficientSum k n * (2^n * C) ≤ D := (le_max_right _ _).trans ((le_max_left _ _).trans h₀)
  refine ⟨min u 1, min θ 1, D, lt_min hu one_pos, lt_min hθ one_pos, hC.trans_le hD, ?_⟩
  intro a ha
  have hsize (s : ℕ) (hs : s ∈ terms a k) : (augmented a s).size ≤ N := by
    have hq : a.initialShort ≤ n := by
      unfold ObservationShape.size ObservationShape.positions at ha
      omega
    have hmul := Nat.mul_le_mul_right (2*k+1) hq
    rw [augmented_size]
    simp only [terms, Finset.mem_range] at hs
    unfold N
    omega
  choose! A B hAB using fun s (hs : s ∈ terms a k) =>
    hlong (augmented a s) rfl (hsize s hs)
  refine ⟨fun d l T j => assemble a k l T (fun s => A s d l T j),
    fun T j => assemble a k ⊤ T (fun s => B s T j), ?_, ?_, ?_, ?_⟩
  · intro j hj S hS
    have hj' : j ≤ 2*k+1 := by omega
    constructor
    · exact assemble_measurable a k ⊤ (fun s T => B s T j)
        (fun s hs U hU => ((hAB s hs).1 j hj' U hU).1) S hS
    · intro d l
      exact assemble_measurable a k l (fun s T => A s d l T j)
        (fun s hs U hU => ((hAB s hs).1 j hj' U hU).2 d l) S hS
  · intro T hT l hl d hd hd'
    let ν (s : ℕ) := if l = ⊤ then B s T else A s d l T
    have hlongData (s) (hs : s ∈ terms a k) := (hAB s hs).2.1 T hT l hl d hd hd'
    have he : (if l = ⊤ then (fun j => assemble a k ⊤ T (fun s => B s T j))
        else (fun j => assemble a k l T (fun s => A s d l T j))) =
        (fun j => assemble a k l T (fun s => ν s j)) := by
      by_cases htop : l = ⊤
      · subst l
        simp only [ν, ↓reduceIte]
      · simp only [ν, ite_eq_right htop]
    dsimp only
    rw [he]
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      exact assemble_gaussian hl T k n a ha hC hD hbig (fun s => ν s j)
        (fun s hs => (hlongData s hs).1 j (by omega))
    · exact assemble_free a k hl hT (fun s => ν s 0) (fun s hs => (hlongData s hs).2.1)
    · intro j hj
      exact assemble_cancel a k j hl hT (fun s => ν s j)
        (fun s hs => (hlongData s hs).2.2 j (by omega))
  · intro T hT d hd hd' l hl hlt
    have hproj (j) (hj : j ≤ k) := assemble_projected a k hl hT (fun s => A s d l T j)
      (fun s hs => ((hAB s hs).2.2.1 T hT d hd hd' l hl hlt).1 j (by omega))
    refine ⟨hproj, fun j hj => ⟨?_, ?_⟩⟩
    · have hgauss := assemble_gaussian hl T k n a ha hC hD hbig (fun s => A s d l T j)
        (fun s hs => by
          have H := (hAB s hs).2.1 T hT l hl d hd hd'
          simp only [ite_eq_right hlt.ne] at H
          exact H.1 j (by omega))
      refine le_trans (lintegral_mono fun X => ENNReal.ofReal_le_ofReal ?_) hgauss
      exact Real.one_le_exp_iff.mpr (div_nonneg (sq_nonneg _) (hC.le.trans hD))
    · exact assemble_rate hl hlt hT hd hd' hC hK k n N a ha ((le_max_right _ _).trans h₀)
        (fun s => A s d l T j) (fun s => B s T j) (hproj j hj)
        (fun s hs => (((hAB s hs).2.2.1 T hT d hd hd' l hl hlt).2 j (by omega)).2)
        (fun s hs => by
          have H := (hAB s hs).2.1 T hT ⊤ le_top d hd hd'
          simp only [↓reduceIte] at H
          exact H.1 j (by omega))
        (fun s hs => hweight hl hlt hT a s N (hsize s hs))
  · intro Ω _ P _ l ξ hξ hl hlt d v hw μ hμ T hT
    have hw' : WeakCoupling η u d v :=
      { hw with coupling_le := hw.coupling_le.trans (min_le_left _ _) }
    have hu' := hw.coupling_pos
    have hu₁ := hw.coupling_le.trans (min_le_right _ _)
    have hprob := sample_probability hl hlt hw' hT.1 hξ hμ
    have height (r : ℕ) (hr : r ≤ 2) :
        Integrable (fun z => heightFactor η d v ξ T a z ^ r) (observationInputLaw μ P) ∧
        (∫ z, heightFactor η d v ξ T a z ^ r ∂observationInputLaw μ P) ≤ H := by
      have hs : (heights a r).size ≤ N := by
        have h₁ := Nat.mul_le_mul_left a.firstPower hr
        have h₂ := Nat.mul_le_mul_left a.secondPower hr
        unfold ObservationShape.size at ha
        simp only [N, heights, ObservationShape.size, ObservationShape.positions]
        omega
      obtain ⟨A', _, _, _, hc, he⟩ := hlong (heights a r) rfl hs
      obtain ⟨ν, hν, herr⟩ := he Ω P l ξ hξ hl hlt d v hw' μ hμ T hT
      exact height_moment a r hprob hν (2*k+1) hu'.le hu₁ hC.le (A' d l T) herr
        (fun j hj => ((hc T hT d hw.d_pos hw.d_le_one l hl hlt).2 j hj).1)
    have hi : Integrable (heightFactor η d v ξ T a) (observationInputLaw μ P) := by
      simpa only [pow_one] using (height 1 (by decide)).1
    obtain ⟨ρ, hρ⟩ := observation_exists hl hlt hw' hT.1 hξ hμ a hi
    refine ⟨ρ, hρ, ?_⟩
    have hcopies : (copies k).size ≤ N := le_max_left _ _
    obtain ⟨A', B', _, hcancel, _, he⟩ := hlong (copies k) rfl hcopies
    obtain ⟨ν', hν', herr'⟩ := he Ω P l ξ hξ hl hlt d v hw' μ hμ T hT
    have hz := hcancel T hT l hl d hw.d_pos hw.d_le_one
    simp only [ite_eq_right hlt.ne] at hz
    have hZ := normalizer_moment k hl hT hprob hν' hu'.le hC.le (A' d l T) herr' hz.2.2
    choose! ν hν using fun s (hs : s ∈ terms a k) =>
      (hAB s hs).2.2.2 Ω P l ξ hξ hl hlt d v hw' μ hμ T hT
    have hcoeff (s) (hs : s ∈ terms a k) :=
      (hAB s hs).2.2.1 T hT d hw.d_pos hw.d_le_one l hl hlt
    have hproj (j) (hj : j ≤ k) := assemble_projected a k hl hT (fun s => A s d l T j)
      (fun s hs => (hcoeff s hs).1 j (by omega))
    apply dual hl hlt (Expansion.projected_sub hρ.1
      (Expansion.projected_sum _ _ (fun j hj => Expansion.projected_smul
        (hproj j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) _)))
    intro f hf hp hb
    rw [signed_sub _ _ hf hb]
    have htest := expectation_bound hl hlt hT a k n ha hu' hC.le
      (show 0 ≤ H by unfold H; positivity) hprob (height 2 le_rfl) hZ hρ ν
      (fun s hs => (hν s hs).1) hf hp hb
    have htr := assemble_truncate hl hT a k n ha hu'.le hu₁ hC.le ν (fun s => A s d l T)
      (fun s hs => (hν s hs).2) (fun s hs j hj => ((hcoeff s hs).2 j hj).1) hf hp hb
    refine (abs_sub_le _ (integrateSigned (assemble a k l T ν) f) _).trans
      ((add_le_add htest htr).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (show D₁ ≤ D from le_max_right _ _) (by positivity)
