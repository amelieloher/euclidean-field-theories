module

public import KPZ.Proofs.Sec06.ShortInitial.LongCase
import KPZ.Proofs.Sec06.Expansion.LongInitialMoments
import KPZ.Proofs.Sec06.Expansion.LongInitialCancellation
import KPZ.Proofs.Sec06.Expansion.LimitProperties
import KPZ.Proofs.Sec06.Expansion.TorusTime

/-! Steps 1–5 of the expansion of observations, the proof of Theorem 6.4. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace KPZ

open Expansion

private def observationTimeClip (t : ℝ) : Icc (0:ℝ) 1 :=
  ⟨max 0 (min t 1),le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩

private theorem clip_eq {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    observationTimeClip t = ⟨t,ht⟩ :=
  Subtype.ext (by simp [observationTimeClip,min_eq_left ht.2,max_eq_right ht.1])

private theorem moment_increase {m : ℕ} (l : ℝ≥0∞) (ν : PositionMeasures m)
    {C D : ℝ} (hC : 0 < C) (h : C ≤ D)
    (hb : (∫⁻ X, ENNReal.ofReal (Real.exp ((⨆ i, torusNorm l (X i))^2/C)) ∂ν.totalVariation)
      ≤ ENNReal.ofReal C) :
    (∫⁻ X, ENNReal.ofReal (Real.exp ((⨆ i, torusNorm l (X i))^2/D)) ∂ν.totalVariation)
      ≤ ENNReal.ofReal D :=
  (lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_left (sq_nonneg _) hC h))).trans
      (hb.trans (ENNReal.ofReal_le_ofReal h))

public theorem longInitialExpansion : LongInitialExpansion := by
  classical
  intro η k n
  obtain ⟨u,C,θ,c,a₀,α,N₀,αs,αo,hu,hC,hθ,hc,ha₀,hα,hN₀,hs,ho,h⟩ :=
    longInitialPlanarExpansion η k n
  have hα₀ : 0 ≤ α := zero_le_three.trans hα
  have hs' (m q) := (hs m).1.trans ((hs m).2.monotone (Nat.zero_le q))
  have ho' (m r q) := (ho m r).1.trans ((ho m r).2.monotone (Nat.zero_le q))
  obtain ⟨D,hD,hmom⟩ := longInitialMoments η k n ha₀ hc hC hα₀ hN₀ hs' ho'
  refine ⟨u,θ,max C D,hu,hθ,hC.trans_le (le_max_left _ _),?_⟩
  rintro ⟨m,short,b,e,r,s⟩ hshort hn
  change short = 0 at hshort
  subst short
  let a : ObservationShape := ⟨m,0,b,e,r,s⟩
  have hn' : m+b+e+r+s ≤ n := hn
  obtain ⟨A,B,P,hdata,hA,hB,hlim,hfree,hobs⟩ := h m b e r s hn
  let F (d : ℝ) (l : ℝ≥0∞) (t : ℝ) :=
    if hp : 0 < d ∧ d ≤ 1 ∧ 1 ≤ l ∧ l < ⊤ then A ⟨(d,l),hp⟩ (observationTimeClip t) else 0
  refine ⟨F,fun t => B (observationTimeClip t),?_,?_,?_,?_⟩
  · intro j hj S hS
    have hm (p : FiniteTorus) := torusCoefficient_measurable p.property.2.2.1
      p.property.2.2.2 p.property.1 p.property.2.1 hu hC.le a k (A p) (hobs p) j hj S hS
    have ht : Measurable observationTimeClip :=
      (measurable_const.max (measurable_id.min measurable_const)).subtype_mk
    refine ⟨(variationLimit_measurable (fun i T => A (diagonalTorus hα₀ i) T j)
      (fun T => B T j) S (fun i => hm _) (fun T => hlim T j hj hα₀)).comp ht,?_⟩
    intro d l
    by_cases hp : 0 < d ∧ d ≤ 1 ∧ 1 ≤ l ∧ l < ⊤
    · simp only [F,dite_eq_left hp]
      exact (hm ⟨(d,l),hp⟩).comp ht
    · simp only [F,dite_eq_right hp]
      exact measurable_const
  · intro t ht l hl d hd hd₁
    let T : Icc (0:ℝ) 1 := ⟨t,ht⟩
    have hm (j) (hj : j ≤ k) := hmom hn' T (fun p => A p T j) (B T j)
      (fun p => P p T) (fun p => hdata p T) j hj (fun p => (hA p T j hj).2)
      (hB T j hj).1 (hlim T j hj hα₀)
    have hz := longInitialCancellation (hα := hα₀) (C := C) (N₀ := N₀) (a₀ := a₀) η k n hc hs' ho' hn' T (fun p => A p T) (B T) (fun p => P p T)
      (fun p => hdata p T) (fun p j hj => (hA p T j hj).2.2) (fun j hj => hlim T j hj hα₀)
    by_cases htop : l = ⊤
    · subst l
      simp only [ite_true,clip_eq ht]
      exact ⟨fun j hj => moment_increase _ _ hD (le_max_right _ _) (hm j hj).2,
        fun f hf _ hb => planeFree_of_diagonal hα₀ ht.1 a (fun p => A p T 0) (B T 0)
          (hlim T 0 (Nat.zero_le _) hα₀) (fun p => (hA p T 0 (Nat.zero_le _)).1)
          (fun p => hfree p T) hf hb,hz.2⟩
    · let p : FiniteTorus := ⟨(d,l),hd,hd₁,hl,lt_top_iff_ne_top.mpr htop⟩
      simp only [ite_eq_right htop,F,dite_eq_left (show 0 < d ∧ d ≤ 1 ∧ 1 ≤ l ∧ l < ⊤ from p.property),clip_eq ht]
      exact ⟨fun j hj => moment_increase _ _ hD (le_max_right _ _) ((hm j hj).1 p),
        hfree p T,hz.1 p⟩
  · intro t ht d hd hd₁ l hl hlt
    let p : FiniteTorus := ⟨(d,l),hd,hd₁,hl,hlt⟩
    let T : Icc (0:ℝ) 1 := ⟨t,ht⟩
    simp only [F,dite_eq_left (show 0 < d ∧ d ≤ 1 ∧ 1 ≤ l ∧ l < ⊤ from p.property),clip_eq ht]
    refine ⟨fun j hj => (hA p T j hj).1,fun j hj => ⟨((hA p T j hj).2.1).trans
      (ENNReal.ofReal_le_ofReal (le_max_left _ _)),((hB T j hj).2 p).trans ?_⟩⟩
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg (Real.rpow_nonneg hd.le _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)))
  · intro Ω _ Q _ l ξ hξ hl hlt d v hw μ hμ t ht
    let p : FiniteTorus := ⟨(d,l),hw.d_pos,hw.d_le_one,hl,hlt⟩
    obtain ⟨ν,hν,herr⟩ := hobs p ⟨t,ht⟩ Ω Q ξ hξ v hw μ hμ
    refine ⟨ν,hν,?_⟩
    simp only [F,dite_eq_left (show 0 < d ∧ d ≤ 1 ∧ 1 ≤ l ∧ l < ⊤ from p.property),clip_eq ht]
    exact le_trans herr (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (pow_nonneg hw.coupling_pos.le _)))

end KPZ
