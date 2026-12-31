module

public import SigmaModel.Proofs.Grad.SourceBound.RemainderBound
public import SigmaModel.Proofs.Compact.Quartic.Geometry

/-!
# GradSourceBound, Taylor estimates used by the source
P2:L3126–3129 and P2:L3148–3159. Use the Taylor bounds at twice the desired
exponent and retain the larger exponent for the Hölder product.
-/

public section

namespace SigmaModel.GradSourceBound

open Compact Stiff Grad MeasureTheory
open scoped NNReal ENNReal

variable {g : Grid} {d : ℕ} {D : ConditionalData g d}
variable {V : Config g.Y (d+1)} {E : Frame d g.X}

structure TaylorInput (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
    (r : ℝ≥0) (η c J C : ℝ) : Prop where
  coord : ∀ x, LpBound (Law D V E) (r+r) (fun z => euclidSite z x)
    (C * edgeAverage η (Bg.ambientConfig V) (g.index x)^3 + J * D.b ^ (-(1/2 : ℝ)))
  jets : ∀ (j : ℕ), 1 ≤ j → j ≤ 3 → ∀ (I : Fin j → g.X ⊕ g.Y) (x : g.X),
    (∃ l, I l = Sum.inl x) →
    ∀ (v : Fin j → Amb d × Amb (d+1)), (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) →
    LpBound (Law D V E) (r+r) (fun z => conditionalJet (conditionalRemainder D V E) V z I v)
      (J * localScale D η V x^(4-j) * Real.exp (-c * diameter (blockLabel g ∘ I)))

theorem TaylorInput.readout {r : ℝ≥0} {η c J C R : ℝ}
    [IsProbabilityMeasure (Law D V E)] (h : TaylorInput D V E r η c J C)
    (hb : 0 ≤ D.b) (hJ : 0 ≤ J) (hC : 0 ≤ C) (hη : 0 ≤ η) (hc : 4*η ≤ c)
    (hR : ∀ x, edgeAverage η (Bg.ambientConfig V) (g.index x) ≤ R) :
    TaylorBounds D V E r η J (C*R^2+J) := by
  have hr : r ≤ r+r := le_add_of_nonneg_right (by positivity)
  have hcomp (x : g.X) (Y : g.Y) (I : Fin 2 → g.X ⊕ g.Y)
      (hI : (blockLabel g ∘ I) 0 = g.index x ∧ (blockLabel g ∘ I) 1 = Y) :
      Real.exp (-c * diameter (blockLabel g ∘ I)) ≤
        Real.exp (-(4*η) * siteDist (g.index x) Y) := by
    have he := CompactQuartic.dist_le_diameter (blockLabel g ∘ I) 0 1
    rw [hI.1,hI.2] at he
    have he' : (siteDist (g.index x) Y : ℝ) ≤ diameter (blockLabel g ∘ I) := by exact_mod_cast he
    apply Real.exp_le_exp.mpr
    rw [neg_mul, neg_mul]
    exact neg_le_neg (mul_le_mul hc he' (Nat.cast_nonneg _) (by linarith only [hη,hc]))
  constructor
  · intro x u hu
    have hh := h.jets 1 (by norm_num) (by norm_num) ![Sum.inl x] x ⟨0,rfl⟩ ![(u,0)]
      (fun i => by fin_cases i; simpa using hu)
    exact (hh.mono_exp hr).weaken (mul_le_of_le_one_right
      (mul_nonneg hJ (pow_nonneg (localScale_nonneg D hb η V x) 3))
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (by linarith only [hc,hη]) (Nat.cast_nonneg _))))
  · intro x Y u v hu hv
    have hh := h.jets 2 (by norm_num) (by norm_num) ![Sum.inl x,Sum.inr Y] x ⟨0,rfl⟩
      ![(u,0),(0,v)] (fun i => by fin_cases i <;> simp [hu,hv])
    refine (hh.mono_exp hr).weaken ?_
    exact mul_le_mul_of_nonneg_left (hcomp x Y _ ⟨rfl,rfl⟩)
      (mul_nonneg hJ (sq_nonneg _))
  · intro x y u v hu hv
    have hh := h.jets 2 (by norm_num) (by norm_num) ![Sum.inl x,Sum.inl y] x ⟨0,rfl⟩
      ![(u,0),(v,0)] (fun i => by fin_cases i <;> simp [hu,hv])
    exact hh.weaken (mul_le_mul_of_nonneg_left (hcomp x (g.index y) _ ⟨rfl,rfl⟩)
      (mul_nonneg hJ (sq_nonneg _)))
  · intro x
    refine (h.coord x).weaken ?_
    let t := edgeAverage η (Bg.ambientConfig V) (g.index x)
    let s := D.b ^ (-(1/2 : ℝ))
    have ht : 0 ≤ t := edgeAverage_nonneg ..
    have hs : 0 ≤ s := Real.rpow_nonneg hb _
    have h1 : t^3 ≤ R^2*t :=
      (show t^3 = t^2*t by ring).trans_le (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ ht (hR x) 2) ht)
    change C*t^3 + J*s ≤ (C*R^2+J)*(s+t)
    have he := mul_le_mul_of_nonneg_left h1 hC
    nlinarith only [he, mul_nonneg hJ ht, mul_nonneg (mul_nonneg hC (sq_nonneg R)) hs]

end SigmaModel.GradSourceBound
