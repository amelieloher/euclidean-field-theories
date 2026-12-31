module

public import SigmaModel.Proofs.Tilt.RectangleMoments.Localized
public import SigmaModel.Proofs.Tilt.RectangleMoments.Scales
public import SigmaModel.Proofs.Cal.TiltProjection.Proof

/-! The three rectangle moment estimates, P2:L5335–5351. -/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel.TiltRectangleMoments

open Compact Stiff Cal Tilt

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Rules}
  {E : Reference D true} {k : Fin (s.J + 1)} [NeZero (s.sideAt true k / s.mesh)]
  {j : ℕ} {hj : j ≤ s.J} {A : Finset (Site 0 0)} {u : A × Fin s.n → ℝ}
  {h b : ℕ} {o : s.LevelSite true (Fin.last s.J)}

namespace LocalData

variable (L : LocalData E r k j hj A u o h b)

noncomputable abbrev rawMean (_L : LocalData E r k j hj A u o h b) (S : Measure (Run s true))
    (x : s.LevelSite true (Fin.last s.J)) (a : ℕ) :=
  ∫ z, vertexTest E k j hj A u x (z.ωApp k) ^ a ∂S

noncomputable abbrev runMean (_L : LocalData E r k j hj A u o h b) (S : Measure (Run s true))
    (x : s.LevelSite true (Fin.last s.J)) (a : ℕ) :=
  ∫ z, runTest hs j hj A u x z ^ a ∂S

noncomputable abbrev fiberMean (L : LocalData E r k j hj A u o h b) (fixed : VArray s true k)
    (i : Tile h b) (x : s.LevelSite true (Fin.last s.J)) (a : ℕ) (w : VArray s true k) :=
  ∫ z, L.test i x z ^ a ∂L.fiber fixed i w

/-- Pointwise localization error inside any law of runs. -/
theorem run_power_error (fixed : VArray s true k) (i : Tile h b) (a : ℕ)
    {x : s.LevelSite true (Fin.last s.J)} (hx : x ∈ trimmed o i 2)
    (S : Measure (Run s true)) [IsProbabilityMeasure S] :
    |(∫ z, L.test i x z ^ a ∂S.map (Run.ωApp k)) - L.rawMean S x a| ≤
      a * L.bound ^ (a - 1) * L.local_error := by
  have hm := (measurable_omegaApp (s := s) k).aemeasurable (μ := S)
  have : IsProbabilityMeasure (S.map (Run.ωApp k)) :=
    (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
  have ht := L.power_error fixed i a hx (S.map (Run.ωApp k))
  rw [integral_map hm ((L.test_measurable x).pow_const a).aestronglyMeasurable] at ht
  exact ht

theorem local_fiber_gap (fixed : VArray s true k) (i : Tile h b) (w : VArray s true k)
    (a : ℕ) (S : Measure (Run s true)) [IsProbabilityMeasure S] {ε : ℝ}
    (herror : a * L.bound ^ (a - 1) * L.local_error ≤ ε)
    (hlift : ∀ x, L.fiberMean fixed i x a w = ∫ z, L.test i x (z.ωApp k) ^ a ∂S)
    (hcompare : ∑ x ∈ trimmed o i 2, |L.rawMean S x a - L.runMean (E.T0 S) x a| ≤
      ε * (trimmed o i 2).card) :
    ∑ x ∈ trimmed o i 2, |L.fiberMean fixed i x a w - L.runMean (E.T0 S) x a| ≤
      (2 * ε) * (trimmed o i 2).card := by
  classical
  have hm := (measurable_omegaApp (s := s) k).aemeasurable (μ := S)
  have hpoint (x : _) (hx : x ∈ trimmed o i 2) :
      |L.fiberMean fixed i x a w - L.rawMean S x a| ≤ ε := by
    rw [hlift x, ← integral_map hm ((L.measurable_test fixed i x).pow_const a).aestronglyMeasurable]
    exact (L.run_power_error fixed i a hx S).trans herror
  calc
    _ ≤ ∑ x ∈ trimmed o i 2, (ε + |L.rawMean S x a - L.runMean (E.T0 S) x a|) :=
      Finset.sum_le_sum fun x hx => (abs_sub_le _ _ _).trans
        (add_le_add (hpoint x hx) le_rfl)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      linarith

theorem lower_fiber_sum (fixed : VArray s true k) (i : Tile h b) (w : VArray s true k)
    (a : ℕ) (S : Measure (Run s true)) {ε : ℝ}
    (hgap : ∑ x ∈ trimmed o i 2, |L.fiberMean fixed i x a w - L.runMean (E.T0 S) x a| ≤
      (2 * ε) * (trimmed o i 2).card)
    (hind : ∑ x ∈ trimmed o i 2, |L.runMean (E.T0 S) x a - L.runMean E.P x a| ≤
      ε * (trimmed o i 2).card) :
    ∑ x ∈ trimmed o i 2, |L.fiberMean fixed i x a w - L.runMean E.P x a| ≤
      (3 * ε) * (trimmed o i 2).card := by
  exact (Finset.sum_le_sum (fun x _ => abs_sub_le (L.fiberMean fixed i x a w)
    (L.runMean (E.T0 S) x a) (L.runMean E.P x a))).trans (by
      rw [Finset.sum_add_distrib]
      linarith)

theorem higher_fiber_sum (fixed : VArray s true k) (i : Tile h b) (w : VArray s true k)
    (a : ℕ) (S : Measure (Run s true)) {ε C : ℝ}
    (hgap : ∑ x ∈ trimmed o i 2, |L.fiberMean fixed i x a w - L.runMean (E.T0 S) x a| ≤
      (2 * ε) * (trimmed o i 2).card)
    (hhigh : ∀ x, L.runMean (E.T0 S) x a ≤ C) :
    ∑ x ∈ trimmed o i 2, L.fiberMean fixed i x a w ≤
      (C + 2 * ε) * (trimmed o i 2).card := by
  calc
    _ ≤ ∑ x ∈ trimmed o i 2, (C + |L.fiberMean fixed i x a w - L.runMean (E.T0 S) x a|) := by
      refine Finset.sum_le_sum fun x _ => ?_
      linarith [hhigh x, le_abs_self (L.fiberMean fixed i x a w - L.runMean (E.T0 S) x a)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      linarith

theorem tilted_fiber_sum (fixed : VArray s true k) (a : ℕ)
    (S : Measure (Run s true)) [IsProbabilityMeasure S] {ε : ℝ}
    (herror : a * L.bound ^ (a - 1) * L.local_error ≤ ε)
    (d : Tile h b → ℝ)
    (hTV : ∀ i x, |(∫ w, L.fiberMean fixed i x a w ∂S.map (Run.ωApp k)) -
      ∫ z, L.test i x z ^ a ∂S.map (Run.ωApp k)| ≤ 2 * L.bound ^ a * d i)
    (hgeo : b ≤ s.sideAt true s.J)
    (hcompare : ∑ i : Tile h b, ∑ x ∈ trimmed o i 2,
      |L.rawMean S x a - L.runMean S x a| ≤
        ε * (Fintype.card (Tile h b) * ((b - 4 * collar b : ℕ) : ℝ)^2))
    (havg : 2 * L.bound ^ a * (∑ i, d i) ≤ ε * (Fintype.card (Tile h b) : ℝ)) :
    ∑ i : Tile h b, ∑ x ∈ trimmed o i 2,
      |(∫ w, L.fiberMean fixed i x a w ∂S.map (Run.ωApp k)) - L.runMean S x a| ≤
        (3 * ε) * (Fintype.card (Tile h b) * ((b - 4 * collar b : ℕ) : ℝ)^2) := by
  classical
  let n := ((b - 4 * collar b : ℕ) : ℝ)^2
  have hcard (i : Tile h b) : ((trimmed o i 2).card : ℝ) = n := by
    rw [trimmed_card o i 2 hgeo]
    norm_num [n]
  have hpoint (i : Tile h b) (x : _) (hx : x ∈ trimmed o i 2) :
      |(∫ w, L.fiberMean fixed i x a w ∂S.map (Run.ωApp k)) - L.runMean S x a| ≤
        (2 * L.bound ^ a * d i + ε) + |L.rawMean S x a - L.runMean S x a| := by
    refine (abs_sub_le _ (L.rawMean S x a) _).trans (add_le_add ?_ le_rfl)
    exact (abs_sub_le _ (∫ z, L.test i x z ^ a ∂S.map (Run.ωApp k)) _).trans
      (add_le_add (hTV i x) ((L.run_power_error fixed i a hx S).trans herror))
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum (hpoint i)).trans ?_
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
  have hsum : ∑ i : Tile h b, n * (2 * L.bound ^ a * d i) =
      n * (2 * L.bound ^ a * ∑ i, d i) := by rw [Finset.mul_sum, Finset.mul_sum]
  rw [hsum]
  have h1 := mul_le_mul_of_nonneg_left havg (sq_nonneg ((b - 4 * collar b : ℕ) : ℝ))
  dsimp [n] at *
  nlinarith [hcompare]

end LocalData

theorem t0_idempotent (hE : E.Valid r) (T : Measure (Run s true)) [IsProbabilityMeasure T]
    (hT : T ≪ E.P) : E.T0 (E.T0 T) = E.T0 T := by
  have h := (CalTiltProjection.proof r s hs D E hE T inferInstance hT (Fin.last s.J)).2.2.2.2.1
  unfold Reference.T0 at *
  rw [h]

end SigmaModel.TiltRectangleMoments
