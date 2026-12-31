module

public import SigmaModel.Proofs.Stiff.InitialGrid.Pole
public import SigmaModel.Proofs.Compact.Quartic.Quadratic
import SigmaModel.Proofs.Compact.Quartic.Geometry
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-!
# Jets of the normalized quadratic form through order eight

For CompactInitialGrid (P2:L2817). The bounds of CompactQuarticJets for the quadratic form of a
matrix with exponentially decaying entries, here through order eight and linear in the amplitude.
-/

public section

open SigmaModel.Compact SigmaModel.CompactQuartic Set

namespace SigmaModel.CompactInitialGrid

variable {R n : ℕ} [NeZero R]

private theorem pair_uniform (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (e e' : Sph n) (m : ℕ), m ≤ 8 →
      ∀ (a : Fin m → Amb n × Amb n), (∀ j, ‖a j‖ ≤ 1) →
        |iteratedFDeriv ℝ m pairFunction ((e : Amb n), (e' : Amb n)) a| ≤ B := by
  let S : Set (Amb n × Amb n) := Metric.sphere 0 1 ×ˢ Metric.sphere 0 1
  have hS : IsCompact S := (isCompact_sphere (0 : Amb n) 1).prod (isCompact_sphere (0 : Amb n) 1)
  have hc (m : ℕ) : ContinuousOn (iteratedFDeriv ℝ m (pairFunction (n := n))) S := by
    intro p hp
    have h₁ : p.1 ≠ 0 := by
      intro h
      have := hp.1
      simp [h] at this
    have h₂ : p.2 ≠ 0 := by
      intro h
      have := hp.2
      simp [h] at this
    exact ((pair_smooth h₁ h₂).continuousAt_iteratedFDeriv
      (by exact WithTop.coe_le_coe.mpr le_top)).continuousWithinAt
  choose A hA using fun m : ℕ => hS.exists_bound_of_continuousOn (hc m)
  refine ⟨1 + ∑ m ∈ Finset.range 9, |A m|, by positivity, ?_⟩
  intro e e' m hm a ha
  have hp : ((e : Amb n), (e' : Amb n)) ∈ S := ⟨e.property, e'.property⟩
  have h := Finset.single_le_sum (f := fun m => |A m|)
    (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega : m < 9))
  calc
    _ ≤ ‖iteratedFDeriv ℝ m pairFunction ((e : Amb n), (e' : Amb n))‖ * ∏ j, ‖a j‖ :=
      ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ ‖iteratedFDeriv ℝ m pairFunction ((e : Amb n), (e' : Amb n))‖ * 1 := by
      gcongr
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => ha j)
    _ ≤ _ := by
      rw [mul_one]
      linarith [hA m _ hp, le_abs_self (A m)]

/-- Jets and local changes of the jets of a normalized quadratic form, uniformly in the side. -/
theorem quadratic_jets (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ (R : ℕ) [NeZero R] (K : Matrix (Site R R) (Site R R) ℝ) (C : ℝ), 0 ≤ C →
      (∀ x y, |K x y| ≤ C * Real.exp (-(2 * a) * siteDist x y)) →
      ∀ (m : ℕ), 1 ≤ m → m ≤ 8 → ∀ (I : Fin m → Site R R) (v : Fin m → Amb n),
      (∀ j, ‖v j‖ ≤ 1) → ∀ q : Config (Site R R) n,
      |jet (spinQuadratic K) q I v| ≤ Q * C * Real.exp (-a * diameter I) ∧
      ∀ (q' : Config (Site R R) n) (j : Fin m) (l : ℕ),
        (∀ x, siteDist x (I j) ≤ l → q x = q' x) →
        |jet (spinQuadratic K) q I v - jet (spinQuadratic K) q' I v| ≤
          Q * C * Real.exp (-a * l) := by
  obtain ⟨B, hB, hpair⟩ := pair_uniform n
  obtain ⟨M, hM, hmass⟩ := exp_mass ha
  refine ⟨2 * B * M, by positivity, ?_⟩
  intro R _ K C hC hK m hm hm' I v hv q
  let p (q : Config (Site R R) n) (x y : Site R R) :=
    iteratedFDeriv ℝ m pairFunction ((q x : Amb n), (q y : Amb n))
      (fun i => pairProjection x y (Pi.single (I i) (v i)))
  have hp (r : Config (Site R R) n) (x y : Site R R) : |p r x y| ≤ B :=
    hpair (r x) (r y) m hm' _ (fun k => pairProjection_single_norm x y (I k) (v k) (hv k))
  have hzero (r : Config (Site R R) n) (x y : Site R R) (j : Fin m) (hx : x ≠ I j)
      (hy : y ≠ I j) : p r x y = 0 := pairJet_zero r I v x y j hx hy
  have half (x y : Site R R) (z : ℝ) : |K x y / 2 * z| = |K x y| * |z| / 2 := by
    rw [abs_mul, abs_div, abs_two]
    ring
  constructor
  · rw [quadratic_jet_sum]
    change |∑ x, ∑ y, K x y / 2 * p q x y| ≤ _
    refine (pair_sum_bound _ (I ⟨0, hm⟩) (B := B * C * Real.exp (-a * diameter I))
      (by positivity) (hmass R _) (a := a) (fun x y => ?_) (fun x y hx hy => ?_)).trans_eq
      (by ring)
    · by_cases h : ∀ j, I j = x ∨ I j = y
      · have hd : (diameter I : ℝ) ≤ siteDist x y := by exact_mod_cast diameter_pair I x y h
        have he : Real.exp (-(2 * a) * siteDist x y) ≤
            Real.exp (-a * diameter I) * Real.exp (-a * siteDist x y) := by
          rw [← Real.exp_add, Real.exp_le_exp]
          nlinarith
        rw [half]
        calc |K x y| * |p q x y| / 2
            ≤ C * (Real.exp (-a * diameter I) * Real.exp (-a * siteDist x y)) * B / 2 := by
              gcongr
              · exact (hK x y).trans (mul_le_mul_of_nonneg_left he hC)
              · exact hp q x y
          _ ≤ B * C * Real.exp (-a * diameter I) * Real.exp (-a * siteDist x y) := by
              have : 0 ≤ B * C * Real.exp (-a * diameter I) * Real.exp (-a * siteDist x y) := by
                positivity
              linarith
      · push Not at h
        obtain ⟨j, hx, hy⟩ := h
        rw [hzero q x y j hx.symm hy.symm, mul_zero, abs_zero]
        positivity
    · rw [hzero q x y ⟨0, hm⟩ hx hy, mul_zero]
  · intro q' j l hagree
    rw [quadratic_jet_sum, quadratic_jet_sum]
    change |(∑ x, ∑ y, K x y / 2 * p q x y) - ∑ x, ∑ y, K x y / 2 * p q' x y| ≤ _
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    refine (pair_sum_bound _ (I j) (B := B * C * Real.exp (-a * l))
      (by positivity) (hmass R _) (a := a) (fun x y => ?_) (fun x y hx hy => ?_)).trans_eq
      (by ring)
    · have hpos : 0 ≤ B * C * Real.exp (-a * l) * Real.exp (-a * siteDist x y) := by positivity
      by_cases h : x = I j ∨ y = I j
      · by_cases hnear : siteDist x y ≤ l
        · have key : siteDist x (I j) ≤ l ∧ siteDist y (I j) ≤ l := by
            have self (z : Site R R) : siteDist z z ≤ l :=
              ((Bg.PathGeometry.dist_zero_iff z z).mpr rfl).le.trans (Nat.zero_le _)
            rcases h with h | h
            · subst h
              exact ⟨self _, by rwa [Bg.PathGeometry.dist_comm]⟩
            · subst h
              exact ⟨hnear, self _⟩
          have : p q x y = p q' x y := by
            simp only [p, hagree x key.1, hagree y key.2]
          rwa [this, sub_self, mul_zero, abs_zero]
        · have hl : (l : ℝ) ≤ siteDist x y := by exact_mod_cast (Nat.lt_of_not_le hnear).le
          have he : Real.exp (-(2 * a) * siteDist x y) ≤
              Real.exp (-a * l) * Real.exp (-a * siteDist x y) := by
            rw [← Real.exp_add, Real.exp_le_exp]
            nlinarith
          have hd : |p q x y - p q' x y| ≤ 2 * B :=
            (abs_sub _ _).trans ((add_le_add (hp q x y) (hp q' x y)).trans_eq (by ring))
          rw [half]
          calc |K x y| * |p q x y - p q' x y| / 2
              ≤ C * (Real.exp (-a * l) * Real.exp (-a * siteDist x y)) * (2 * B) / 2 := by
                gcongr
                exact (hK x y).trans (mul_le_mul_of_nonneg_left he hC)
            _ = B * C * Real.exp (-a * l) * Real.exp (-a * siteDist x y) := by ring
      · rw [not_or] at h
        rwa [hzero q x y j h.1 h.2, hzero q' x y j h.1 h.2, sub_self, mul_zero, abs_zero]
    · rw [hzero q x y j hx hy, hzero q' x y j hx hy, sub_self, mul_zero]

end SigmaModel.CompactInitialGrid
