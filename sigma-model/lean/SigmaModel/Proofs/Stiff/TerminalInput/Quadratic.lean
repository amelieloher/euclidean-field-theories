module

public import SigmaModel.Proofs.Compact.Quartic.Quadratic
import SigmaModel.Proofs.Moves.PenaltyJets.AffineJets
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-!
# Quadratic input jets (P2:L2440–2444, L2459–2463)

The quadratic estimates in `Pred/Incoming/QuadraticRegular.lean` extend to any fixed order.
-/

public section

namespace SigmaModel.TerminalHistoryInput

open Compact CompactQuartic

private theorem pairJet_uniform_order (n k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (e e' : Sph n) (m : ℕ), m ≤ k →
      ∀ (a : Fin m → Amb n × Amb n), (∀ j, ‖a j‖ ≤ 1) →
        |iteratedFDeriv ℝ m pairFunction ((e : Amb n), (e' : Amb n)) a| ≤ B := by
  let S : Set (Amb n × Amb n) := Metric.sphere 0 1 ×ˢ Metric.sphere 0 1
  let D : Set (Amb n × Amb n) := {p | p.1 ≠ 0 ∧ p.2 ≠ 0}
  have hS : IsCompact S := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have hD : IsOpen D :=
    (isOpen_ne.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  have hSD : S ⊆ D := fun p hp =>
    ⟨ne_zero_of_mem_unit_sphere ⟨p.1, hp.1⟩, ne_zero_of_mem_unit_sphere ⟨p.2, hp.2⟩⟩
  have hs : ContDiffOn ℝ (↑(⊤ : ENat)) (pairFunction (n := n)) D :=
    fun _ hp => (pair_smooth hp.1 hp.2).contDiffWithinAt
  obtain ⟨M, hM, hbound⟩ := PenaltyJets.exists_iteratedFDeriv_bound hD hs hS hSD k
  refine ⟨M + 1, by positivity, fun e e' m hm a ha => ?_⟩
  have hb := hbound ((e : Amb n), (e' : Amb n)) ⟨e.2, e'.2⟩ m hm
  rw [← Real.norm_eq_abs]
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ha i)).trans
        (hb.trans (le_add_of_nonneg_right zero_le_one)))

section

variable {R n : ℕ} [NeZero R]

private theorem quadratic_jets_bound {B M Cstar a : ℝ} {k : ℕ}
    (hB : 0 < B) (hM : ∀ o : Site R R, ∑ y, Real.exp (-a * siteDist o y) ≤ M)
    (ha : 0 < a) (hC : 0 < Cstar)
    (hpair : ∀ (e e' : Sph n) (m : ℕ), m ≤ k →
      ∀ (a : Fin m → Amb n × Amb n), (∀ j, ‖a j‖ ≤ 1) →
        |iteratedFDeriv ℝ m pairFunction ((e : Amb n), (e' : Amb n)) a| ≤ B)
    (K : Matrix (Site R R) (Site R R) ℝ)
    (hK : ∀ x y, |K x y| ≤ Cstar * Real.exp (-2 * a * siteDist x y))
    (q : Config (Site R R) n) (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ k)
    (I : Fin m → Site R R) (v : Fin m → Amb n) (hv : ∀ j, ‖v j‖ ≤ 1) :
    |jet (spinQuadratic K) q I v| ≤ B * Cstar * M * Real.exp (-a * diameter I) := by
  let o := I ⟨0, hm⟩
  let f (x y : Site R R) :=
    (K x y / 2) * iteratedFDeriv ℝ m pairFunction ((q x : Amb n), (q y : Amb n))
      (fun i => pairProjection x y (Pi.single (I i) (v i)))
  rw [quadratic_jet_sum]
  change |∑ x, ∑ y, f x y| ≤ _
  have hb := pair_sum_bound f o (B := B * Cstar / 2 * Real.exp (-a * diameter I))
    (hB := by positivity) (hM o) (a := a)
  refine (hb (fun x y => ?_) (fun x y hx hy => ?_)).trans_eq (by ring)
  · by_cases h : ∀ j, I j = x ∨ I j = y
    · have hd := diameter_pair I x y h
      have hp := hpair (q x) (q y) m hm' _ (fun j =>
        pairProjection_single_norm x y (I j) (v j) (hv j))
      unfold f
      rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        _ ≤ Cstar * Real.exp (-2 * a * siteDist x y) / 2 * B := by
          gcongr
          exact hK x y
        _ ≤ B * Cstar / 2 * Real.exp (-a * diameter I) *
            Real.exp (-a * siteDist x y) := by
          rw [mul_assoc (B * Cstar / 2), ← Real.exp_add]
          have hdx : (diameter I : ℝ) ≤ siteDist x y := by exact_mod_cast hd
          have he : Real.exp (-2 * a * siteDist x y) ≤
              Real.exp (-a * diameter I + -a * siteDist x y) := by
            apply Real.exp_le_exp.mpr
            nlinarith
          calc
            _ = B * Cstar / 2 * Real.exp (-2 * a * siteDist x y) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
    · push Not at h
      obtain ⟨j, hx, hy⟩ := h
      dsimp only [f]
      rw [pairJet_zero q I v x y j (Ne.symm hx) (Ne.symm hy), mul_zero, abs_zero]
      positivity
  · dsimp only [f]
    rw [pairJet_zero q I v x y ⟨0, hm⟩ hx hy, mul_zero]

private theorem quadratic_jets_locality {B M Cstar a : ℝ} {k : ℕ}
    (hB : 0 < B) (hM : ∀ o : Site R R, ∑ y, Real.exp (-a * siteDist o y) ≤ M)
    (ha : 0 < a) (hC : 0 < Cstar)
    (hpair : ∀ (e e' : Sph n) (m : ℕ), m ≤ k →
      ∀ (a : Fin m → Amb n × Amb n), (∀ j, ‖a j‖ ≤ 1) →
        |iteratedFDeriv ℝ m pairFunction ((e : Amb n), (e' : Amb n)) a| ≤ B)
    (K : Matrix (Site R R) (Site R R) ℝ)
    (hK : ∀ x y, |K x y| ≤ Cstar * Real.exp (-2 * a * siteDist x y))
    (q q' : Config (Site R R) n) (m : ℕ) (hm' : m ≤ k)
    (I : Fin m → Site R R) (v : Fin m → Amb n) (hv : ∀ j, ‖v j‖ ≤ 1)
    (j : Fin m) (s : ℕ) (hagree : ∀ x, siteDist x (I j) ≤ s → q x = q' x) :
    |jet (spinQuadratic K) q I v - jet (spinQuadratic K) q' I v| ≤
      2 * B * Cstar * M * Real.exp (-a * s) := by
  let p (q : Config (Site R R) n) (x y : Site R R) :=
    iteratedFDeriv ℝ m pairFunction ((q x : Amb n), (q y : Amb n))
      (fun i => pairProjection x y (Pi.single (I i) (v i)))
  let f (x y : Site R R) := (K x y / 2) * (p q x y - p q' x y)
  have he : (∑ x, ∑ y, (K x y / 2) * p q x y) -
      (∑ x, ∑ y, (K x y / 2) * p q' x y) = ∑ x, ∑ y, f x y := by
    simp only [f, mul_sub, Finset.sum_sub_distrib]
  rw [quadratic_jet_sum, quadratic_jet_sum]
  change |(∑ x, ∑ y, (K x y / 2) * p q x y) -
    (∑ x, ∑ y, (K x y / 2) * p q' x y)| ≤ _
  rw [he]
  have hzero (x y : Site R R) (hx : x ≠ I j) (hy : y ≠ I j) : f x y = 0 := by
    simp only [f, p, pairJet_zero q I v x y j hx hy, pairJet_zero q' I v x y j hx hy,
      sub_self, mul_zero]
  refine (pair_sum_bound f (I j) (B := B * Cstar * Real.exp (-a * s))
    (by positivity) (hM (I j)) (fun x y => ?_) hzero).trans_eq (by ring)
  by_cases hnear : siteDist x y ≤ s
  · by_cases hx : x = I j
    · have hy : siteDist y (I j) ≤ s := by rw [← hx, Bg.PathGeometry.dist_comm]; exact hnear
      have hx' : siteDist x (I j) ≤ s := by
        rw [(Bg.PathGeometry.dist_zero_iff _ _).mpr hx]
        exact Nat.zero_le _
      simp only [f, p, hagree x hx', hagree y hy, sub_self, mul_zero, abs_zero]
      positivity
    · by_cases hy : y = I j
      · have hx' : siteDist x (I j) ≤ s := by simpa only [hy] using hnear
        have hy' : siteDist y (I j) ≤ s := by
          rw [(Bg.PathGeometry.dist_zero_iff _ _).mpr hy]
          exact Nat.zero_le _
        simp only [f, p, hagree x hx', hagree y hy', sub_self, mul_zero, abs_zero]
        positivity
      · rw [hzero x y hx hy, abs_zero]
        positivity
  · have hp (r : Config (Site R R) n) : |p r x y| ≤ B :=
      hpair (r x) (r y) m hm' _ (fun k =>
        pairProjection_single_norm x y (I k) (v k) (hv k))
    have hdiff : |p q x y - p q' x y| ≤ 2 * B :=
      (by
        have h := abs_sub_le (p q x y) 0 (p q' x y)
        simp only [sub_zero, zero_sub, abs_neg] at h
        linarith [hp q, hp q'])
    unfold f
    rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ (Cstar * Real.exp (-2 * a * siteDist x y) / 2) * (2 * B) := by
        gcongr
        exact hK x y
      _ ≤ B * Cstar * Real.exp (-a * s) * Real.exp (-a * siteDist x y) := by
        rw [mul_assoc (B * Cstar), ← Real.exp_add]
        have hh : (s : ℝ) ≤ siteDist x y := by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hnear))
        calc
          _ = B * Cstar * Real.exp (-2 * a * siteDist x y) := by ring
          _ ≤ _ := by
            gcongr
            nlinarith

end

/-- Diameter and agreement bounds for a normalized spin quadratic through any fixed order. -/
theorem quadraticJetEstimates (n k : ℕ) {a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (R : ℕ) [NeZero R] (K : Matrix (Site R R) (Site R R) ℝ),
        (∀ x y, |K x y| ≤ B * Real.exp (-2 * a * siteDist x y)) →
        (∀ (q : Config (Site R R) n) (m : ℕ), 1 ≤ m → m ≤ k →
          ∀ (I : Fin m → Site R R) (v : Fin m → Amb n), (∀ j, ‖v j‖ ≤ 1) →
            |jet (spinQuadratic K) q I v| ≤ D * Real.exp (-a * diameter I)) ∧
        (∀ (q q' : Config (Site R R) n) (m : ℕ), m ≤ k →
          ∀ (I : Fin m → Site R R) (v : Fin m → Amb n), (∀ j, ‖v j‖ ≤ 1) →
          ∀ j s, (∀ x, siteDist x (I j) ≤ s → q x = q' x) →
            |jet (spinQuadratic K) q I v - jet (spinQuadratic K) q' I v| ≤
              D * Real.exp (-a * s)) := by
  obtain ⟨P, hP, hpair⟩ := pairJet_uniform_order n k
  obtain ⟨M, hM, hmass⟩ := exp_mass ha
  refine ⟨2 * P * B * M, by positivity, fun R _ K hK => ⟨?_, ?_⟩⟩
  · intro q m hm hk I v hv
    have h := quadratic_jets_bound hP (hmass R) ha hB hpair K hK q m hm hk I v hv
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    linarith [show 0 ≤ P * B * M by positivity]
  · exact quadratic_jets_locality hP (hmass R) ha hB hpair K hK

end SigmaModel.TerminalHistoryInput
