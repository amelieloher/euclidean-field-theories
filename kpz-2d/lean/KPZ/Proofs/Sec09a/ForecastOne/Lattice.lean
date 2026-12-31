module

public import KPZ.Defs.Sec09a.Setting
import KPZ.Proofs.Sanity
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-!
# Lattice lists for unit-square forecasts

The position and velocity lists use integer coordinate boxes. Rounding the two
vectors in the matching conditions gives Step 1 of the proof of Lemma 9.11.
-/

namespace KPZ.ForecastOne

private abbrev ZPlane := Fin 2 → ℤ

private def box (R : ℕ) : Finset ZPlane :=
  (Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R).map
    ⟨fun p : ℤ × ℤ => ![p.1, p.2], fun _ _ h => Prod.ext (congrFun h 0) (congrFun h 1)⟩

private theorem mem_box {R : ℕ} {z : ZPlane} (h : ∀ i, |z i| ≤ (R : ℤ)) :
    z ∈ box R := by
  refine Finset.mem_map.2 ⟨(z 0, z 1), Finset.mem_product.2
    ⟨Finset.mem_Icc.2 (abs_le.1 (h 0)), Finset.mem_Icc.2 (abs_le.1 (h 1))⟩, ?_⟩
  ext i
  fin_cases i <;> rfl

private theorem card_box (R : ℕ) : (box R).card = (2 * R + 1) ^ 2 := by
  have hc : ((Finset.Icc (-(R : ℤ)) R).card : ℤ) = 2 * R + 1 := by
    rw [Int.card_Icc_of_le _ _ (by omega)]
    ring
  have hc' : (Finset.Icc (-(R : ℤ)) R).card = 2 * R + 1 := by exact_mod_cast hc
  rw [box, Finset.card_map, Finset.card_product, hc', pow_two]

private noncomputable def positions (D : ℕ) (L : Finset ZPlane) : Finset ZPlane :=
  L.biUnion fun z => (box (D + 2)).map (Equiv.addLeft z).toEmbedding

public noncomputable def testList (D : ℕ) (L : Finset (Fin 2 → ℤ)) :
    Finset ((Fin 2 → ℤ) × (Fin 2 → ℤ)) :=
  positions D L ×ˢ box (2 * D + 1)

public theorem positionCount (D : ℕ) (L : Finset (Fin 2 → ℤ)) :
    ((testList D L).image Prod.fst).card ≤ L.card * (2 * (D + 2) + 1) ^ 2 := by
  classical
  calc
    _ ≤ (positions D L).card := Finset.card_le_card fun z hz => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
      exact (Finset.mem_product.1 hp).1
    _ ≤ ∑ z ∈ L, ((box (D + 2)).map (Equiv.addLeft z).toEmbedding).card :=
      Finset.card_biUnion_le
    _ = _ := by simp only [Finset.card_map, card_box, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

public theorem velocityCount (D : ℕ) (L : Finset (Fin 2 → ℤ)) :
    ((testList D L).image Prod.snd).card ≤ (2 * (2 * D + 1) + 1) ^ 2 := by
  classical
  rw [← card_box]
  exact Finset.card_le_card fun z hz => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
    exact (Finset.mem_product.1 hp).2

public theorem separated {z w : Fin 2 → ℤ} (hne : z ≠ w) :
    1 ≤ torusNorm ⊤ (latticePoint z - latticePoint w) := by
  rw [torusNorm_top]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have h : (1 : ℤ) ≤ |z i - w i| := by
    have := abs_pos.mpr (sub_ne_zero.mpr hi)
    omega
  have hr : (1 : ℝ) ≤ |(z i : ℝ) - (w i : ℝ)| := by exact_mod_cast h
  exact hr.trans (PiLp.norm_apply_le (latticePoint z - latticePoint w) i)

public theorem round_norm (x : Plane) :
    ‖x - latticePoint (fun i => round (x i))‖ ≤ 1 := by
  have h (i : Fin 2) : |(x - latticePoint (fun i => round (x i))) i| ≤ 1 / 2 :=
    abs_sub_round (x i)
  have hsq (i : Fin 2) : ((x - latticePoint (fun j => round (x j))) i) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  have hn := EuclideanSpace.real_norm_sq_eq (x - latticePoint (fun i => round (x i)))
  rw [Fin.sum_univ_two] at hn
  nlinarith only [hn, hsq 0, hsq 1, norm_nonneg (x - latticePoint (fun i => round (x i)))]

public theorem match_of_listed {D : ℕ} {L : Finset (Fin 2 → ℤ)} {x y z : Plane}
    (hL : squareIndex 0 x ∈ L) (hD : ‖y - x‖ + ‖z - y‖ ≤ D) :
    ∃ i ∈ testList D L,
      ‖(4 : ℝ)⁻¹ • ((3 : ℝ) • y + z) - latticePoint i.1‖ ≤ 1 ∧
      ‖(2 : ℝ) • (z - y) - latticePoint i.2‖ ≤ 1 := by
  classical
  let a := (4 : ℝ)⁻¹ • ((3 : ℝ) • y + z)
  let b := (2 : ℝ) • (z - y)
  let p : ZPlane := fun i => round (a i)
  let q : ZPlane := fun i => round (b i)
  let m := squareIndex 0 x
  refine ⟨(p, q), Finset.mem_product.2 ⟨?_, ?_⟩, round_norm a, round_norm b⟩
  · apply Finset.mem_biUnion.2
    refine ⟨m, hL, Finset.mem_map.2 ⟨p - m, mem_box ?_, ?_⟩⟩
    · intro i
      have hm : m i = ⌊x i⌋ := by simp [m, squareIndex]
      have hma : |x i - (m i : ℝ)| ≤ 1 := by
        rw [hm, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
        linarith [Int.lt_floor_add_one (x i)]
      have hp : |(p i : ℝ) - a i| ≤ 1 / 2 := by
        rw [abs_sub_comm]
        exact abs_sub_round (a i)
      have hai : a i - x i = (y - x) i + (z - y) i / 4 := by
        simp only [a, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
        ring
      have hax : |a i - x i| ≤ D := by
        rw [hai]
        have h1 := PiLp.norm_apply_le (y - x) i
        have h2 := PiLp.norm_apply_le (z - y) i
        rw [Real.norm_eq_abs] at h1 h2
        have ht := abs_add_le ((y - x) i) ((z - y) i / 4)
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at ht
        linarith [abs_nonneg ((z - y) i)]
      have hpm : |(p i : ℝ) - (m i : ℝ)| ≤ (D : ℝ) + 2 := by
        rw [show (p i : ℝ) - (m i : ℝ) = ((p i : ℝ) - a i) + (a i - x i) +
          (x i - (m i : ℝ)) by ring]
        linarith [abs_add_le ((p i : ℝ) - a i) (a i - x i),
          abs_add_le (((p i : ℝ) - a i) + (a i - x i)) (x i - (m i : ℝ))]
      change |p i - m i| ≤ _
      exact_mod_cast hpm
    · change m + (p - m) = p
      abel
  · apply mem_box
    intro i
    have hq : |(q i : ℝ) - b i| ≤ 1 / 2 := by
      rw [abs_sub_comm]
      exact abs_sub_round (b i)
    have hbi : |b i| ≤ 2 * D := by
      have hn := PiLp.norm_apply_le (z - y) i
      rw [Real.norm_eq_abs] at hn
      simp only [b, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [norm_nonneg (y - x)]
    have hqi : |(q i : ℝ)| ≤ 2 * (D : ℝ) + 1 := by
      have h := abs_add_le ((q i : ℝ) - b i) (b i)
      rw [sub_add_cancel] at h
      linarith
    exact_mod_cast hqi

end KPZ.ForecastOne
