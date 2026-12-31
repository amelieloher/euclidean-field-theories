module

public import SigmaModel.Statements.Drift.Map
import SigmaModel.Proofs.Obs.FreeStep.Symbol
public import SigmaModel.Proofs.Drift.Ward.Fold

/-!
# Passing uniform entry bounds to the plane

The coefficient estimates of L2410–L2422 may be taken on finite squares.
At every fixed list of sites the periodic distances eventually equal the
plane distances, so entrywise limits preserve the constants.
-/

public section

open Filter
open scoped Topology ENNReal

namespace SigmaModel.DriftMapOneStepBounds

open DriftWard FreeStep

private theorem coordinate_bound (x : Lattice) (i : Fin 2) :
    |(x i : ℝ)| ≤ 2 * euclNorm x :=
  (Finset.single_le_sum (fun j _ => abs_nonneg (x j : ℝ)) (Finset.mem_univ i)).trans
    (latticeSize_le_twice_euclNorm x)

private theorem displacement_injective_of_short {s : ℕ} {x z : Lattice}
    (h : 4 * euclNorm x < (s : ℝ)) (hz : euclNorm z ≤ euclNorm x)
    (he : (Periods.square s s).proj z = (Periods.square s s).proj x) : z = x := by
  have hproj : (Periods.square s s).proj (z - x) = 0 := by simp [he]
  have hc (i : Fin 2) : (((z - x) i : ℤ) : ZMod s) = 0 := by
    fin_cases i
    · exact congrArg Prod.fst hproj
    · exact congrArg Prod.snd hproj
  have hcoord (i : Fin 2) : |((z - x) i : ℝ)| < (s : ℝ) := by
    simp only [Pi.sub_apply, Int.cast_sub]
    exact (abs_sub _ _).trans_lt (by linarith [coordinate_bound z i, coordinate_bound x i])
  have hzero (i : Fin 2) : (z - x) i = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hc i))
    have hi : (((z - x) i).natAbs : ℝ) < (s : ℝ) := by
      simpa only [Nat.cast_natAbs, Int.cast_abs] using hcoord i
    rw [Int.natAbs_natCast]
    exact_mod_cast hi
  exact sub_eq_zero.mp (funext hzero)

/-- The square-periodic distance on a fixed pair eventually agrees with the plane distance. -/
theorem square_dist_eventually_eq (x y : Lattice) :
    ∀ᶠ s in atTop, (squarePeriods s).dist ((squarePeriods s).proj x) ((squarePeriods s).proj y) =
      euclNorm (y - x) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (4 * euclNorm (y - x))
  filter_upwards [eventually_ge_atTop N] with s hs
  have hlt : 4 * euclNorm (y - x) < (s + 3 : ℕ) :=
    hN.trans_lt (by exact_mod_cast (show N < s + 3 by omega))
  set P := squarePeriods s with hP
  change (⨅ z : {z : Lattice // P.proj z = P.proj y - P.proj x}, euclNorm z.val) = _
  let b : {z : Lattice // P.proj z = P.proj y - P.proj x} := ⟨y - x, map_sub _ _ _⟩
  have _ : Nonempty {z : Lattice // P.proj z = P.proj y - P.proj x} := ⟨b⟩
  apply le_antisymm
  · have hbdd : BddBelow (Set.range (fun z : {z : Lattice //
          P.proj z = P.proj y - P.proj x} => euclNorm z.val)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨z, rfl⟩
      exact Real.sqrt_nonneg _
    exact ciInf_le hbdd b
  · apply le_ciInf
    intro z
    by_contra! hz
    have he : z.val = y - x := displacement_injective_of_short hlt hz.le
      (z.property.trans (map_sub _ _ _).symm)
    rwa [he, lt_self_iff_false] at hz

/-- A uniform square entry estimate passes to its entrywise plane limit. -/
theorem plane_tensor_bound_of_square_limit {d m : ℕ} {h B : ℝ} (hB : 0 ≤ B)
    {T : DriftTensor d Lattice m}
    (T₀ : (s : ℕ) → DriftTensor d (Site (s + 3) (s + 3)) m)
    (hLim : ∀ I w, Tendsto (fun s => T₀ s ((squarePeriods s).proj ∘ I) w) atTop (𝓝 (T I w)))
    (hSquare : ∀ s, driftTensorNorm (squarePeriods s).dist h (T₀ s) ≤ ENNReal.ofReal B) :
    driftTensorNorm (fun x y => euclNorm (y - x)) h T ≤ ENNReal.ofReal B := by
  refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ENNReal.ofReal_le_ofReal ?_
  let D := ⨆ (i : Fin m) (j : Fin m), euclNorm (I j - I i)
  have hDist : ∀ᶠ s : ℕ in atTop,
      (⨆ (i : Fin m) (j : Fin m), (squarePeriods s).dist
        ((squarePeriods s).proj (I i)) ((squarePeriods s).proj (I j))) = D := by
    have he : ∀ᶠ s : ℕ in atTop, ∀ i j : Fin m, (squarePeriods s).dist
        ((squarePeriods s).proj (I i)) ((squarePeriods s).proj (I j)) =
          euclNorm (I j - I i) := by
      simpa only [Filter.eventually_all] using fun i j => square_dist_eventually_eq (I i) (I j)
    filter_upwards [he] with s hs
    simp only [hs, D]
  refine le_of_tendsto (((hLim I w).abs).const_mul (Real.exp (h * D))) ?_
  filter_upwards [hDist] with s hs
  have he : ENNReal.ofReal (Real.exp (h * D) * |T₀ s ((squarePeriods s).proj ∘ I) w|) ≤
      driftTensorNorm (squarePeriods s).dist h (T₀ s) := by
    rw [← hs]
    exact le_iSup_of_le ((squarePeriods s).proj ∘ I)
      (le_iSup_of_le w (le_iSup_of_le hw le_rfl))
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp (he.trans (hSquare s))


/-- Extended-real version of the square-to-plane norm estimate. -/
theorem plane_tensor_bound_of_square_limit_ennreal {d m : ℕ} {h : ℝ} {B : ℝ≥0∞}
    {T : DriftTensor d Lattice m}
    (T₀ : (s : ℕ) → DriftTensor d (Site (s + 3) (s + 3)) m)
    (hLim : ∀ I w, Tendsto (fun s => T₀ s ((squarePeriods s).proj ∘ I) w) atTop (𝓝 (T I w)))
    (hSquare : ∀ s, driftTensorNorm (squarePeriods s).dist h (T₀ s) ≤ B) :
    driftTensorNorm (fun x y => euclNorm (y - x)) h T ≤ B := by
  by_cases hB : B = ∞
  · exact hB ▸ le_top
  · rw [← ENNReal.ofReal_toReal hB]
    exact plane_tensor_bound_of_square_limit ENNReal.toReal_nonneg T₀ hLim
      (fun s => (hSquare s).trans_eq (ENNReal.ofReal_toReal hB).symm)

/-- The order-zero quartic and sextic outputs are the limits of the corresponding
finite Gaussian corrections at the unperturbed input. -/
theorem leading_higher_correction_limit {d L : ℕ} [NeZero L] {φ : ℝ → ℝ}
    {κ : ℕ → Lattice → ℝ} {a : ℕ → PolyCoef} {T : ℕ → DriftSeries d Lattice}
    {M : ℕ → ℝ → DriftTensors d Lattice} {α ζ : ℕ → ℝ}
    (hTraj : IsDriftMapTrajectory φ L κ a T M α ζ) (i m : ℕ) (hm : m = 4 ∨ m = 6)
    (I : Fin m → Lattice) (w : Fin m → Amb d) :
    Tendsto (fun s : ℕ =>
      let V := Periods.square (L * (s + 3)) (L * (s + 3))
      let U := Periods.square (s + 3) (s + 3)
      let Q := driftAverageMatrix (ordinaryGrid φ L) V U
      let D := driftFiniteCorrections Q (((T i).eval 0).fold V) m
      (if m = 4 then D.1 else D.2) (fun j => U.proj (I j)) w) atTop
      (𝓝 (((T (i + 1)).eval 0).entry m I w)) := by
  obtain ⟨_, _, _, _, _, ⟨δ, hδ, hPlane⟩, hMatch, _⟩ := hTraj i
  have hj : 0 < 4 - m / 2 := by rcases hm with rfl | rfl <;> decide
  have he := hMatch m (.inr hm) I w 0 hj
  have hentry : (M i 0).entry m I w = ((T (i + 1)).eval 0).entry m I w := by
    simpa [iteratedDeriv_zero, driftCoupling] using he
  have hLim := hPlane 0 (by simpa using hδ) m (.inr hm) I w
  rw [← hentry]
  rcases hm with rfl | rfl
  · simpa [driftSquareMap, driftFiniteMap, driftFiniteCorrections] using hLim
  · simpa [driftSquareMap, driftFiniteMap, driftFiniteCorrections] using hLim

end SigmaModel.DriftMapOneStepBounds
