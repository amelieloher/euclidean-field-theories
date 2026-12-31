module

public import Phi44.Defs.S1314.TorusDynamics
public import Phi44.Defs.S7.Torus
public import Phi44.Defs.P1.LatticeOps

/-!
# Tori as boxes of `ℤ⁴`: periodic extension, Laplacian, noise

The reduction `x ↦ x mod L` is a bijection from the box `InTorusBox L` onto the torus; the Laplacian of the periodic extension
of a torus field is the torus Laplacian; and for a site `x` of the box the restricted noise `restrictNoise L ξ` at `x mod L`
is the noise `ξ` at `x`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace Phi44.Proofs.DynExist

/-- The box `InTorusBox L` as a finite set of sites. -/
noncomputable def torusBox (L : ℕ) : Finset Site :=
  Fintype.piFinset fun _ => Finset.Ico (-((L / 2 : ℕ) : ℤ)) ((L : ℤ) - ((L / 2 : ℕ) : ℤ))

theorem mem_torusBox {L : ℕ} {x : Site} : x ∈ torusBox L ↔ InTorusBox L x := by
  simp [torusBox, InTorusBox, Fintype.mem_piFinset, Finset.mem_Ico]

theorem torusBox_mono {L L' : ℕ} (h : L ≤ L') : torusBox L ⊆ torusBox L' := by
  intro x hx
  rw [mem_torusBox] at hx ⊢
  intro k
  have := hx k
  omega

theorem toTorusSite_add (L : ℕ) (x y : Site) : toTorusSite L (x + y) = toTorusSite L x + toTorusSite L y := by
  funext k; simp [toTorusSite]

theorem toTorusSite_sub (L : ℕ) (x y : Site) : toTorusSite L (x - y) = toTorusSite L x - toTorusSite L y := by
  funext k; simp [toTorusSite]

theorem toTorusSite_unitVec (L : ℕ) (j : Fin 4) : toTorusSite L (unitVec j) = unitSite j := by
  funext k
  by_cases h : k = j
  · subst h; simp [toTorusSite, unitVec, unitSite]
  · simp [toTorusSite, unitVec, unitSite, h]

/-- The reduction mod `L` is injective on the box. -/
theorem toTorusSite_injOn (L : ℕ) [NeZero L] {x y : Site} (hx : InTorusBox L x) (hy : InTorusBox L y)
    (h : toTorusSite L x = toTorusSite L y) : x = y := by
  funext k
  have h1 : ((x k : ℤ) : ZMod L) = ((y k : ℤ) : ZMod L) := congrFun h k
  have h2 : (L : ℤ) ∣ x k - y k := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h1.symm
  have hxk := hx k
  have hyk := hy k
  have h3 : |x k - y k| < L := by
    rw [abs_lt]; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd h2 h3
  omega

/-- The Laplacian of the periodic extension of a torus field is the torus Laplacian. -/
theorem latticeLaplacian_periodic (L : ℕ) [NeZero L] (φ : TorusField L) (x : Site) :
    latticeLaplacian (fun y => φ (toTorusSite L y)) x = (laplacian L *ᵥ φ) (toTorusSite L x) := by
  have e1 : (laplacian L *ᵥ φ) (toTorusSite L x) =
      ∑ k : Fin 4, (φ (toTorusSite L x + unitSite k) + φ (toTorusSite L x - unitSite k)) -
        8 * φ (toTorusSite L x) := by
    simp only [Matrix.mulVec, dotProduct, laplacian, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
      Finset.sum_mul, add_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [e1]
  unfold latticeLaplacian
  simp only [toTorusSite_add, toTorusSite_sub, toTorusSite_unitVec]
  rw [Finset.sum_sub_distrib]
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- For a site `x` of the box, the restricted indicator at `x mod L` is the indicator at `x`. -/
theorem restrictNoise_indicator (L : ℕ) [NeZero L] {x : Site} (hx : InTorusBox L x) (t : ℝ) :
    (fun z : ℝ × Site => if InTorusBox L z.2 then torusTimeSiteIndicator t (toTorusSite L x) (z.1, toTorusSite L z.2)
      else 0) = timeSiteIndicator t x := by
  funext z
  unfold torusTimeSiteIndicator timeSiteIndicator
  by_cases hz : InTorusBox L z.2
  · have hiff : toTorusSite L z.2 = toTorusSite L x ↔ z.2 = x :=
      ⟨fun h => toTorusSite_injOn L hz hx h, fun h => by rw [h]⟩
    have hmem : ((z.1, toTorusSite L z.2) ∈ Set.Icc (0 : ℝ) t ×ˢ ({toTorusSite L x} : Set (TorusSite L))) ↔
        z ∈ Set.Icc (0 : ℝ) t ×ˢ ({x} : Set Site) := by
      simp only [Set.mem_prod, Set.mem_singleton_iff, hiff]
    by_cases hm : z ∈ Set.Icc (0 : ℝ) t ×ˢ ({x} : Set Site)
    · simp only [hz, ↓reduceIte]
      rw [Set.indicator_of_mem (hmem.mpr hm), Set.indicator_of_mem hm]; rfl
    · simp only [hz, ↓reduceIte]
      rw [Set.indicator_of_notMem (fun h => hm (hmem.mp h)), Set.indicator_of_notMem hm]
  · have hne : z ∉ Set.Icc (0 : ℝ) t ×ˢ ({x} : Set Site) := by
      intro h
      exact hz (by rw [(Set.mem_singleton_iff.mp (Set.mem_prod.mp h).2)]; exact hx)
    simp only [hz, ↓reduceIte]
    rw [Set.indicator_of_notMem hne]

/-- The restricted noise at `x mod L` is the noise at `x`, for `x` in the box. -/
theorem restrictNoise_apply_indicator {Ω : Type*} [MeasurableSpace Ω] (L : ℕ) [NeZero L]
    (ξ : (ℝ × Site → ℝ) → Ω → ℝ) {x : Site} (hx : InTorusBox L x) (t : ℝ) :
    restrictNoise L ξ (torusTimeSiteIndicator t (toTorusSite L x)) = ξ (timeSiteIndicator t x) := by
  unfold restrictNoise
  rw [restrictNoise_indicator L hx t]

end Phi44.Proofs.DynExist
