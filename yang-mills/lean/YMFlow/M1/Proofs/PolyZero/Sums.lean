module

public import YMFlow.M1.Proofs.PolyZero.Dist
public import Mathlib.Analysis.SpecificLimits.Basic
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Series.Series03

/-!
# PolyZero, helper: sums of `exp(-κ · distance)` over a torus, uniformly in the side

`Σ_{z} exp(-κ pdist x z) ≤ C₀(κ)` for every side `L` and centre `x`; hence the same over the links, over
the coarse links at the fine positions, and `Σ_e exp(-κ r_e) ≤ 3 C₀(κ)` for the distance `r_e` of
`fineDist` to a set of at most three centres.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.PolyZero

open YMFlow

/-- `Σ_{k ∈ ℤ} exp(-κ |k|)`. -/
def csum (κ : ℝ) : ℝ := ∑' k : ℤ, Real.exp (-κ * |(k : ℝ)|)

theorem csum_nonneg (κ : ℝ) : 0 ≤ csum κ :=
  tsum_nonneg fun _ => (Real.exp_pos _).le

variable {L : ℕ+}

theorem sum_zmod_le {κ : ℝ} (hκ : 0 < κ) :
    ∑ t : Torus L, Real.exp (-κ * (CoordAbs.cabs t : ℝ)) ≤ csum κ := by
  have hinj : Function.Injective (fun t : Torus L => ZMod.valMinAbs t) := ZMod.injective_valMinAbs
  have h1 : ∑ t : Torus L, Real.exp (-κ * (CoordAbs.cabs t : ℝ)) =
      ∑ k ∈ (Finset.univ : Finset (Torus L)).image (fun t => ZMod.valMinAbs t),
        Real.exp (-κ * |(k : ℝ)|) := by
    rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 2
    show ((ZMod.valMinAbs t).natAbs : ℝ) = |((ZMod.valMinAbs t : ℤ) : ℝ)|
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [h1]
  exact ((@Lib.Series.summable_int_exp _ hκ)).sum_le_tsum _ fun _ _ => (Real.exp_pos _).le

theorem exp_pdist_le (κ : ℝ) (hκ : 0 ≤ κ) (x z : Pt (Torus L)) :
    Real.exp (-κ * (pdist x z : ℝ)) ≤ ∏ i : Dir, Real.exp (-(κ / 4) * (CoordAbs.cabs (x i - z i) : ℝ)) := by
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.2
  have h1 : ∑ i : Dir, (CoordAbs.cabs (x i - z i) : ℝ) ≤ 4 * (pdist x z : ℝ) := by
    have : ∀ i : Dir, (CoordAbs.cabs (x i - z i) : ℝ) ≤ (pdist x z : ℝ) := fun i => by
      exact_mod_cast Lib.LatticeSym.cabs_le_pdist_Tail x z i
    calc ∑ i : Dir, (CoordAbs.cabs (x i - z i) : ℝ) ≤ ∑ _i : Dir, (pdist x z : ℝ) :=
          Finset.sum_le_sum fun i _ => this i
      _ = 4 * (pdist x z : ℝ) := by simp
  have : ∑ i : Dir, -(κ / 4) * (CoordAbs.cabs (x i - z i) : ℝ) =
      -(κ / 4) * ∑ i : Dir, (CoordAbs.cabs (x i - z i) : ℝ) := by rw [Finset.mul_sum]
  rw [this]
  nlinarith

/-- `Σ_z exp(-κ |x - z|) ≤ (Σ_k exp(-κ/4 |k|))⁴`, uniformly in the side. -/
theorem sum_exp_pdist {κ : ℝ} (hκ : 0 < κ) (x : Pt (Torus L)) :
    ∑ z : Pt (Torus L), Real.exp (-κ * (pdist x z : ℝ)) ≤ csum (κ / 4) ^ 4 := by
  have h1 : ∑ z : Pt (Torus L), Real.exp (-κ * (pdist x z : ℝ)) ≤
      ∑ z : Pt (Torus L), ∏ i : Dir, Real.exp (-(κ / 4) * (CoordAbs.cabs (x i - z i) : ℝ)) :=
    Finset.sum_le_sum fun z _ => exp_pdist_le κ hκ.le x z
  have h2 : ∑ z : Pt (Torus L), ∏ i : Dir, Real.exp (-(κ / 4) * (CoordAbs.cabs (x i - z i) : ℝ)) =
      ∏ i : Dir, ∑ t : Torus L, Real.exp (-(κ / 4) * (CoordAbs.cabs (x i - t) : ℝ)) := by
    rw [Finset.prod_univ_sum]
    simp [Fintype.piFinset_univ]
  have h3 : ∀ i : Dir, ∑ t : Torus L, Real.exp (-(κ / 4) * (CoordAbs.cabs (x i - t) : ℝ)) ≤
      csum (κ / 4) := by
    intro i
    have : ∑ t : Torus L, Real.exp (-(κ / 4) * (CoordAbs.cabs (x i - t) : ℝ)) =
        ∑ t : Torus L, Real.exp (-(κ / 4) * (CoordAbs.cabs t : ℝ)) :=
      Equiv.sum_comp (Equiv.subLeft (x i)) (fun t => Real.exp (-(κ / 4) * (CoordAbs.cabs t : ℝ)))
    rw [this]
    exact sum_zmod_le (by linarith)
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ ∏ _i : Dir, csum (κ / 4) :=
        Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
          fun i _ => h3 i
    _ = csum (κ / 4) ^ 4 := by simp

/-- `C₀(κ)`: the bound of the sums over the links of a torus. -/
def cs (κ : ℝ) : ℝ := 4 * csum (κ / 4) ^ 4

theorem cs_nonneg (κ : ℝ) : 0 ≤ cs κ := by
  unfold cs; have := csum_nonneg (κ / 4); positivity

theorem sum_exp_link {κ : ℝ} (hκ : 0 < κ) (z : Pt (Torus L)) :
    ∑ e : Link (Torus L), Real.exp (-κ * (pdist e.1 z : ℝ)) ≤ cs κ := by
  have h' : ∑ x : Pt (Torus L), Real.exp (-κ * (pdist x z : ℝ)) ≤ csum (κ / 4) ^ 4 := by
    have := sum_exp_pdist hκ z
    simpa only [Lib.LatticeSym.pdist_comm z] using this
  rw [Fintype.sum_prod_type]
  calc ∑ x : Pt (Torus L), ∑ _i : Dir, Real.exp (-κ * (pdist x z : ℝ))
      = ∑ x : Pt (Torus L), 4 * Real.exp (-κ * (pdist x z : ℝ)) := by simp
    _ = 4 * ∑ x : Pt (Torus L), Real.exp (-κ * (pdist x z : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ cs κ := by unfold cs; linarith

end YMFlow.M1.PolyZero
