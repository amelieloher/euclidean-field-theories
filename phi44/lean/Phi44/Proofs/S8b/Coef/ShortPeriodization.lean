module

public import Phi44.Proofs.S8b.Coef.PeriodizedSandwich
import Phi44.Proofs.S7.RefZ4Limit.Periodize
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Ring

/-!
# Periodization of the short sandwich

The full short sandwich periodizes in a fine endpoint. The absolute
row sum of the short line permits exchanging the periodization sum with
the two lattice row sums (paper line 2164).
-/

namespace Phi44.Proofs

/-- After unfolding the two periodized rows, the periodization of the
middle line can be moved to the first row. -/
public theorem coef_short_sandwich_periodize {N : ℕ} [NeZero N]
    (F G : Site → ℝ) (A : Site → Site → ℝ) (Fₜ Gₜ : TorusSite N → ℝ)
    (Aₜ : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hF : Summable F) (hG : Summable G)
    (hFₜ : ∀ a, HasSum (fun v : Site => F (torusLift a + (N : ℤ) • v)) (Fₜ a))
    (hGₜ : ∀ a, HasSum (fun v : Site => G (torusLift a + (N : ℤ) • v)) (Gₜ a))
    (hAₜ : ∀ u v, HasSum (fun w : Site => A (u + (N : ℤ) • w) v)
      (Aₜ (coef_reduce N u) (coef_reduce N v)))
    {B : ℝ} 
    (hA : ∀ v, Summable (fun u => |A u v|) ∧ ∑' u, |A u v| ≤ B) :
    HasSum (fun w : Site => ∑' uv : Site × Site,
      F (uv.1 - (N : ℤ) • w) * A uv.1 uv.2 * G uv.2)
      (∑ u, ∑ v, Fₜ u * Aₜ u v * Gₜ v) := by
  let f (z : (Site × Site) × Site) := F z.1.1 * A (z.1.1 + (N : ℤ) • z.2) z.1.2 * G z.1.2
  have hinner (uv : Site × Site) :
      Summable (fun w : Site => |f (uv, w)|) ∧
        ∑' w : Site, |f (uv, w)| ≤ |F uv.1| * |G uv.2| * B := by
    have hh := (hA uv.2).1.comp_injective (refZ4_period_injective N uv.1)
    have hle := tsum_comp_le_tsum_of_inj (hA uv.2).1 (fun _ => abs_nonneg _)
      (refZ4_period_injective N uv.1)
    have he (w : Site) : |f (uv, w)| =
        (|F uv.1| * |G uv.2|) * |A (uv.1 + (N : ℤ) • w) uv.2| := by
      simp only [f, abs_mul]
      ring
    simp_rw [he, tsum_mul_left]
    exact ⟨hh.mul_left _, mul_le_mul_of_nonneg_left (hle.trans (hA uv.2).2) (by positivity)⟩
  have hnorm : Summable (fun z => |f z|) := (summable_prod_of_nonneg fun z => abs_nonneg (f z)).mpr
    ⟨fun uv => (hinner uv).1,
      ((hF.abs.mul_of_nonneg hG.abs (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).mul_right B).of_nonneg_of_le
        (fun _ => tsum_nonneg fun _ => abs_nonneg _) (fun uv => (hinner uv).2)⟩
  have hf : Summable f := hnorm.of_norm_bounded fun z => by rw [Real.norm_eq_abs]
  have hinnerSum (uv : Site × Site) : ∑' w : Site, f (uv, w) =
      F uv.1 * Aₜ (coef_reduce N uv.1) (coef_reduce N uv.2) * G uv.2 :=
    (((hAₜ uv.1 uv.2).mul_left (F uv.1)).mul_right (G uv.2)).tsum_eq
  have ht := coef_periodized_sandwich F G Fₜ Gₜ Aₜ hF hG hFₜ hGₜ
  have htotal : ∑' z, f z = ∑ u, ∑ v, Fₜ u * Aₜ u v * Gₜ v := by
    rw [hf.tsum_prod, ht.tsum_eq.symm]
    exact tsum_congr hinnerSum
  let e : (Site × Site) × Site ≃ Site × (Site × Site) := Equiv.prodComm _ _
  have hs : Summable (f ∘ e.symm) := e.symm.summable_iff.mpr hf
  have hsum : HasSum (fun w : Site => ∑' uv : Site × Site, f (uv, w))
      (∑ u, ∑ v, Fₜ u * Aₜ u v * Gₜ v) := by
    refine hs.prod.hasSum_iff.mpr ?_
    rw [← hs.tsum_prod]
    exact (e.symm.tsum_eq f).trans htotal
  refine hsum.congr_fun fun w => ?_
  let e' : Site × Site ≃ Site × Site :=
    Equiv.prodCongr (Equiv.addRight ((N : ℤ) • w)) (Equiv.refl _)
  rw [← e'.tsum_eq (f := fun uv : Site × Site =>
    F (uv.1 - (N : ℤ) • w) * A uv.1 uv.2 * G uv.2)]
  apply tsum_congr
  intro uv
  change F ((uv.1 + (N : ℤ) • w) - (N : ℤ) • w) *
    A (uv.1 + (N : ℤ) • w) uv.2 * G uv.2 = _
  rw [add_sub_cancel_right]

end Phi44.Proofs
