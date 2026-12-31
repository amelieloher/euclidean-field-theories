module

public import Phi44.Defs.S1011.Spectral
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Extension of the Brillouin-zone density by its coordinate periods,
as used in Theorem 9.4(v) and at paper line 3042. -/

open Filter MeasureTheory Set

namespace Phi44.Proofs

private noncomputable def wrapMomentum (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun k => toIcoMod Real.two_pi_pos (-Real.pi) (p k)

private theorem wrapMomentum_eq (p : Fin 4 → ℝ) (hp : ∀ i, p i ∈ Ico (-Real.pi) Real.pi) :
    wrapMomentum p = p := by
  funext k
  apply (toIcoMod_eq_self Real.two_pi_pos).2
  simpa only [show -Real.pi + 2 * Real.pi = Real.pi by ring] using hp k

private theorem wrapMomentum_ae_eq : wrapMomentum =ᵐ[volume.restrict brillouinZone] id := by
  have he : (Set.univ.pi (fun _ : Fin 4 => Ico (-Real.pi) Real.pi)) =ᵐ[volume] brillouinZone :=
    Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ => volume)
  apply (ae_restrict_iff' (show MeasurableSet brillouinZone from measurableSet_Icc)).2
  filter_upwards [he] with p hp hz
  have hp' : p ∈ Set.univ.pi (fun _ : Fin 4 => Ico (-Real.pi) Real.pi) := hp.mpr hz
  exact wrapMomentum_eq p fun i => hp' i (mem_univ i)

private theorem wrapMomentum_translate (p : Fin 4 → ℝ) (z : Site) :
    wrapMomentum (p + fun k => (z k : ℝ) * (2 * Real.pi)) = wrapMomentum p := by
  funext k
  simp only [wrapMomentum, Pi.add_apply, ← zsmul_eq_mul, toIcoMod_add_zsmul]

private theorem wrapMomentum_symbol (p : Fin 4 → ℝ) :
    latticeSymbol (wrapMomentum p) = latticeSymbol p := by
  rw [latticeSymbol, latticeSymbol]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have he := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos (-Real.pi) (p k)
  change wrapMomentum p k + toIcoDiv Real.two_pi_pos (-Real.pi) (p k) • (2 * Real.pi) = p k at he
  rw [← he, zsmul_eq_mul, Real.cos_add_int_mul_two_pi]

/-- A version on one Brillouin zone extends to an everywhere periodic
function with the same local integrals and almost-everywhere bounds. -/
public theorem critical_periodic_density {G : (Fin 4 → ℝ) → ℝ} {c : ℝ}
    (hG : IntegrableOn G brillouinZone)
    (hbound : ∀ᵐ p ∂volume.restrict brillouinZone,
      c / latticeSymbol p ≤ G p ∧ G p ≤ 1 / latticeSymbol p) :
    ∃ H : (Fin 4 → ℝ) → ℝ, IntegrableOn H brillouinZone ∧
      H =ᵐ[volume.restrict brillouinZone] G ∧
      (∀ (k : Fin 4) p, H (p + (2 * Real.pi) • momentumUnit k) = H p) ∧
      ∀ᵐ p : Fin 4 → ℝ, c / latticeSymbol p ≤ H p ∧ H p ≤ 1 / latticeSymbol p := by
  let H := G ∘ wrapMomentum
  have hae : H =ᵐ[volume.restrict brillouinZone] G :=
    wrapMomentum_ae_eq.mono fun p hp => congrArg G hp
  refine ⟨H, hG.congr (hae.symm), hae, ?_, ?_⟩
  · intro k p
    have he : (2 * Real.pi) • momentumUnit k = (fun i => (unitVec k i : ℝ) * (2 * Real.pi)) := by
      funext i
      by_cases hi : i = k
      · subst i; simp [momentumUnit, unitVec]
      · simp [momentumUnit, unitVec, Pi.single_eq_of_ne hi]
    change G (wrapMomentum (p + (2 * Real.pi) • momentumUnit k)) = G (wrapMomentum p)
    rw [he, wrapMomentum_translate]
  · have hloc := (ae_restrict_iff' (show MeasurableSet brillouinZone from measurableSet_Icc)).1 hbound
    have het (z : Site) : ∀ᵐ p : Fin 4 → ℝ,
        let q := p + fun k => (z k : ℝ) * (2 * Real.pi)
        q ∈ brillouinZone → c / latticeSymbol q ≤ G q ∧ G q ≤ 1 / latticeSymbol q :=
      (measurePreserving_add_right volume (fun k : Fin 4 => (z k : ℝ) * (2 * Real.pi))).quasiMeasurePreserving.ae hloc
    filter_upwards [ae_all_iff.mpr het] with p hp
    let z : Site := fun k => -toIcoDiv Real.two_pi_pos (-Real.pi) (p k)
    have hq : (p + fun k => (z k : ℝ) * (2 * Real.pi)) = wrapMomentum p := by
      funext k
      have hh := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos (-Real.pi) (p k)
      simp only [Pi.add_apply, z, Int.cast_neg, neg_mul, ← sub_eq_add_neg, ← zsmul_eq_mul]
      exact (sub_eq_of_eq_add hh.symm)
    have hz : wrapMomentum p ∈ brillouinZone := by
      have hh (k : Fin 4) := toIcoMod_mem_Ico Real.two_pi_pos (-Real.pi) (p k)
      exact ⟨fun k => (hh k).1, fun k => (hh k).2.le.trans_eq (by ring)⟩
    have ht := hp z
    dsimp only at ht
    rw [hq] at ht
    simpa only [H, Function.comp_apply, wrapMomentum_symbol] using ht hz

end Phi44.Proofs
