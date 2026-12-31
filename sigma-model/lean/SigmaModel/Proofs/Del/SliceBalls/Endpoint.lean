module

public import SigmaModel.Proofs.Del.SliceBalls.LocalEstimate
public import SigmaModel.Proofs.Del.SliceBalls.Paths
public import SigmaModel.Proofs.Del.SliceBalls.Cover

/-! Cancellation of the mass of an endpoint cell for `DelSliceBalls`, P2:L3929–3932 and L3943. -/

@[expose] public section

namespace SigmaModel.DelSliceBalls

open Compact Del MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

variable {R : ℕ} [NeZero R]

namespace FibreBounds

variable (F : FibreBounds R)

/-- Use the larger endpoint energy to estimate the mass of its cell. -/
private theorem endpoint_mass {ν : Measure (Spins R 3 × Spins R 3)}
    {p : Spins R 3 × Spins R 3 → Spins R 3} (hp : Measurable p)
    {q : Spins R 3} (hq : agreesOff F.patch F.exterior q)
    (hm : marginAt F.tests F.patch F.δ q)
    (hpμ : ν.map p ≤ F.μ) (hpball : ∀ᵐ z ∂ν, p z ∈ ball q F.r) :
    ν univ ≤ F.density (F.E q - F.eps) := by
  have := area_probability F.patch F.exterior
  have h := lintegral_marginal_le hp measurableSet_ball hpμ hpball (g := fun _ => 1)
    measurable_const
  simp only [lintegral_const, one_mul, Measure.restrict_apply_univ] at h
  have h₂ := (F.comparison hq hm (by linarith [F.r_pos] : F.r ≤ 3 * F.r)).2 univ
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Measure.restrict_apply_univ] at h₂
  refine h.trans (h₂.trans ?_)
  exact mul_le_of_le_one_right' prob_le_one

theorem pairCost_on_cells {ν : Measure (Spins R 3 × Spins R 3)}
    (hfst : ν.map Prod.fst ≤ F.μ) (hsnd : ν.map Prod.snd ≤ F.μ)
    {q v : Spins R 3} (hq : agreesOff F.patch F.exterior q)
    (hv : agreesOff F.patch F.exterior v)
    (hmq : marginAt F.tests F.patch F.δ q) (hmv : marginAt F.tests F.patch F.δ v)
    (hballs : ∀ᵐ z ∂ν, z.1 ∈ ball q F.r ∧ z.2 ∈ ball v F.r)
    {L : ℝ≥0∞} (hpath : F.density (max (F.E q) (F.E v) - F.eps) *
      sqDist (F.average q) (F.average v) ≤ L) :
    pairCost F.f ν ≤ 3 * (L + 2 * (F.poincare * F.cap⁻¹ * F.expFactor (2 * F.eps) * F.G)) := by
  have hm : ν univ ≤ F.density (max (F.E q) (F.E v) - F.eps) := by
    rcases le_total (F.E q) (F.E v) with h | h
    · rw [max_eq_right h]
      exact F.endpoint_mass measurable_snd hv hmv hsnd (hballs.mono fun _ h => h.2)
    · rw [max_eq_left h]
      exact F.endpoint_mass measurable_fst hq hmq hfst (hballs.mono fun _ h => h.1)
  have h₁ := (lintegral_marginal_le measurable_fst measurableSet_ball hfst
    (hballs.mono fun _ h => h.1) (F.measurable_variation q)).trans (F.endpoint_variation hq hmq)
  have h₂ := (lintegral_marginal_le measurable_snd measurableSet_ball hsnd
    (hballs.mono fun _ h => h.2) (F.measurable_variation v)).trans (F.endpoint_variation hv hmv)
  have h₃ := (mul_le_mul_left hm (sqDist (F.average q) (F.average v))).trans hpath
  refine (integrate_split_endpoints (F.f_meas.comp measurable_fst)
    (F.f_meas.comp measurable_snd) (F.average q) (F.average v)).trans ?_
  exact (mul_le_mul_right (add_le_add (add_le_add h₁ h₃) h₂) _).trans_eq (by ring)

/-- Every pair of covered endpoint cells can use one representative path. -/
theorem pairCost_cover {ψ : ℝ → ℝ} {D s length : ℝ} {frame : Sph 3 → Sph 3}
    {faces : Finset (Site R R)} {N K : ℕ} (S : Finset (Spins R 3)) (hS : S.card ≤ K)
    (hc : ∀ q, agreesOff F.patch F.exterior q → ∃ a ∈ S, q ∈ ball a (F.r / 3))
    (ν : Measure (Spins R 3 × Spins R 3)) (hfst : ν.map Prod.fst ≤ F.μ)
    (hsnd : ν.map Prod.snd ≤ F.μ)
    (hext : ∀ᵐ z ∂ν, agreesOff F.patch F.exterior z.1 ∧ agreesOff F.patch F.exterior z.2)
    (hpaths : ∀ᵐ z ∂ν, BallPath F.tests F.patch faces F.U ψ D s frame F.eps F.δ length N
      z.1 z.2)
    {L : ℝ≥0∞}
    (hb : ∀ q v, agreesOff F.patch F.exterior q → agreesOff F.patch F.exterior v →
      BallPath F.tests F.patch faces F.U ψ D s frame F.eps F.δ length N q v →
      F.density (max (F.E q) (F.E v) - F.eps) * sqDist (F.average q) (F.average v) ≤ L) :
    pairCost F.f ν ≤
      K ^ 2 * (3 * (L + 2 * (F.poincare * F.cap⁻¹ * F.expFactor (2 * F.eps) * F.G))) := by
  let A (z : Spins R 3 × Spins R 3) := ball z.1 (F.r / 3) ×ˢ ball z.2 (F.r / 3)
  have hA (z : Spins R 3 × Spins R 3) : MeasurableSet (A z) :=
    measurableSet_ball.prod measurableSet_ball
  have hcover : ∀ᵐ z ∂ν, ∃ i ∈ S ×ˢ S, z ∈ A i := by
    filter_upwards [hext] with z hz
    obtain ⟨a, ha, haq⟩ := hc _ hz.1
    obtain ⟨b, hb', hbq⟩ := hc _ hz.2
    exact ⟨(a,b), Finset.mem_product.mpr ⟨ha, hb'⟩, haq, hbq⟩
  have hfun : Measurable (fun z : Spins R 3 × Spins R 3 => sqDist (F.f z.1) (F.f z.2)) := by
    unfold sqDist
    exact (((F.f_meas.comp measurable_fst).sub (F.f_meas.comp measurable_snd)).norm.pow_const
      2).ennreal_ofReal
  refine (lintegral_le_cover_sum ν (S ×ˢ S) A hA hcover hfun).trans ?_
  let C := 3 * (L + 2 * (F.poincare * F.cap⁻¹ * F.expFactor (2 * F.eps) * F.G))
  have hcell (z : Spins R 3 × Spins R 3) : pairCost F.f (ν.restrict (A z)) ≤ C := by
    let σ := ν.restrict (A z)
    by_cases hσ : σ = 0
    · change pairCost F.f σ ≤ C
      simp [hσ, pairCost]
    have : Filter.NeBot (ae σ) := ae_neBot.mpr hσ
    have hp₀ := hpaths.filter_mono (ae_mono (show σ ≤ ν from Measure.restrict_le_self))
    have he₀ := hext.filter_mono (ae_mono (show σ ≤ ν from Measure.restrict_le_self))
    obtain ⟨⟨q, v⟩, hp, he, hqv⟩ := (hp₀.and (he₀.and (ae_restrict_mem (hA z)))).exists
    have hboxes : ∀ᵐ y ∂σ, y.1 ∈ ball q F.r ∧ y.2 ∈ ball v F.r := by
      filter_upwards [ae_restrict_mem (hA z)] with y hy
      have hm₁ := dist_triangle y.1 z.1 q
      have hm₂ := dist_triangle y.2 z.2 v
      have hqv₁ : dist z.1 q < F.r / 3 := by rw [dist_comm]; exact hqv.1
      have hqv₂ : dist z.2 v < F.r / 3 := by rw [dist_comm]; exact hqv.2
      refine ⟨mem_ball.mpr ?_, mem_ball.mpr ?_⟩
      · linarith [show dist y.1 z.1 < F.r / 3 from hy.1, F.r_pos]
      · linarith [show dist y.2 z.2 < F.r / 3 from hy.2, F.r_pos]
    have hm : marginAt F.tests F.patch F.δ q ∧ marginAt F.tests F.patch F.δ v := by
      obtain ⟨_, _, x, _, h₀, h₁, _, _, h, _⟩ := hp
      exact ⟨by simpa only [h₀] using (h 0).2.1,
        by simpa only [h₁] using (h (Fin.last _)).2.1⟩
    exact F.pairCost_on_cells
      ((Measure.map_mono Measure.restrict_le_self measurable_fst).trans hfst)
      ((Measure.map_mono Measure.restrict_le_self measurable_snd).trans hsnd)
      he.1 he.2 hm.1 hm.2 hboxes (hb q v he.1 he.2 hp)
  refine (Finset.sum_le_sum (g := fun _ => C) fun z _ => hcell z).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul, ← pow_two]
  exact mul_le_mul_left (pow_le_pow_left₀ bot_le (by exact_mod_cast hS) _) _

end FibreBounds

end

end SigmaModel.DelSliceBalls

