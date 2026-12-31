module

public import Phi44.Statements.S8a.Interp
public import Phi44.Statements.S8a.Coordinates
import Phi44.Proofs.S7.Convex.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The fitted reference and the admissible mixture of Lemma 8.6(i) -/

open Filter Topology
open scoped Matrix

namespace Phi44.Proofs

private theorem interp_mixture {b m N : ℕ} [NeZero b] [NeZero N]
    {cst : AdmConstants} {ε ν t e : ℝ} {H : TorusField N → ℝ}
    (hH : IsAdmissible cst b m N ε H)
    (hBase : AdmBase cst b m N ε H ν t) (ht : t ≤ cst.θ / (b : ℝ)^2)
    (he : ε ≤ e) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    IsMixture cst b m N e (interpEnergy b m N ν t H u) := by
  let S := {G : TorusField N → ℝ | IsMixtureComponent cst b m N e G}
  have href : refQuad b m N ν t ∈ S :=
    IsMixtureComponent.reference ν t hBase.1 ⟨hBase.2.1.1, ht⟩
  have henergy : H ∈ S := by
    have hh := IsMixtureComponent.shifted H ε 0 0 he
      (show IsStepAdmissible cst b m N ε H from ⟨hH, ν, t, ht, hBase⟩)
    simpa only [add_zero, zero_dotProduct, sub_zero, S, Set.mem_ofPred_eq] using hh
  refine ⟨u * H 0, ?_⟩
  change _ ∈ convexHull ℝ S
  have hcomb := (convex_convexHull ℝ S) (subset_convexHull ℝ S href) (subset_convexHull ℝ S henergy)
    (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
  convert hcomb using 1
  funext φ
  simp only [interpEnergy, stepV, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- At sufficiently small bare coupling the fitted coordinates satisfy the admissible base bounds,
and both endpoints generate the interpolation as a mixture. -/
public theorem interp_admissible {b : ℕ} [NeZero b] {cst : AdmConstants}
    {C K A K' e : ℝ} (hC : 0 < C) (hK : 0 < K) (hA : 1 ≤ A)
    (hK' : 0 < K') (he : 0 < e) (hρ : 0 < cst.ϱ')
    (hexpand : ∀ L : ℝ, 0 ≤ L → ∀ (N : ℕ) [NeZero N], Even N →
      ∀ (m : ℕ) (t : ℝ) (H : TorusField N → ℝ) (ν r gm : ℝ),
      IsCoords b m N cst.θ t H ν r gm → 0 < gm → gm ≤ 1 →
      RemainderLE b m N cst.ϱ' cst.θ t H ν r gm (L * gm ^ 2) → |r| ≤ L * gm ^ 2 →
      ∀ (φ : TorusField N) (x y : TorusSite N),
        |hessian H φ x y - (refCov b m N ν t)⁻¹ x y| ≤
          C * (1 + L * gm) * gm * envGrowth cst.ϱ' 1 ![x, y] φ) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (N : ℕ) [NeZero N], Even N → ∀ (m : ℕ) (t : ℝ), t ≤ cst.θ / (b : ℝ)^2 →
      ∀ (H : TorusField N → ℝ) (ν r gm a : ℝ), a ≤ A * gm →
      InWindow b m N cst t K K' g a H ν r gm →
      AdmBase cst b m N (K * Real.sqrt gm) H ν t ∧
        ∀ u ∈ Set.Icc (0 : ℝ) 1,
          IsMixture cst b m N (K * Real.sqrt gm) (interpEnergy b m N ν t H u) ∧
          IsMixture cst b m N e (interpEnergy b m N ν t H u) := by
  let B := C * (1 + K' + A) * convexExpMass cst.ϱ'
  have hB : 0 < B := by
    dsimp only [B]
    exact mul_pos (mul_pos hC (by linarith)) (convexExpMass_pos hρ)
  let d := min 1 (min ((K / B)^2) ((e / K)^2))
  have hd : 0 < d := by
    dsimp only [d]
    exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < d / 2 by positivity))] with g hg
  intro N _ hN m t ht H ν r gm a ha hw
  obtain ⟨_, hH, hc, hr, hgm, hgm_g, _, hmass⟩ := hw
  have hgd : gm ≤ d := hgm_g.trans (by have := Set.mem_Iio.mp hg; linarith)
  have hgm1 : gm ≤ 1 := hgd.trans (min_le_left ..)
  have hKsqrt : Real.sqrt gm ≤ K / B := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, hgd.trans ((min_le_right ..).trans (min_le_left ..))⟩
  have hesqrt : Real.sqrt gm ≤ e / K := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, hgd.trans ((min_le_right ..).trans (min_le_right ..))⟩
  let L := K' + A / gm
  have hL : K' ≤ L := le_add_of_nonneg_right (div_nonneg (by linarith) hgm.le)
  have hLgm : L * gm = K' * gm + A := by dsimp only [L]; field_simp
  have hrL : |r| ≤ L * gm ^ 2 := by
    rw [pow_two, ← mul_assoc, hLgm, add_mul, mul_assoc K' gm gm, ← pow_two]
    exact hmass.trans (add_le_add_right ha _)
  have hx := hexpand L (hK'.le.trans hL) N hN m t H ν r gm hc hgm hgm1
    (hr.mono b m N (mul_le_mul_of_nonneg_right hL (sq_nonneg _))) hrL 0
  have hbound : C * (1 + L * gm) * gm * convexExpMass cst.ϱ' ≤ K * Real.sqrt gm := by
    calc
      _ ≤ C * (1 + K' + A) * gm * convexExpMass cst.ϱ' := by
        have hh : 1 + L * gm ≤ 1 + K' + A := by
          rw [hLgm]
          linarith only [mul_le_of_le_one_right hK'.le hgm1]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hh hC.le) hgm.le)
          (convexExpMass_pos hρ).le
      _ = (B * Real.sqrt gm) * Real.sqrt gm := by
        rw [mul_assoc B, ← pow_two, Real.sq_sqrt hgm.le]
        dsimp only [B]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by rwa [le_div_iff₀ hB, mul_comm] at hKsqrt) (Real.sqrt_nonneg _)
  obtain ⟨_, _, h₀⟩ := hH.2.2.1
  have hbase : AdmBase cst b m N (K * Real.sqrt gm) H ν t := by
    refine ⟨hc.2.1, hc.1.1, ?_, h₀.2.2.2.1, h₀.2.2.2.2⟩
    intro x y
    refine (hx x y).trans ?_
    calc
      _ ≤ C * (1 + L * gm) * gm * (convexExpMass cst.ϱ' * env cst.ϱ' 1 ![x, y]) :=
        mul_le_mul_of_nonneg_left (convex_growth_zero_le _ hρ _) (by positivity)
      _ = (C * (1 + L * gm) * gm * convexExpMass cst.ϱ') * env cst.ϱ' 1 ![x, y] := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hbound (convex_env_nonneg ..)
  have hsize : K * Real.sqrt gm ≤ e := by
    rwa [le_div_iff₀ hK, mul_comm] at hesqrt
  exact ⟨hbase, fun u hu => ⟨interp_mixture hH hbase ht le_rfl hu, interp_mixture hH hbase ht hsize hu⟩⟩

end Phi44.Proofs
