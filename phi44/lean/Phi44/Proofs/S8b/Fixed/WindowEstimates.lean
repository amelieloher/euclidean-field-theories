module

public import Phi44.Statements.S8a.Coordinates
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.S8b.Fixed.EnergyJets
import Phi44.Proofs.S8a.Cumbd.Factors

/-! Uniform field envelopes and the positive fitted slope on the
shooting windows used in Proposition 8.17. -/

open Filter Set
open scoped Matrix Topology

namespace Phi44.Proofs.Fixed

/-- At sufficiently small bare coupling the shooting window supplies both
the field derivative bounds and the hypotheses of the fitted equation. -/
public theorem fixed_window_estimates (hFit : FittedEquation.Stmt) (hExp : EnergyExpansion.Stmt)
    (hG : GaussianReference.Stmt) (hAvg : FlowGaussianAverages.Stmt) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ b : ℕ in atTop, ∀ [NeZero b], Odd b →
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ (cst : AdmConstants), cst.ϱ' = ρ → cst.θ = θ →
    ∀ K > (0 : ℝ), ∀ W > (0 : ℝ), ∃ E > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
    ∀ (Q M m : ℕ) [NeZero Q], Even Q → m ≤ M →
    ∀ {l t v r G : ℝ},
      InWindow b m (levelSide Q b M m) cst t K W g 0 (flowEnergy b Q M l g m) v r G →
      (∀ k, 2 ≤ k → k ≤ 5 → DerivBound ρ k (flowEnergy b Q M l g m) E) ∧
        ∃ D : ℝ → ℝ, ∀ v ∈ Icc (1 / 2 : ℝ) 2,
          HasDerivWithinAt (coordPsi b m (levelSide Q b M m) t (flowEnergy b Q M l g m))
            (D v) (Icc (1 / 2) 2) v ∧ 1 / 2 ≤ D v := by
  obtain ⟨c, hc, C, hC, hRef⟩ := hG
  unfold FittedEquation.Stmt at hFit
  unfold EnergyExpansion.Stmt at hExp
  filter_upwards [hFit, hExp, Ioo_mem_nhdsGT hc] with ρ hFit hExp hρ
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with b hb
  intro _ ho
  obtain ⟨E₀, hE₀, hExp⟩ := hExp b hb ho
  filter_upwards [hFit b hb ho, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with θ hFit hθ
  obtain ⟨ε, hε, hFit⟩ := hFit
  intro cst hcst hcθ K hK W hW
  let S := (2 * (1 - Real.exp (-(ρ / 2)))⁻¹) ^ 4
  let D := cst.ς ^ 2 * K ^ 2 + 2 * S * K ^ 3
  let J := (1 + 2 * C) * W
  let E := C + E₀ * (1 + W) + 2 * S * D + D + E₀ * W
  let g₀ := min (1 / 2) (ε / (2 * (J + D) + 1))
  have hD : 0 ≤ D := by dsimp [D, S]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hg₀ : 0 < g₀ := lt_min (by norm_num) (by positivity)
  refine ⟨E, by dsimp only [E]; positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hg₀] with g hg
  intro Q M m _ hQ hm l t v r G hw
  let N := levelSide Q b M m
  let H := flowEnergy b Q M l g m
  have hN : Even N := hQ.mul_right _
  have hco := hw.2.2.1
  have hν : v ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
    have hh := abs_le.mp hw.2.2.2.2.2.2.1
    exact ⟨by linarith only [hh.1], by linarith only [hh.2]⟩
  have ht : t ∈ Ioc (0 : ℝ) 1 :=
    ⟨hco.1.1.1, hco.1.1.2.trans (hcθ ▸ hθ.2.le.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))⟩
  have hG := hw.2.2.2.2.1
  have hgmax := hw.2.2.2.2.2.1
  have hG₁ : G ≤ 1 := by
    have hh := hg.2.le.trans (min_le_left (1 / 2 : ℝ) (ε / (2 * (J + D) + 1)))
    linarith only [hh, hgmax]
  have hG₂ : G ^ 2 ≤ G := by nlinarith only [mul_nonneg hG.le (sub_nonneg.mpr hG₁)]
  have hs : θ ∈ Ioc (0 : ℝ) 1 := ⟨hθ.1, hθ.2.le.trans (by norm_num)⟩
  have hrem := hw.2.2.2.1
  have hsmallr : |r| ≤ W * G ^ 2 := by simpa only [add_zero] using hw.2.2.2.2.2.2.2
  have hExp' := hExp θ hs W hW.le N hN m t H v r G (hcθ ▸ hco) hG hG₁
    (by simpa only [hcst, hcθ] using hrem) hsmallr
  have hdec := ((hRef b hb ho).1 N hN m v hco.2.1 t ht).2.2.2.2.2.1
  have hInv (x y : TorusSite N) : |(refCov b m N v t)⁻¹ x y| ≤ C * Real.exp (-c * torusDist x y) :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (hdec x y))
  have hT (x y : TorusSite N) : |refInvDerivT b m N v t x y| ≤ C * Real.exp (-c * torusDist x y) :=
    (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans (hdec x y)
  have he := window_energy_jets hw (hcst ▸ hρ.1) (hcst ▸ hρ.2.le) hK hW.le hE₀.le hC.le hG₁
    hInv hT (by simpa only [hcst] using hExp'.2)
  dsimp only at he
  rw [hcst] at he
  change (∀ x y, |coordB b m N t H v x y| ≤ J * G ^ 2 * env ρ 1 ![x, y]) ∧
    DerivBound ρ 2 H (C + E₀ * (1 + W) * G) ∧ DerivBound ρ 3 H (2 * S * D * G) ∧
    DerivBound ρ 4 H (D * G) ∧ DerivBound ρ 5 H (E₀ * W * G ^ 2) at he
  have mono {k : ℕ} {P R : ℝ} (h : DerivBound ρ k H P) (hPR : P ≤ R) : DerivBound ρ k H R :=
    fun φ xs => (h φ xs).trans (mul_le_mul_of_nonneg_right hPR (Cumbd.envelope_nonneg _ _ _))
  have hEparts : C + E₀ * (1 + W) ≤ E ∧ 2 * S * D ≤ E ∧ D ≤ E ∧ E₀ * W ≤ E := by
    dsimp only [E]
    have hSD : 0 ≤ 2 * S * D := by positivity
    have hEW : 0 ≤ E₀ * W := by positivity
    have hCE : 0 ≤ C + E₀ * (1 + W) := by positivity
    exact ⟨by linarith only [hSD, hD, hEW], by linarith only [hCE, hD, hEW],
      by linarith only [hCE, hSD, hEW], by linarith only [hCE, hSD, hD]⟩
  refine ⟨?_, ?_⟩
  · intro k hk hk'
    interval_cases k
    · exact mono he.2.1 ((add_le_add le_rfl (mul_le_of_le_one_right (by positivity) hG₁)).trans hEparts.1)
    · exact mono he.2.2.1 ((mul_le_of_le_one_right (by positivity) hG₁).trans hEparts.2.1)
    · exact mono he.2.2.2.1 ((mul_le_of_le_one_right hD hG₁).trans hEparts.2.2.1)
    · exact mono he.2.2.2.2 ((mul_le_of_le_one_right (by positivity) (hG₂.trans hG₁)).trans hEparts.2.2.2)
  · have hg' := hg.2.le.trans (min_le_right (1 / 2 : ℝ) (ε / (2 * (J + D) + 1)))
    have hh := (le_div_iff₀ (show 0 < 2 * (J + D) + 1 by positivity)).mp hg'
    have hJε : J * G ^ 2 ≤ ε := by
      have hh' := mul_le_mul_of_nonneg_left (hG₂.trans hgmax) hJ
      nlinarith only [hh, hh', mul_nonneg hg.1.le hD, hg.1.le]
    have hDε : D * G ≤ ε := by
      have hh' := mul_le_mul_of_nonneg_left hgmax hD
      nlinarith only [hh, hh', mul_nonneg hg.1.le hJ, hg.1.le]
    have h6 (ν : ℝ) (hν : ν ∈ Icc (1 / 2 : ℝ) 2) (_ : coordPsi b m N t H ν = 0)
        (xs : Fin 6 → TorusSite N) :=
      (hAvg b Q M hb ho hQ l g hg.1 m hm ν hν t ht 6 (by simp) xs).2.1
    obtain ⟨⟨D', _, hD'⟩, _⟩ := hFit N hN m t H (hcθ ▸ hco.1) h6 v hν
      (fun x y => (he.1 x y).trans (mul_le_mul_of_nonneg_right hJε (by
        unfold env
        exact Finset.sum_nonneg fun x _ => by simp [Real.exp_nonneg]))) (mono he.2.2.2.1 hDε)
    exact ⟨D', hD'⟩

end Phi44.Proofs.Fixed
