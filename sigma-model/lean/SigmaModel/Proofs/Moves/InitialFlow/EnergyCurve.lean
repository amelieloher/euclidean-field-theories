module

public import SigmaModel.Proofs.Moves.InitialFlow.PairCurvature
public import SigmaModel.Proofs.Moves.PairTrace.Geometry

/-! Initial energy along a projected path, P2:L1592–1596. -/

public section

namespace SigmaModel.CompactInitialFlowTests

open Compact PairTrace Set
open scoped InnerProductSpace

noncomputable section

/-- The unit-temperature torus energy is the sum of the pair deficits. -/
theorem torusEnergy_one_eq_pair_sum {R n : ℕ} [NeZero R] (q : Config (Site R R) n) :
    torusEnergy 1 q = ∑ e : Bond R, (1 - ⟪(q e.1 : Amb n), (q e.tip : Amb n)⟫_ℝ) := by
  simp only [torusEnergy, energyOn, bondsMeeting_univ]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro i _
  simp only [bondEnergy, Bond.tip, norm_sub_sq_real]
  have hx : ‖(q x : Amb n)‖ = 1 := by simp
  have hy : ‖(q (x + step R R i) : Amb n)‖ = 1 := by simp
  rw [hx, hy]
  ring

variable {R n : ℕ} [NeZero R]

/-- The sum of bond deficits along the initial flow, with energy at temperature one. -/
@[expose] def energyCurve (η : Site R R → ℝ) (q : Config (Site R R) n) (z : Sph n) :
    ℝ → ℝ :=
  fun t => ∑ e : Bond R, pairDeficit (η e.1) (η e.tip) z (q e.1) (q e.tip) t

theorem energyCurve_eq {η : Site R R → ℝ} {q : Config (Site R R) n} {z : Sph n}
    {Q : ℝ → Config (Site R R) n} (hQ : IsProjectedPath η z q Q) (t : ℝ) :
    energyCurve η q z t = torusEnergy 1 (Q t) := by
  rw [torusEnergy_one_eq_pair_sum]
  unfold energyCurve
  apply Finset.sum_congr rfl
  intro e _
  rw [pairDeficit, hQ t e.1, hQ t e.tip]

theorem energyCurve_zero (η : Site R R → ℝ) (q : Config (Site R R) n) (z : Sph n) :
    energyCurve η q z 0 = torusEnergy 1 q := by
  rw [torusEnergy_one_eq_pair_sum]
  simp only [energyCurve, pairDeficit_zero]

private theorem extension_eq (η : Site R R → ℝ) (q : Config (Site R R) n) (z : Sph n) :
    (fun t => normalizedExtension (torusEnergy 1) (fun x => projectedFlow (η x) t z (q x))) =
      energyCurve η q z := by
  funext t
  rw [normalizedExtension_flow]
  exact (energyCurve_eq (Q := flowConfig η z q) (fun _ _ => rfl) t).symm

theorem energyCurve_flowFirst (η : Site R R → ℝ) (q : Config (Site R R) n) (z : Sph n) :
    flowFirst η (torusEnergy 1) q z = deriv (energyCurve η q z) 0 := by
  rw [flowFirst, extension_eq]

theorem energyCurve_flowSecond (η : Site R R → ℝ) (q : Config (Site R R) n) (z : Sph n) :
    flowSecond η (torusEnergy 1) q z = deriv (deriv (energyCurve η q z)) 0 := by
  rw [flowSecond, extension_eq]

theorem energyCurve_deriv (η : Site R R → ℝ) (q : Config (Site R R) n) (z : Sph n) (t : ℝ) :
    HasDerivAt (energyCurve η q z)
      (∑ e : Bond R, deriv (pairDeficit (η e.1) (η e.tip) z (q e.1) (q e.tip)) t) t := by
  unfold energyCurve
  apply HasDerivAt.fun_sum
  intro e _
  have h := pairDeficit_deriv (η e.1) (η e.tip) z (q e.1) (q e.tip) t
  exact h.congr_deriv h.deriv.symm

theorem energyCurve_second (η : Site R R → ℝ) (q : Config (Site R R) n) (z : Sph n) (t : ℝ) :
    HasDerivAt (deriv (energyCurve η q z))
      (∑ e : Bond R, deriv (deriv (pairDeficit (η e.1) (η e.tip) z (q e.1) (q e.tip))) t) t := by
  have he : deriv (energyCurve η q z) = fun s =>
      ∑ e : Bond R, deriv (pairDeficit (η e.1) (η e.tip) z (q e.1) (q e.tip)) s :=
    funext fun s => (energyCurve_deriv η q z s).deriv
  rw [he]
  apply HasDerivAt.fun_sum
  intro e _
  have h := pairDeficit_hasDerivAt_deriv (η e.1) (η e.tip) t z (q e.1) (q e.tip)
  exact h.congr_deriv h.deriv.symm

private theorem pairDeficit_off_support {z u v : Sph n} :
    deriv (deriv (pairDeficit 0 0 z u v)) = 0 := by
  funext t
  rw [(pairDeficit_hasDerivAt_deriv 0 0 t z u v).deriv]
  simp [pairCurvature]

private def localBonds (y : Site R R) (k : ℕ) : Finset (Bond R) :=
  Finset.univ.filter fun e => e.1 ∈ ball y (k + 1) ∧ e.tip ∈ ball y (k + 1)

private theorem get_local_second (η : Site R R → ℝ) (y : Site R R) (k : ℕ)
    (hs : ∀ x ∉ ball y k, η x = 0) (q : Config (Site R R) n) (z : Sph n) (t : ℝ) :
    deriv (deriv (energyCurve η q z)) t =
      ∑ e ∈ localBonds y k,
        deriv (deriv (pairDeficit (η e.1) (η e.tip) z (q e.1) (q e.tip))) t := by
  rw [(energyCurve_second η q z t).deriv]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro e _ he
  have haway : ¬ (e.1 ∈ ball y k ∨ e.tip ∈ ball y k) := by
    intro h
    exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, bond_endpoints_ball y e h⟩)
  rw [hs _ (fun h => haway (Or.inl h)), hs _ (fun h => haway (Or.inr h)),
    pairDeficit_off_support]
  rfl

/-- With rates supported on a fixed square, the initial energy curvature is
bounded at zero and varies uniformly little over short times, for all periods
large enough to contain the enlarged square. -/
theorem energyCurve_curvature_uniform (n k : ℕ) :
    ∃ M : ℝ, 0 < M ∧
      (∀ R [NeZero R], 2 * (k + 1) + 1 ≤ R → ∀ (y : Site R R) (η : Site R R → ℝ),
        (∀ x, η x ∈ Icc (0 : ℝ) 1) → (∀ x ∉ ball y k, η x = 0) →
        ∀ (q : Config (Site R R) n) (z : Sph n),
          |deriv (deriv (energyCurve η q z)) 0| ≤ M) ∧
      ∀ h > (0 : ℝ), ∃ T > (0 : ℝ),
        ∀ R [NeZero R], 2 * (k + 1) + 1 ≤ R → ∀ (y : Site R R) (η : Site R R → ℝ),
          (∀ x, η x ∈ Icc (0 : ℝ) 1) → (∀ x ∉ ball y k, η x = 0) →
          ∀ (q : Config (Site R R) n) (z : Sph n) (t : ℝ), t ∈ Icc 0 T →
            |deriv (deriv (energyCurve η q z)) t -
              deriv (deriv (energyCurve η q z)) 0| ≤ h := by
  obtain ⟨M, hM, hbound, hmod⟩ := pairDeficit_curvature_uniform n
  let N : ℕ := 2 * (2 * (k + 1) + 1)^2
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  have card_le (R : ℕ) [NeZero R] (hR : 2 * (k + 1) + 1 ≤ R) (y : Site R R) :
      ((localBonds y k).card : ℝ) ≤ N := by
    exact_mod_cast square_bonds_card y hR
  refine ⟨N * M, mul_pos hN hM, ?_, ?_⟩
  · intro R _ hR y η hη hs q z
    rw [get_local_second η y k hs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _e ∈ localBonds y k, M :=
        Finset.sum_le_sum fun e _ => hbound _ _ (hη _) (hη _) z (q e.1) (q e.tip)
      _ ≤ N * M := by
        simpa using mul_le_mul_of_nonneg_right (card_le R hR y) hM.le
  · intro h hh
    obtain ⟨d, hd, hsmall⟩ := hmod (h / N) (div_pos hh hN)
    refine ⟨d / 2, by positivity, ?_⟩
    intro R _ hR y η hη hs q z t ht
    have htd : t < d := ht.2.trans_lt (by linarith)
    rw [get_local_second η y k hs, get_local_second η y k hs, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _e ∈ localBonds y k, h / N :=
        Finset.sum_le_sum fun e _ => (hsmall _ _ (hη _) (hη _) z (q e.1) (q e.tip) t ht.1 htd).le
      _ ≤ N * (h / N) := by
        simpa using mul_le_mul_of_nonneg_right (card_le R hR y) (div_nonneg hh.le hN.le)
      _ = h := by field_simp

end
end SigmaModel.CompactInitialFlowTests
