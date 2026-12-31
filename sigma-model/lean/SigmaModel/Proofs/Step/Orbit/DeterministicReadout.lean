module

public import SigmaModel.Proofs.Step.Orbit.DeterministicBudget
public import SigmaModel.Proofs.Step.Orbit.WeightedArrays

/-! Assemble the finite prediction errors with the common-chart Taylor estimate
(L1836–L1839, L1859–L1864). -/

public section

namespace SigmaModel.Orbit

open LiftFlatScore Filter
open scoped Topology

open Classical in
theorem deterministic_readout (n r : ℕ) (hr : 4 ≤ r) (c B A : ℝ)
    (hc : 0 < c) (hB : 0 < B) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {D 𝕜 : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [RCLike 𝕜]
        (g : StepGrid) (P : Lattice → Lattice → ℝ) (x : Lattice)
        (Q : Finset Lattice) (E : Finset (EdgeOf Lattice))
        (f : Config Lattice n → 𝕜) (e : Sph n) (u N : ℝ)
        (S : Finset Lattice) (v : Lattice → D → Amb n)
        (sym : Finset (Bool × Bool × Bool)),
      g.IsLawful → 0 < u → Periods.plane.IsTermAt r u x Q E f N →
      (∀ ds : List (Fin 2), ds.length ≤ 3 → ∀ (x : Lattice) (T : Finset Lattice),
        ∑ Y ∈ T, Real.exp (c * (g.centreDist x Y / g.side)) *
          |latticeDiff ds (fun x => P x Y) x| ≤ B / (g.side : ℝ) ^ ds.length) →
      (∀ Y ∈ S, LiftFlatScore.JetAt 3 (v Y) 0 (A * u * (1 + euclNorm Y) ^ 8)) →
      (sym = turnCodes ∨ sym = Finset.univ) →
      f (fun _ => e) = 0 →
      (∀ (v : Amb n) (h : IsFrame (e : Amb n) v) (μ : Fin 2),
        iteratedDeriv 2 (fun s : ℝ => f fun y => tilt h (s * (y μ - x μ : ℤ))) 0 = 0) →
      let I := Periods.plane.sites E
      let w (y : Lattice) := min 1 (u * (1 + (Periods.plane.graphDist y x : ℝ)) ^ 8)
      let F := fun z => f (anchoredChart I e w z)
      let t := (g.side : ℝ)⁻¹
      ∀ (z : (Bool × Bool × Bool) → D → I → Amb n)
        (G : (Bool × Bool × Bool) → D → 𝕜),
      (∀ i : I, w i = u * (1 + (Periods.plane.graphDist i x : ℝ)) ^ 8) →
      (∀ γ, LiftFlatScore.JetAt 3 (fun s => z γ s - fun i : I =>
        (w i)⁻¹ • ∑ Y ∈ S, predArray g P x (turnAt γ x i - x) Y • v Y s) 0 (t ^ 3)) →
      (∀ γ, G γ =ᶠ[𝓝 0] fun s => F (z γ s)) →
      (∀ γ (i : I), ‖w i • tang (e : Amb n) (z γ 0 i)‖ ≤ 1 / 2) →
      (∀ γ k, ∀ hk : k ∈ E,
        let i : I := ⟨k.1, graph_start_mem Periods.plane E k hk⟩
        let i' : I := ⟨Periods.plane.tip k, graph_tip_mem Periods.plane E k hk⟩
        ‖w i' • tang (e : Amb n) (z γ 0 i') - w i • tang (e : Amb n) (z γ 0 i)‖ ≤ u / 2) →
      LiftFlatScore.JetAt 3 (fun s => ∑ γ ∈ sym, G γ s) 0 (C * N * t ^ 4) := by
  classical
  obtain ⟨K, hK, harray⟩ := weighted_array_jets c B hc hB
  let A' := K * A + 1
  have hA' : 0 ≤ A' := by dsimp [A']; positivity
  obtain ⟨C, hC, hdet⟩ := deterministic_chart_budget n r hr A' hA'
  refine ⟨C, hC, ?_⟩
  intro D 𝕜 _ _ _ g P x Q E f e u N S v sym hg hu hf hrow hv hsym hzero htest
    I w F t z G hw herr hread hclose hchord
  have ht : 0 < t := inv_pos.mpr (by exact_mod_cast hg.side_pos)
  have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hg.side_pos)
  let a := fun γ s (i : I) =>
    (w i)⁻¹ • ∑ Y ∈ S, predLinear g P x (turnAt γ x i - x) Y • v Y s
  let b := fun γ s (i : I) =>
    (w i)⁻¹ • ∑ Y ∈ S, predQuadratic g P x (turnAt γ x i - x) Y • v Y s
  let d := fun γ s (i : I) =>
    (w i)⁻¹ • ∑ Y ∈ S, predArray g P x (turnAt γ x i - x) Y • v Y s
  let q := fun γ s => z γ s - a γ s - b γ s
  have hArray (γ : Bool × Bool × Bool) :
      LiftFlatScore.JetAt 3 (a γ) 0 (K * A * t) ∧
      LiftFlatScore.JetAt 3 (b γ) 0 (K * A * t ^ 2) ∧
      LiftFlatScore.JetAt 3 (fun s => d γ s - a γ s - b γ s) 0 (K * A * t ^ 3) := by
    have h := harray g hg P hrow x 3 I S v 0 A u γ hA hu hv
    refine ⟨?_, ?_, ?_⟩
    · dsimp [a, t]
      simp_rw [hw]
      simpa only [div_eq_mul_inv] using h.1
    · dsimp [b, t]
      simp_rw [hw]
      simpa only [div_eq_mul_inv, inv_pow] using h.2.1
    · have he :
          (fun s => d γ s - a γ s - b γ s) = fun s (i : I) =>
            (w i)⁻¹ • ∑ Y ∈ S,
              (predArray g P x (turnAt γ x i - x) Y -
                predLinear g P x (turnAt γ x i - x) Y -
                predQuadratic g P x (turnAt γ x i - x) Y) • v Y s := by
        funext s i
        simp only [d, a, b, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, smul_sub]
      rw [he]
      simp_rw [hw]
      simpa only [t, div_eq_mul_inv, inv_pow] using h.2.2
  have hq (γ : Bool × Bool × Bool) : LiftFlatScore.JetAt 3 (q γ) 0 (A' * t ^ 3) := by
    have he : q γ = fun s => (z γ s - d γ s) + (d γ s - a γ s - b γ s) := by
      funext s
      dsimp [q]
      abel
    rw [he]
    exact ((herr γ).add (hArray γ).2.2).mono (by dsimp [A']; ring_nf; exact le_rfl)
  have heq (γ : Bool × Bool × Bool) (s : D) : a γ s + b γ s + q γ s = z γ s := by
    dsimp [q]
    abel
  have h := hdet x Q E f e u N t g P S v sym hu ht.le ht1 hf hsym hzero htest q
    (fun γ _ => ((hArray γ).1).mono (by dsimp [A']; nlinarith only [ht.le]))
    (fun γ _ => ((hArray γ).2.1).mono (by dsimp [A']; nlinarith only [sq_nonneg t]))
    (fun γ _ => hq γ) (fun γ i => by
      change ‖w i • tang (e : Amb n) ((a γ 0 + b γ 0 + q γ 0) i)‖ ≤ 1 / 2
      rw [heq]; exact hclose γ i)
    (fun γ k hk => by
      let i : I := ⟨k.1, graph_start_mem Periods.plane E k hk⟩
      let i' : I := ⟨Periods.plane.tip k, graph_tip_mem Periods.plane E k hk⟩
      change ‖w i' • tang (e : Amb n) ((a γ 0 + b γ 0 + q γ 0) i') -
        w i • tang (e : Amb n) ((a γ 0 + b γ 0 + q γ 0) i)‖ ≤ u / 2
      rw [heq]
      exact hchord γ k hk)
  have hEq : (fun s => ∑ γ ∈ sym, G γ s) =ᶠ[𝓝 0] fun s =>
      ∑ γ ∈ sym, F (a γ s + b γ s + q γ s) := by
    filter_upwards [eventually_all.mpr hread] with s hs
    exact Finset.sum_congr rfl fun γ _ => by rw [hs γ, heq]
  exact h.congr hEq

end SigmaModel.Orbit
