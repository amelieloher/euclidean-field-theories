module

public import SigmaModel.Statements.Step.Low
public import SigmaModel.Proofs.Step.FormalContraction.OutputBounds
public import SigmaModel.Proofs.Step.FormalContraction.KernelBounds
public import SigmaModel.Proofs.Obs.Covariance.Prediction
public import SigmaModel.Proofs.Obs.Covariance.Covariance
public import SigmaModel.Proofs.Step.FormalBounds.Assembly

/-! Formal coefficient budgets for StepIncrementBound and NominalTerms (L1943, L1964–L1968). -/

public section

namespace SigmaModel

namespace Nominal

open FormalContraction
open scoped Classical

private theorem extract_bounds {I : FormalInput Lattice Lattice} {ρ K : ℝ}
    (hρ : 0 < ρ) (hK : 0 < K)
    (hI : StepSeriesBounds I (anchorWeight I.grid Periods.plane Periods.plane ρ 0) K) :
    let C := collectionConstant (ρ / 2) ρ
    let A := max 1 (max (2 / ρ) (1 + 2*K + 2*C*K + C*(K+4*C*K^2)))
    CoefBound (formalStep I).poly (fun _ _ => A⁻¹) A ∧
      |(formalStep I).α| + |(formalStep I).ζ| ≤ A := by
  let ω := anchorWeight I.grid Periods.plane Periods.plane ρ 0
  have hz : StepSeriesDifference I I ω (K * 0) := by
    have h0 := norm_zero hI.second.1
    constructor <;> simpa only [sub_self, mul_zero] using h0
  have ho := output_of_series hρ (show 0 ≤ ρ / 2 by positivity) le_rfl hK
    (show (0 : ℝ) ≤ 0 by rfl) rfl hI hI hz
  dsimp only at ho
  let C := collectionConstant (ρ / 2) ρ
  let A := max 1 (max (2 / ρ) (1 + 2*K + 2*C*K + C*(K+4*C*K^2)))
  have hA : 1 ≤ A := le_max_left _ _
  have hApos := zero_lt_one.trans_le hA
  have hAρ : A⁻¹ ≤ ρ / 2 := by
    have hh : 2 / ρ ≤ A := (le_max_left _ _).trans (le_max_right _ _)
    have hi := inv_anti₀ (show 0 < 2 / ρ by positivity) hh
    simpa [div_eq_mul_inv, mul_inv_rev, hρ.ne'] using hi
  have hAK : 1 + 2*K + 2*C*K + C*(K+4*C*K^2) ≤ A :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨?_, ?_⟩
  · intro p hp
    refine ⟨inv_pos.mpr hApos, ?_⟩
    have hb := bound_mono (bound_rate_mono (ho.1 p hp) hAρ) hAK
    simpa only [FamilyLe, pairWeight] using hb
  · linarith [ho.2.1, abs_nonneg (formalStep I).d₂, abs_nonneg (formalStep I).d₄]

private theorem fixed_side (Cl : StepClass) (hCl : Cl.IsValid) (n ℓ : ℕ) (hℓ : 0 < ℓ)
    (σ : ℕ → ℕ → ℝ) (a cP BP : ℝ) (hcP : 0 < cP) (hBP : 0 < BP)
    (hPred : ∀ (g : StepGrid) (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ),
      g.IsRegular Cl.A → g.side = ℓ → IsForm Cl.F κ → g.IsCovariance κ C →
      KernelLe (fun x Y => g.centreDist x Y / g.side) cP (g.pred C)
        BP (BP * (g.side : ℝ)^2)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (X : StepData) (L : ℕ) (W Kc P H : ℝ) (k : ℕ),
      X.IsRegular Cl n L σ a W Kc P H k → X.g.side = ℓ →
      CoefBound (X.formalOut n).poly (fun _ _ => K⁻¹) K ∧
      |(X.formalOut n).α| + |(X.formalOut n).ζ| ≤ K := by
  obtain ⟨c, B, hc, _, hB, hSmall⟩ :=
    class_smallOn Covariance.proof Cl hCl cP BP hcP hBP ℓ hℓ 1 one_pos
  let B' := max B a
  let τ : ℕ × ℕ → ℝ := fun p => if 0 < σ p.1 p.2 then σ p.1 p.2 else 1
  have hτ (p : ℕ × ℕ) : 0 < τ p := by
    dsimp [τ]
    split_ifs <;> positivity
  obtain ⟨ρ, K, hρ, hK, hBound⟩ := FormalBounds.proof n ℓ Cl.c₀ c B' τ hc hτ
  let C := collectionConstant (ρ / 2) ρ
  let A := max 1 (max (2 / ρ) (1 + 2*K + 2*C*K + C*(K+4*C*K^2)))
  refine ⟨A, le_max_left _ _, ?_⟩
  intro X L W Kc P H k hX hside
  obtain ⟨ε, κ, C₀, hgeom, hO, _⟩ := hX.kernels
  have hP := hPred X.g κ C₀ hO.grid hside hO.form hO.cov
  rw [← hO.step.2.1] at hP
  have hOsmall := smallOn_bound_mono (hSmall X.g hside X.O κ C₀
    (ε X.lvl) (ε (X.lvl + 1)) hO hP) (le_max_left B a)
  have hbox : InBox τ (fun _ => B') X.poly := by
    intro p hp S
    have hh := hX.coef p hp
    simpa only [τ, ite_eq_left hh.1, pairWeight] using
      (hh.2 S).trans (le_max_right B a)
  have hsym : X.sym.Nonempty := by
    rcases hX.sym with h | h
    · rw [h]
      exact Finset.univ_nonempty
    · rw [h, turnCodes]
      simp
  let I : FormalInput Lattice Lattice :=
    ⟨n, X.g, Periods.plane, Periods.plane, X.O, Cl.c₀, X.sym, X.poly⟩
  have hI : X.formalIn n = I := by
    simp [StepData.formalIn, formalInput, StepOps.fold_plane, hgeom, StepGeometry.ofRoots, I]
  have hb := (hBound X.g X.sym hO.grid.lawful hside hsym Lattice Lattice
    Periods.plane Periods.plane (plane_coarse X.g) X.O X.poly hOsmall hbox).2.1 0
  have hs : StepSeriesBounds I (anchorWeight I.grid Periods.plane Periods.plane ρ 0) K :=
    ⟨hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1 2 (by decide), hb.2.2.2.2.1 4 (by decide)⟩
  rw [StepData.formalOut, hI]
  exact extract_bounds hρ hK hs

private theorem budget_mono {a : PolyCoef} {K K' : ℝ} (hK : 1 ≤ K) (hKK : K ≤ K')
    (ha : CoefBound a (fun _ _ => K⁻¹) K) :
    CoefBound a (fun _ _ => K'⁻¹) K' := by
  have hKpos := zero_lt_one.trans_le hK
  intro p hp
  refine ⟨inv_pos.mpr (hKpos.trans_le hKK), ?_⟩
  have hb : FamilyLe K⁻¹ K (a p.1 p.2) := (ha p hp).2
  exact bound_mono (bound_rate_mono hb (inv_anti₀ hKpos hKK)) hKK

/-- The output polynomials and both increment coefficients have a common uniform budget. -/
theorem formal_budget (n : ℕ) (Cl : StepClass) (hCl : Cl.IsValid) :
    Uniformly n Cl fun _ K X =>
      CoefBound (X.formalOut n).poly (fun _ _ => K⁻¹) K ∧
      |(X.formalOut n).α| + |(X.formalOut n).ζ| ≤ K := by
  obtain ⟨cP, BP, ℓ₀, hcP, hBP, hPred⟩ := Prediction.proof Cl.A Cl.F
  refine ⟨0, max 1 ℓ₀, 0, ?_⟩
  intro L hL σ a
  have getBound (ℓ : ℕ) (hℓ : 0 < ℓ) (hℓ₀ : ℓ₀ ≤ ℓ) :=
    fixed_side Cl hCl n ℓ hℓ σ a cP BP hcP hBP (by
      intro g κ C hg hs hk hC
      have hp := (hPred g hg (hs ▸ hℓ₀) κ C hk hC).1 [] (by simp)
      simpa [latticeDiff] using hp)
  obtain ⟨K₁, hK₁, h₁⟩ := getBound L (by omega) (by omega)
  obtain ⟨K₂, hK₂, h₂⟩ := getBound (5 * L) (by omega) (by omega)
  refine ⟨1, le_rfl, fun W _ => ⟨1, le_rfl, fun Kc _ =>
    ⟨max K₁ K₂, hK₁.trans (le_max_left _ _), fun P _ =>
      ⟨0, fun H _ k _ X hX => ?_⟩⟩⟩⟩
  rcases hX.side with hs | hs
  · obtain ⟨ha, hb⟩ := h₁ X L W Kc P H k hX hs
    exact ⟨budget_mono hK₁ (le_max_left _ _) ha, hb.trans (le_max_left _ _)⟩
  · obtain ⟨ha, hb⟩ := h₂ X L W Kc P H k hX hs
    exact ⟨budget_mono hK₂ (le_max_right _ _) ha, hb.trans (le_max_right _ _)⟩

end Nominal

theorem StepIncrementBound.proof : StepIncrementBound.Stmt := by
  intro n Cl hn hCl
  refine Uniformly.mono (by omega) (Nominal.formal_budget n Cl hCl) ?_
  intro m K X hK hnormal h
  unfold StepData.increment
  have hb : 0 < X.b := zero_lt_one.trans_le hnormal.strength
  calc
    _ ≤ |(X.formalOut n).α| + |(X.formalOut n).ζ / X.b| := abs_add_le _ _
    _ ≤ |(X.formalOut n).α| + |(X.formalOut n).ζ| := by
      rw [abs_div, abs_of_pos hb]
      exact add_le_add le_rfl (div_le_self (abs_nonneg _) hnormal.strength)
    _ ≤ K := h.2

end SigmaModel
