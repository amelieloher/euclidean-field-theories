module

public import SigmaModel.Proofs.Drift.OneStep.SquareCorrections
public import SigmaModel.Proofs.Drift.OneStep.TensorNorm
import SigmaModel.Proofs.Drift.OneStep.StripAlgebra

/-!
# Plane correction bounds at time zero

L2387, L2396, L2400 and L2407. The regularity statement supplies
the uniform output rate and the difference estimate of the
two plane Gaussian corrections.
-/

public section

open Filter
open scoped ENNReal Topology

namespace SigmaModel.DriftMapOneStepBounds

open DriftWard

/-- A canonical plane correction when its limit exists. -/
noncomputable def planeCorrection {d : ℕ} (φ : ℝ → ℝ) (L : ℕ) [NeZero L]
    (A : DriftTensors d Lattice) (m : ℕ) (p : Fin 2) : DriftTensor d Lattice m :=
  fun I w => limUnder atTop (fun s : ℕ =>
    squareCorrections φ L s A m p ((squarePeriods s).proj ∘ I) w)

theorem planeCorrection_limit {d L m : ℕ} [NeZero L] {φ : ℝ → ℝ}
    {A : DriftTensors d Lattice} {D : Fin 2 → DriftTensor d Lattice m}
    (hD : IsDriftPlaneCorrections φ L A m D) (p : Fin 2) :
    planeCorrection φ L A m p = D p := by
  funext I w
  exact (hD p I w).limUnder_eq

private theorem strip_mono {a b : ℝ} (hab : a ≤ b) (k : Lattice → ℝ) :
    driftStripNorm k a ≤ driftStripNorm k b :=
  iSup₂_le fun p hp => le_iSup₂_of_le p (fun i => (hp i).trans_le hab) le_rfl

/-- Use the plane line regularity on the smaller input rate. -/
theorem plane_correction_bounds (hReg : DriftMapRegularity.Stmt)
    (d : ℕ) (hd : 2 ≤ d) (φ : ℝ → ℝ) (hφ : IsBump φ) (F : FormClass) :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ ε : ℝ, 0 < ε ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ B : ℝ, 0 < B → ∃ C : ℝ, 0 < C ∧
        ∀ (κ κ' : Lattice → ℝ) (A A' : DriftTensors d Lattice),
          IsDriftScalar F (h / 2) ε κ → IsDriftScalar F (h / 2) ε κ' →
          A.K = convKer κ → A'.K = convKer κ' →
          ∀ (m : ℕ), m = 2 ∨ m = 4 ∨ m = 6 →
          let r := fun x y : Lattice => euclNorm (y - x)
          (∀ n, n = 4 ∨ n = 6 →
            IsDriftTensor h (A.entry n) ∧ IsDriftTensor h (A'.entry n) ∧
            driftTensorNorm r h (A.entry n) ≤ ENNReal.ofReal B ∧
            driftTensorNorm r h (A'.entry n) ≤ ENNReal.ofReal B) →
          IsDriftPlaneCorrections φ L A m (fun p => planeCorrection φ L A m p) ∧
          IsDriftPlaneCorrections φ L A' m (fun p => planeCorrection φ L A' m p) ∧
          ∀ p, driftTensorNorm r c (planeCorrection φ L A m p) ≤ ENNReal.ofReal C ∧
            driftTensorNorm r c
              (planeCorrection φ L A' m p - planeCorrection φ L A m p) ≤
              ENNReal.ofReal C * (driftStripNorm (κ' - κ) h +
                driftTensorNorm r h (A'.F - A.F) + driftTensorNorm r h (A'.G - A.G)) := by
  obtain ⟨c, hR, hc, hhR, _, reg⟩ := hReg φ hφ F d hd
  refine ⟨c, 2 * hR, hc, by positivity, fun h hh hSmall => ?_⟩
  obtain ⟨ε, hε, L₀, reg⟩ := reg (h / 2) (half_pos hh) (by linarith)
  refine ⟨ε, hε, L₀, fun L _ hL B hB => ?_⟩
  obtain ⟨C, hC, reg⟩ := reg L hL B hB
  refine ⟨C, hC, ?_⟩
  intro κ κ' A A' hκ hκ' hK hK' m hm r hA
  have hInput (n : ℕ) (hn : n = 4 ∨ n = 6) :
      IsDriftTensor (h / 2) (A.entry n) ∧ IsDriftTensor (h / 2) (A'.entry n) ∧
      driftTensorNorm r (h / 2) (A.entry n) ≤ ENNReal.ofReal B ∧
      driftTensorNorm r (h / 2) (A'.entry n) ≤ ENNReal.ofReal B := by
    have hnpos : 0 < n := by rcases hn with rfl | rfl <;> decide
    have hMono := tensorNorm_rate_mono (d := d) r (fun _ _ => Real.sqrt_nonneg _) hnpos
      (show h / 2 ≤ h by linarith)
    obtain ⟨⟨hNA, hLA⟩, ⟨hNA', hLA'⟩, hBA, hBA'⟩ := hA n hn
    exact ⟨⟨(hMono _).trans_lt hNA, hLA⟩, ⟨(hMono _).trans_lt hNA', hLA'⟩,
      (hMono _).trans hBA, (hMono _).trans hBA'⟩
  obtain ⟨⟨D, η, hη, hLim, hLine⟩, _⟩ := reg κ κ' A A' hκ hκ' hK hK' hInput m hm
  have hLim₀ : IsDriftPlaneCorrections φ L A m (D 0) := by
    simpa only [mix_zero] using hLim 0 ⟨by linarith, by linarith⟩
  have hLim₁ : IsDriftPlaneCorrections φ L A' m (D 1) := by
    simpa only [mix_one] using hLim 1 ⟨by linarith, by linarith⟩
  have he₀ : (fun p => planeCorrection φ L A m p) = D 0 :=
    funext (planeCorrection_limit hLim₀)
  have he₁ : (fun p => planeCorrection φ L A' m p) = D 1 :=
    funext (planeCorrection_limit hLim₁)
  refine ⟨he₀.symm ▸ hLim₀, he₁.symm ▸ hLim₁, fun p => ?_⟩
  rw [planeCorrection_limit hLim₀, planeCorrection_limit hLim₁]
  have hBound := (hLine p).2.1 0 (by decide) 0 (by simp)
  simp only [iteratedDeriv_zero, pow_zero, mul_one] at hBound
  refine ⟨hBound, (hLine p).2.2.trans ?_⟩
  have hF := tensorNorm_rate_mono (d := d) r (fun _ _ => Real.sqrt_nonneg _)
    (by decide : 0 < 4) (show h / 2 ≤ h by linarith) (A.F - A'.F)
  have hG := tensorNorm_rate_mono (d := d) r (fun _ _ => Real.sqrt_nonneg _)
    (by decide : 0 < 6) (show h / 2 ≤ h by linarith) (A.G - A'.G)
  have hk : driftStripNorm (κ - κ') (h / 2) ≤ driftStripNorm (κ' - κ) (h / 2) := by
    rw [show κ - κ' = (-1 : ℝ) • (κ' - κ) by
      funext x
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring]
    simpa using stripNorm_smul_le (h := h / 2) (κ' - κ) (-1)
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (hk.trans (strip_mono (by linarith) _))
      (hF.trans_eq (tensorNorm_sub_comm _ _ _ _)))
      (hG.trans_eq (tensorNorm_sub_comm _ _ _ _))) zero_le

end SigmaModel.DriftMapOneStepBounds
