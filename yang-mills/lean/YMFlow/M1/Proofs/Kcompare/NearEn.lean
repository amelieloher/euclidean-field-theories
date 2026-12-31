module

public import YMFlow.M1.Proofs.Kcompare.NearAux
public import YMFlow.M1.Proofs.Kcompare.Esplit
public import YMFlow.M1.Proofs.Kcompare.Geom
import YMFlow.Lib.LatticeSym.LatticeSym03

/-!
# Kcompare, helper: the energy side in a setting (Step 3 of the note)

`energy_setting`: in a setting of Definition 6.6 with `D = 10` and centre `o = e₁`, at `V ∈ 𝒰` with
`V(B(V)) = g(V)V` (Statement 6.15), the second derivative of `h(B') = H_{m+1}(V(B'))` is close to
`(β'/α)K̃^Λ(e₁,e₂)⟨X_*,X_*⟩`, with `P` the links of the cube, `ρ = (log α)^{10}` and `R = R_Y - 1`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Kcompare

open MeasureTheory YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

open Classical in
theorem energy_setting (hData : Data.Stmt N ε K) (hSbar : Sbar.Stmt N ε K)
    (hSE : SmoothEnergy.Stmt N ε K) (hHinv : Hinv.Stmt N ε K) (hPR : PerRule.Stmt N)
    (hKF : KForm.Stmt N ε K) (hN : Normal.Stmt N ε K) {logW : SU N → Lie N}
    (hlog : ∀ V, expSU (logW V) = V) :
    ∃ CE CEm c' C' Cw : ℝ, 0 ≤ CE ∧ 0 ≤ CEm ∧ 0 < c' ∧ 0 ≤ Cw ∧
    ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) {c₁ : ℝ} {χ₀ : ℝ → ℝ}
      (S : EventSetting F m hm1 c₁ χ₀ 10), 1 < F.βs m →
      ∀ e₁ e₂ : Link (Torus (F.side (m + 1))), e₁.1 = S.o → pdist e₂.1 S.o + 1 ≤ S.RY →
      ∀ V, S.Vof (S.Bfld V) V = gaugeAct (S.g V) V →
      |dirDeriv (fun B' => S.hOf B' V) (S.Bfld V) ![e₁, e₂] ![S.Xstar, S.Xstar] -
          F.βs (m + 1) / F.βs m *
            (perKern (F.side (m + 1)) (F.side (m + 1)) (F.Kt (m + 1) hm1) e₁ e₂ *
              inner ℝ S.Xstar S.Xstar)| ≤
        CE * S.s ^ 2 * coordSum F m hm1 e₁ e₂ V +
          (CEm * (F.βs (m + 1))⁻¹ +
            F.βs (m + 1) / F.βs m * (2 * max (C' * F.βs (m + 1) ^ C' *
                Real.exp (-(c' * ((S.RY : ℝ) - 1)) / (1 + Real.log (F.βs (m + 1)) ^ 2))) 0 +
              (Module.finrank ℝ (Lie N) : ℝ) *
                (F.βs m ^ (-(1 / 2 : ℝ)) / F.βs (m + 1) ^ (-(1 / 2 : ℝ)) * Real.log (F.βs m) ^ 10) *
                (Cw * F.βs (m + 1) * (F.βs (m + 1) ^ (-(1 / 2 : ℝ))) ^ 3))) := by
  obtain ⟨CE, CEm, c', C', Cw, hCE, hCEm, hc', hCw, hEB⟩ := energy_bound hData hSbar hSE hHinv hPR hKF hN
  refine ⟨CE, CEm, c', C', Cw, hCE, hCEm, hc', hCw, ?_⟩
  intro F m hm1 c₁ χ₀ S hα e₁ e₂ he₁ he₂ V hV
  have hP1 : LinkOfCubeT S.o S.RY e₁ := by
    refine linkOfCube_of_pdist ?_
    rw [he₁, Lib.LatticeSym.pdist_self]
    exact S.RY_pos
  have hP2 : LinkOfCubeT S.o S.RY e₂ := linkOfCube_of_pdist he₂
  have hX : ‖S.Xstar‖ ≤ 1 := S.Xstar_norm.le
  have hgV : iotaV (LinkOfCubeT S.o S.RY) (gaugeAct (S.g V) V)
      (expField (F.βs m ^ (-(1 / 2 : ℝ)) • S.Bfld V)) = gaugeAct (S.g V) V := by
    rw [← Vof_eq]; exact hV
  have h10 : Real.log (F.βs m) ^ (10 : ℝ) = Real.log (F.βs m) ^ 10 := Real.rpow_ofNat _ 10
  have hB : ∀ e, LinkOfCubeT S.o S.RY e → ‖S.Bfld V e‖ ≤ Real.log (F.βs m) ^ 10 := fun e _ => by
    have := norm_Bfld_le S hα V e
    rwa [h10] at this
  have hρ : 0 ≤ Real.log (F.βs m) ^ 10 := by
    have := Real.log_pos hα; positivity
  have hRY1 : (1 : ℝ) ≤ S.RY := by exact_mod_cast S.RY_pos
  have h := hEB F m hm1 logW hlog (LinkOfCubeT S.o S.RY) (gaugeAct (S.g V) V) e₁ e₂ hP1 hP2
    S.Xstar S.Xstar hX hX (S.Bfld V) V (S.g V) hgV (Real.log (F.βs m) ^ 10) hB hρ
    ((S.RY : ℝ) - 1) (by linarith) (fun g hg => far_of_not_cube he₁ hg)
  rw [hOf_eq S V, ← add_assoc]
  exact h

end YMFlow.M1.Kcompare
