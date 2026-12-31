module

public import SigmaModel.Statements.Stiff.Inverse
public import SigmaModel.Proofs.Cal.CancelLocalisation.Recursion
import SigmaModel.Proofs.Cal.CancelLocalisation.Concentration
import SigmaModel.Proofs.Cal.PinnedOneSite.BoundarySum
import SigmaModel.Proofs.Cal.PinnedOneSite.Main
import SigmaModel.Proofs.Stiff.Assembled.Closed.ChainConditional

/-!
# The estimates of one level at large rules (for `CalCancelLocalisation`)

Concentration of the residual field, the history coupling and the exterior influence of the
pinned law, put into the form in which the recursion reads them; and their sum at the scales
`ε = b^(-1/4)`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CalCancelLocalisation

open Compact Stiff Cal

/-- All the estimates of one level. -/
theorem sources (inv : ConditionalInverse.Stmt) :
    ForLargeRules fun r =>
      ∃ CT cT δ₀ Ce ce Bh ch bh H₀ : ℝ, 0 < CT ∧ 0 < cT ∧ 0 < δ₀ ∧ 0 < Ce ∧ 0 < ce ∧
      0 < Bh ∧ 0 < ch ∧ 1 ≤ H₀ ∧
      ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H → r.ChainInput D →
      ∀ E : Reference D true, E.Valid r → ∀ j : Fin s.J, bh ≤ D.b j.val →
        (s.grid hs true j).Legal ∧ 10 ≤ (s.grid hs true j).L ∧
        ∀ (m : ℕ) (ε : ℝ), 40 ≤ m → 0 < ε → ε ≤ δ₀ →
          (∀ V, V ∈ levelSupport D r.t true j.succ → (∀ b, chord V b ≤ 3*ε) →
            Coupled D r E j V (Bh * Real.exp (-ch * D.b j.val)) ∧
            Concentrated D r j V ε CT (CT * Real.exp (-cT * D.b j.val * ε^2))) ∧
          ∀ V, V ∈ levelSupport D r.t true j.succ →
            ∀ (y : s.LevelSite true j.succ) (x : s.LevelSite true j.castSucc),
              (s.grid hs true j).index x = y →
            ∀ (l : ℕ) (G : Level s true j.castSucc → Tensor s.n l) (N : ℝ), Measurable G →
              0 < N → (∀ q, ‖G q‖ ≤ N) →
              (∀ q q', Set.EqOn q q' (Compact.ball x m) → G q = G q') →
              ‖(∫ q, G q ∂Cal.residual D r j V) - ∫ q, G q ∂pinned D r j
                  (Compact.ball y (m/2)) V (fun x => (D.laws true).centres j V x.val)‖ ≤
                2*N*(Ce*D.b j.val*(2*(m : ℝ)+1)^2*Real.exp (-ce*((m/5 : ℕ) : ℝ))) := by
  refine Cal.forLargeRules_mono ?_ (Cal.forLargeRules_and
    (concentration inv ChainConditional.proof)
    (calPinnedExterior_of CalPinnedOneSite.proof CalPinnedBoundarySum.proof))
  intro r hr ⟨⟨CT, cT, Hc, δ₀, hCT, hcT, hHc, hδ₀, hconc⟩, Ce, ce, hCe, hce, He, hHe, hext⟩
  obtain ⟨Bh, ch, bh, Hs, hBh, hch, hbh, hHs, hcpl⟩ := coupled_step r hr
  obtain ⟨Hp, hHp, hpin⟩ := pinned_patch r hr
  refine ⟨CT, cT, δ₀, Ce, ce, Bh, ch, bh, max Hc (max He (max Hs Hp)), hCT, hcT, hδ₀, hCe,
    hce, hBh, hch, hHc.trans (le_max_left _ _), fun s hs D hH hD E hE j hbj => ?_⟩
  have hHc' : Hc ≤ s.H := (le_max_left _ _).trans hH
  have hHe' : He ≤ s.H := (le_max_left _ _).trans ((le_max_right _ _).trans hH)
  have hHs' : Hs ≤ s.H :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hH))
  have hHp' : Hp ≤ s.H :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hH))
  have hg : (s.grid hs true j).Legal := (CalResidualAgreement.stageFacts hr hD j).legal
  have hL : 10 ≤ (s.grid hs true j).L := by
    change 10 ≤ s.L
    rw [show s.L = r.L from hD.2.1]
    exact hr.2.1
  have hb0 : 0 ≤ D.b j.val := by linarith
  refine ⟨hg, hL, fun m ε hm hε hδ => ⟨fun V hV h3 => ?_, fun V hV y x hx l G N hG hN hGb hGl =>
    hpin s hs D hHp' hD j V hV Ce ce hCe.le hb0 (hext s hs D hHe' hD j V hV) hg hL y x hx m
      hm l G N hG hN hGb hGl⟩⟩
  refine ⟨hcpl s hs D hHs' hD E hE j hbj V hV, ?_⟩
  obtain ⟨hT1, -, hT2⟩ := hconc s hs D hHc' hD j V ε hε hδ h3
  exact ⟨_, fun b => hT1 b.1 b.2, hT2⟩

/-- The errors of one level, apart from the locality of the true test, at the scales
`ε = b^(-1/4)`. -/
theorem error_sum {b bj M CT cT Bh ch Ce ce B : ℝ} {m : ℕ} (hb : 0 < b) (hCT : 0 ≤ CT)
    (hcT : 0 ≤ cT) (hBh : 0 ≤ Bh) (hch : 0 ≤ ch) (hCe : 0 ≤ Ce) (hB : 0 ≤ B)
    (hlo : b/2 ≤ bj) (hhi : bj ≤ 2*b)
    (hundo : (2*(m : ℝ)+1)^2 * Real.exp (-ch*(b/2)) ≤ b^(-M))
    (htail : (2*(m : ℝ)+1)^2 * Real.exp (-cT*(Real.sqrt b/2)) ≤ b^(-M))
    (hpinb : b * (2*(m : ℝ)+1)^2 * Real.exp (-ce*((m/5 : ℕ) : ℝ)) ≤ Real.exp ce * b^(-M)) :
    2*B*(Ce*bj*(2*(m : ℝ)+1)^2*Real.exp (-ce*((m/5 : ℕ) : ℝ))) +
      2*B*((2*(m : ℝ)+1)^2 * (Bh * Real.exp (-ch * bj) +
        CT * Real.exp (-cT * bj * (b^(-(1/4 : ℝ)))^2))) ≤
      (4*B*Ce*Real.exp ce + 2*B*(Bh+CT))*b^(-M) := by
  set A := (2*(m : ℝ)+1)^2 with hA
  set p := Real.exp (-ce*((m/5 : ℕ) : ℝ))
  have hA0 : 0 ≤ A := by positivity
  have hp0 : 0 ≤ p := Real.exp_nonneg _
  have h1 : Ce*bj*A*p ≤ 2*Ce*(Real.exp ce * b^(-M)) := by
    have h2 : Ce*bj*A*p ≤ 2*Ce*(b*A*p) := by
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhi hCe)
        (mul_nonneg hA0 hp0)
      linear_combination h3
    exact h2.trans (mul_le_mul_of_nonneg_left hpinb (by positivity))
  have h4 : A * (Bh * Real.exp (-ch * bj)) ≤ Bh*b^(-M) := by
    have h5 : Real.exp (-ch * bj) ≤ Real.exp (-ch*(b/2)) := by
      rw [Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left hlo hch]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h5 hA0).trans hundo) hBh
  have h6 : A * (CT * Real.exp (-cT * bj * (b^(-(1/4 : ℝ)))^2)) ≤ CT*b^(-M) := by
    have h7 : b/2 * (b^(-(1/4 : ℝ)))^2 = Real.sqrt b/2 := by
      have h8 : (b^(-(1/4 : ℝ)))^2 = b^(-(1/2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
        norm_num
      have h9 : b * b^(-(1/2 : ℝ)) = Real.sqrt b := by
        rw [Real.sqrt_eq_rpow]
        conv_lhs => arg 1; rw [← Real.rpow_one b]
        rw [← Real.rpow_add hb]
        norm_num
      rw [h8, ← h9]
      ring
    have h10 : Real.exp (-cT * bj * (b^(-(1/4 : ℝ)))^2) ≤
        Real.exp (-cT*(Real.sqrt b/2)) := by
      rw [Real.exp_le_exp, ← h7]
      have := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hlo (sq_nonneg (b^(-(1/4 : ℝ))))) hcT
      linarith
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h10 hA0).trans htail) hCT
  have h11 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*B by positivity)
  have h12 := mul_le_mul_of_nonneg_left (add_le_add h4 h6) (show 0 ≤ 2*B by positivity)
  rw [← mul_add] at h12
  linear_combination h11 + h12

end SigmaModel.CalCancelLocalisation
