module

public import YMFlow.M1.Proofs.LocalFn.Final
import YMFlow.Lib.Laplace.Laplace01
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Misc.Misc19
import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.SUChart.SUChart09
import YMFlow.Lib.Taylor.PJ2

/-!
# LocalFn, helper: the constants of Statement 8.8 and the proof at one level
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.LocalFn

open YMFlow MeasureTheory

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem core (hMom : _root_.YMFlow.Facts.Gauss.MomentStmt) (hLow : _root_.YMFlow.Lowest.Stmt N)
    (hSU : _root_.YMFlow.Facts.SU.Stmt N) (hL : _root_.YMFlow.Legendre.Stmt)
    (hKm : _root_.YMFlow.Km.Stmt N ε K) (hLap : _root_.YMFlow.Facts.LaplacianStmt)
    (hCov : _root_.YMFlow.Covariance.Stmt N ε K) (hBmom : _root_.YMFlow.Bmoments.Stmt N ε K)
    (hBack : _root_.YMFlow.Backstep.Stmt N ε K) : _root_.YMFlow.LocalFn.Stmt N ε K := by
  intro cstar hcs βbar1 hLev G X k hk hD hCk hGI hG1 hder
  have hN2 := K.two_le_N
  have hk4 : k ≤ 4 := by omega
  obtain ⟨-, -, -, -, -, ⟨c₁, hc⟩, -⟩ := hSU hN2
  obtain ⟨X₀, hX₀⟩ := Lib.SUChart.lie_unit hN2
  obtain ⟨a0⟩ := Lib.Misc.exists_idx hN2
  obtain ⟨cs0, cs1⟩ := hcs.mem_Ioc
  obtain ⟨c, A₀, C₀, Cp, hc0, hA₀, hB⟩ := hBmom c₁ hc
  obtain ⟨c', c'', hc'0, hc''0, hS, ⟨ν', Cm, hν', hMS⟩, hcseq⟩ := id hcs
  obtain ⟨CB, hCB, hB'⟩ := hBack c₁ hc ν' (1 / 24) hν' (by norm_num) (by norm_num)
  obtain ⟨Cq, hCq, hY⟩ := Lib.SUChart.goodSym_transInv hL hKm hLap
  obtain ⟨-, hv⟩ := hLow X G hD hCk hGI
  have hv' := hv k (by omega) hder
  obtain ⟨C1, B1, hC1, hB1, h1⟩ := piece1 (by omega) hc hk hk4 hD hCk hGI hG1 hder hX₀ hc0
    (abs_nonneg C₀)
  obtain ⟨C4, hC4, h4⟩ := Lib.Taylor.step4_form hMom hCov hCq hY hLap.2.2.1 hc'0 hS hX₀ a0 X hk
    (derivForm G X k) hv' (fun es h => (@Lib.Laplace.derivForm_vanish _ G X k es h))
  obtain ⟨Ca3, hCa3, h3⟩ := asym3 K.ε_pos cs0
  obtain ⟨Ca4, hCa4, h4a⟩ := asym4 cs0 36 le_rfl
  obtain ⟨Ca, hCa, h4b⟩ := asym4 cs0 0 (by norm_num)
  have hcs' : cstar ≤ c' := by rw [hcseq]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hcs'' : cstar ≤ c'' := by rw [hcseq]; exact (min_le_right _ _).trans (min_le_right _ _)
  set P0 := polyK G X k hk4 hCk with hP0
  set cP : ℝ := (1 + (P0.wnorm 1).toReal)⁻¹ with hcP
  have hcP0 : 0 < cP := cP_pos P0
  have hP1 : (polySc cP P0).wnorm 1 ≤ 1 := sc_wnorm_one hk4 hCk
  have hPv : (polySc cP P0).VanishesOnGrad := sc_vanishes _ (polyK_vanishes hv')
  refine ⟨max βbar1 (max (max A₀ CB) B1 / ε),
    C1 + cP⁻¹ * ((2 * |Cm| + 1) * CB * Ca3 + |Cm| * |Cp 4| * Ca4) +
      ((k.factorial : ℝ)⁻¹) * (C4 * Ca), fun β hβ L hL F hF hM => ?_⟩
  have hβ1 : βbar1 ≤ β := (le_max_left _ _).trans hβ
  have hβ2 : max (max A₀ CB) B1 / ε ≤ β := (le_max_right _ _).trans hβ
  obtain ⟨-, -, -, -, -, -, -, hLv⟩ := hLev.2 β hβ1
  obtain ⟨hdef, hbeta, -, -⟩ := hLv L hL F hF
  obtain ⟨hεb, hbβ⟩ := hbeta (K.levelM β) (by omega)
  have hthr : max (max A₀ CB) B1 ≤ F.βs (K.levelM β) := by
    calc max (max A₀ CB) B1 = ε * (max (max A₀ CB) B1 / ε) := by field_simp [K.ε_pos.ne']
      _ ≤ ε * β := mul_le_mul_of_nonneg_left hβ2 K.ε_pos.le
      _ ≤ _ := hεb
  have hA : A₀ ≤ F.βs (K.levelM β) := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hthr
  have hCBb : CB ≤ F.βs (K.levelM β) := (le_max_right _ _ |>.trans (le_max_left _ _)).trans hthr
  have hB1b : B1 ≤ F.βs (K.levelM β) := (le_max_right _ _).trans hthr
  have hb1 : 1 ≤ F.βs (K.levelM β) := hB1.trans hB1b
  have hbm : ∀ m', K.levelM β ≤ m' → m' ≤ K.levelM β + levelIstar cstar β → ∀ hm : F.Def m',
      _ := fun m' h1 h2 hm => hB cstar cs0 cs1 βbar1 hLev X₀ hX₀ β hβ1 L hL F hF m' h1 h2 hm hA
  have hM0 := hbm (K.levelM β) le_rfl (by omega) hM
  haveI := Lib.Misc.isProbabilityMeasure_law F _ hM
  have hs1 := h1 (F.side (K.levelM β)) (F.βs (K.levelM β)) (Backstep.radiusY F β) (F.law _ hM) hB1b
    (Nat.le_ceil _) hM0.1 (fun U e => (hM0.2.1 U e).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))) hM0.2.2.2.1
  obtain ⟨qc, hqc, h2⟩ := piece2 F β c₁ X₀ (K.levelM β) (levelIstar cstar β) hdef hν' hc''0 hCB
    (by linarith) (polySc cP P0) hP1 hPv hMS
    (fun m' h1 h2 hm => ⟨(hbm m' h1 h2 hm).1, (hbm m' h1 h2 hm).2.1,
      (hbm m' h1 h2 hm).2.2.2.2.1 4 (by norm_num)⟩)
    (fun m' h1 h2 hm1 P hP hv => hB' cstar hcs βbar1 hLev X₀ hX₀ β hβ1 L hL F hF hCBb m' h1 h2
      hm1 P hP hv)
  have h0 : 0 ≤ cstar⁻¹ * Real.log β :=
    mul_nonneg (inv_nonneg.2 cs0.le) (Real.log_nonneg (hb1.trans hbβ))
  have hι1 : (levelIstar cstar β : ℝ) ≤ cstar⁻¹ * Real.log β + 1 := (Nat.ceil_lt_add_one h0).le
  have hι2 : cstar⁻¹ * Real.log β ≤ (levelIstar cstar β : ℝ) := Nat.le_ceil _
  have h3' := h3 _ β _ hb1 hbβ hεb hι1 (Nat.cast_nonneg _)
  have h4a' := h4a _ β _ hb1 hbβ hι2
  have h4b' : Real.exp (-(cstar * (levelIstar cstar β : ℝ))) ≤ Ca * F.βs (K.levelM β) ^ (-(1 / 3 : ℝ)) := by
    simpa using h4b _ β _ hb1 hbβ hι2
  exact level_glue F (K.levelM β) (levelIstar cstar β) hM G X k hk4 hCk hcP0
    (Bfield (F.βs (K.levelM β)) c₁ X₀ (Backstep.radiusY F β)) hcs' hcs'' hCB.le hC4 h3' h4a' h4b'
    hs1 hqc h2 (h4 _ _)

end YMFlow.M1.LocalFn
