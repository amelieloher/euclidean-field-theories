module

public import SigmaModel.Proofs.FieldLimit.ShortRefinement.Inputs
public import SigmaModel.Proofs.Drift.SetupExists.Closed.RegularSetupExists
public import SigmaModel.Proofs.Mob.Radial.TrialRadial
public import SigmaModel.Proofs.Mob.Closeness.Proof
public import SigmaModel.Proofs.Mob.Normalizer.Direction
public import SigmaModel.Proofs.Mob.Normalizer.Mollifier
public import SigmaModel.Proofs.Cost.TraceLow.Scales
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! FieldShortRefinement, L8114–L8119. Choose all regular-grid and radial
comparison data before the microscopic strength and the selected level. -/

public section

namespace SigmaModel.FieldShortRefinementAux

open MeasureTheory Filter
open scoped ENNReal Matrix.Norms.L2Operator

structure GridMoments (n L : ℕ) [NeZero L] (H β p Q M gap c : ℝ)
    (ρ : ℝ → ℝ) (S : ℕ → ℝ) (α : ℕ → ℝ) (Cm Cc Cr Cg : ℝ) : Prop where
  remaining : ∀ i ≤ gridTop n L H β, IsRemaining n β ((L : ℝ)^i) (S i)
  smooth : ∀ i ≤ gridTop n L H β, M ≤ S i →
    ContDiff ℝ (⊤ : ℕ∞) (mobDirection (n := n) (L := L) ρ c S i) ∧
    ∀ q : Config (MobOffset (L^i)) n, ‖mobDirection (L := L) ρ c S i (ambient q)‖ ≤ 1
  radial : ∀ (i j T : ℕ) [NeZero T], i ≤ j → M ≤ S j →
    MobRectWindow L (gridTop n L H β) j T T (S j) Q →
    gap * Real.log (S i) ≤ (j-i : ℕ) →
    1/2 ≤ α i ∧ ∀ a : Site T T,
      eLpNorm (fun q => mobAverage a (L^i) (L^(j-i)) (fun a' =>
        meanDir q (square a' (L^i)) -
          α i • mobMean (mobAmplitude n β (S i)) (square a' (L^i)) q))
        (ENNReal.ofReal p) (torusLaw β T T n) ≤ ENNReal.ofReal (Cr/(S i)^4)
  close : ∀ (i T : ℕ) [NeZero T], M ≤ S i →
    MobRectWindow L (gridTop n L H β) i T T (S i) Q →
    ∀ a : Site T T, eLpNorm (fun q =>
      mobDirection (L := L) ρ c S i (ambient (mobCellSpins a q)) -
        meanDir q (square a (L^i))) (ENNReal.ofReal p) (torusLaw β T T n) ≤
      ENNReal.ofReal (Cc/(S i)^4)
  mean : ∀ (i T : ℕ) [NeZero T], M ≤ S i →
    MobRectWindow L (gridTop n L H β) i T T (S i) Q →
    ∀ a : Site T T, eLpNorm (fun q =>
      mobMean (mobAmplitude n β (S i)) (square a (L^i)) q - meanDir q (square a (L^i)))
      (ENNReal.ofReal p) (torusLaw β T T n) ≤ ENNReal.ofReal (Cm/S i)
  gram : ∀ (i T : ℕ) [NeZero T], M ≤ S i →
    MobRectWindow L (gridTop n L H β) i T T (S i) Q →
    ∀ a : Site T T, eLpNorm (fun q =>
      mobGram (S i / β) (mobDirection (L := L) ρ c S i) (mobCellSpins a q) -
        mobProjection (mobRightDir a (L^i) q)) (ENNReal.ofReal p) (torusLaw β T T n) ≤
      ENNReal.ofReal (Cg*mobEpsilon (S i))

private theorem smooth_threshold (c : ℝ) (hc : 0 < c) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ b ≥ M, 1 < b ∧ 3*c*mobEpsilon b < 1/2 := by
  have he := (tendsto_rpow_neg_atTop (show 0 < (1/3 : ℝ) by norm_num)).eventually_lt_const
    (show 0 < 1 / (6*c) by positivity)
  obtain ⟨a, ha⟩ := eventually_atTop.mp he
  refine ⟨max 2 a, by linarith [le_max_left (2 : ℝ) a], fun b hb => ?_⟩
  have h := ha b ((le_max_right _ _).trans hb)
  have h' := (lt_div_iff₀ (show 0 < 6*c by positivity)).mp h
  exact ⟨by linarith [le_max_left (2 : ℝ) a], by unfold mobEpsilon; nlinarith⟩

/-- Synchronize the regular setup, mean, direction, Gram and radial constants. -/
theorem choose_grid_moments (hRadial : MobRadialReduction.Stmt)
    (hGram : MobDirectionGram.Stmt) {n : ℕ} (hn : 3 ≤ n) (Lmin : ℕ) :
    ∃ L : ℕ, Lmin ≤ L ∧ 4 ≤ L ∧ IsDyadic L ∧
      ∀ [NeZero L], ∃ (H gap c : ℝ) (ρ : ℝ → ℝ),
      2 ≤ H ∧ 0 < gap ∧ 0 < c ∧ IsMobMollifier ρ ∧
      ∀ p : ℝ, 2 ≤ p → ∃ Q M Cm Cc Cr Cg : ℝ,
        1 ≤ Q ∧ 1 ≤ M ∧ 0 ≤ Cm ∧ 0 ≤ Cc ∧ 0 ≤ Cr ∧ 0 ≤ Cg ∧
        ∀ β ≥ H, ∃ S α : ℕ → ℝ, GridMoments n L H β p Q M gap c ρ S α Cm Cc Cr Cg := by
  obtain ⟨φ, hφ⟩ := CostTraceLow.exists_bump
  obtain ⟨Ag,F,cg,cs,Cst,Ls,hcg,hcs,hCst,hLs,hsetup⟩ :=
    RegularSetupExists.proof n hn φ hφ
  obtain ⟨Lr,hLr,hrad⟩ := MobTrialRadial.proof_of hRadial n hn φ hφ Ag F cg cs Cst
    hcg hcs hCst
  obtain ⟨Lc,hLc,hclose⟩ := MobDirectionCloseness.proof_of (MobRadial.proof_of hRadial)
    n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lg,hLg,hgram⟩ := hGram n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lm,hLm,hmean⟩ := MobMeanCloseness.proof n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  let N := Ls+Lr+Lc+Lg+Lm+Lmin+4
  let L := 2^N
  have hL : N ≤ L := Nat.lt_two_pow_self.le
  have hL₄ : 4 ≤ L := by dsimp [N] at hL; omega
  have hL₂ : 2 ≤ L := by omega
  have hdy : IsDyadic L := ⟨N, rfl⟩
  refine ⟨L, by dsimp [N] at hL; omega, hL₄, hdy, ?_⟩
  intro _
  obtain ⟨K,A,σ,κ,C₀,O,ε,hA,hRules,P,hP,hsetup⟩ :=
    hsetup L (by dsimp [N] at hL; omega) hdy
  obtain ⟨D,_,hsetup⟩ := hsetup P le_rfl
  obtain ⟨Hs,M₀,hHs,hM₀,hsetup⟩ := hsetup D le_rfl
  obtain ⟨Hr,hHr,hrad⟩ := hrad L (by dsimp [N] at hL; omega) hdy K A σ
    (by linarith only [hA]) hRules κ C₀ O ε P D M₀ hP hM₀
  obtain ⟨Hc,hHc,hclose⟩ := hclose L (by dsimp [N] at hL; omega) hdy K A σ
    (by linarith only [hA]) hRules κ C₀ O ε P D M₀ hP hM₀
  obtain ⟨Hg,hHg,hgram⟩ := hgram L (by dsimp [N] at hL; omega) hdy K A σ
    (by linarith only [hA]) hRules κ C₀ O ε P D M₀ hP hM₀
  obtain ⟨Hm,hHm,hmean⟩ := hmean L (by dsimp [N] at hL; omega) hdy K A σ
    (by linarith only [hA]) hRules κ C₀ O ε P D M₀ hP hM₀
  let H := Hs+Hr+Hc+Hg+Hm
  have hH : 2 ≤ H := by dsimp [H]; linarith only [hHs,hHr,hHc,hHg,hHm]
  have hsetup := hsetup H (by dsimp [H]; linarith only [hHs,hHr,hHc,hHg,hHm])
  obtain ⟨gap,hgap,α,_,Ca,hCa,hrad⟩ :=
    hrad H (by dsimp [H]; linarith only [hHs,hHr,hHc,hHg,hHm])
  obtain ⟨cc,hcc,hclose⟩ :=
    hclose H (by dsimp [H]; linarith only [hHs,hHr,hHc,hHg,hHm])
  obtain ⟨cd,hcd,hgram⟩ :=
    hgram H (by dsimp [H]; linarith only [hHs,hHr,hHc,hHg,hHm])
  let c := cc+cd
  have hc : 0 < c := by dsimp [c]; linarith only [hcc,hcd]
  obtain ⟨ρ,hρ⟩ := MobNormalizer.exists_mollifier
  have hclose := hclose c (by dsimp [c]; linarith only [hcc,hcd]) ρ hρ
  have hgram := hgram c (by dsimp [c]; linarith only [hcc,hcd]) ρ hρ
  have hmean := hmean H (by dsimp [H]; linarith only [hHs,hHr,hHc,hHg,hHm])
  obtain ⟨Mc,hMc,hsm⟩ := smooth_threshold c hc
  refine ⟨H,gap,c,ρ,hH,hgap,hc,hρ,?_⟩
  intro p hp
  obtain ⟨Cr,Pr,hCr,hPr,hrad⟩ := hrad p hp
  obtain ⟨Cc,Pc,hCc,hPc,hclose⟩ := hclose p 4 hp (by norm_num)
  obtain ⟨Cg,Pg,hCg,hPg,hgram⟩ := hgram p hp
  obtain ⟨Cm,Pm,hCm,hPm,hmean⟩ := hmean p hp
  let Q := 1+Pr+Pc+Pg+Pm
  have hQ : 1 ≤ Q := by dsimp [Q]; linarith only [hPr,hPc,hPg,hPm]
  obtain ⟨Br,hBr,hrad⟩ := hrad Q (by dsimp [Q]; linarith only [hPr,hPc,hPg,hPm])
  obtain ⟨Bc,hBc,hclose⟩ := hclose Q (by dsimp [Q]; linarith only [hPr,hPc,hPg,hPm])
  obtain ⟨Bg,hBg,hgram⟩ := hgram Q (by dsimp [Q]; linarith only [hPr,hPc,hPg,hPm])
  obtain ⟨Bm,hBm,hmean⟩ := hmean Q (by dsimp [Q]; linarith only [hPr,hPc,hPg,hPm])
  let M := Mc+Br+Bc+Bg+Bm+2*Ca
  have hM : 1 ≤ M := by dsimp [M]; linarith only [hMc,hBr,hBc,hBg,hBm,hCa]
  refine ⟨Q,M,Cm,Cc,Cr,Cg,hQ,hM,hCm,hCc,hCr,hCg,?_⟩
  intro β hβ
  obtain ⟨b,S,Y,hset⟩ := hsetup β hβ
  have hS (i : ℕ) (hi : i ≤ gridTop n L H β) :
      IsRemaining n β ((L : ℝ)^i) (S i) := (hset.strength i hi).2.1
  refine ⟨S, α β, ⟨hS, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi hMi
    have h := MobDirectionSmooth.proof n L hL₂ ρ hρ c hc S i (fun l hl =>
      hsm _ (by
        have ha := SpinPredictionBounds.remaining_anti hn hL₂ (hS l (hl.trans hi)) (hS i hi) hl
        dsimp [M] at hMi
        linarith only [ha,hMi,hBr,hBc,hBg,hBm,hCa]))
    exact ⟨h.1, fun q => (h.2 q).1⟩
  · intro i j T _ hij hMj hw hgap'
    obtain ⟨hαclose,hrad'⟩ := hrad β b S Y hset T j i hij
      (by dsimp [M] at hMj; linarith only [hMj,hMc,hBc,hBg,hBm,hCa]) hw (Or.inr hgap')
    have hanti := SpinPredictionBounds.remaining_anti hn hL₂ (hS i (hij.trans hw.1))
      (hS j hw.1) hij
    have hSi : 0 < S i := by linarith only [hanti,hMj,hM]
    have h := hαclose.trans (show Ca / S i ≤ 1/2 by
      apply (div_le_iff₀ hSi).mpr
      dsimp [M] at hMj
      linarith only [hanti,hMj,hMc,hBr,hBc,hBg,hBm,hCa])
    exact ⟨by linarith only [(abs_le.mp h).1], hrad'⟩
  · intro i T _ hMi hw a
    have h := hclose β b S Y hset i (by
      dsimp [M] at hMi; linarith only [hMi,hMc,hBr,hBg,hBm,hCa]) T T hw a
    rwa [Real.rpow_neg (by linarith only [hMi,hM] : 0 ≤ S i), Real.rpow_ofNat,
      ← div_eq_mul_inv] at h
  · intro i T _ hMi hw a
    exact (hmean β b S Y hset i (by
      dsimp [M] at hMi; linarith only [hMi,hMc,hBr,hBc,hBg,hCa]) T T hw a).1
  · intro i T _ hMi hw a
    exact hgram β b S Y hset i (by
      dsimp [M] at hMi; linarith only [hMi,hMc,hBr,hBc,hBm,hCa]) T T hw a

end SigmaModel.FieldShortRefinementAux
