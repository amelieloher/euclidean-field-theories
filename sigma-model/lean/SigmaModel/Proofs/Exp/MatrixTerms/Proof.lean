module

public import SigmaModel.Statements.Exp.Terms
public import SigmaModel.Statements.Exp.Scales
import SigmaModel.Proofs.Exp.MatrixTerms.KindBound
import SigmaModel.Proofs.Exp.MatrixTerms.ScaleBounds
import SigmaModel.Proofs.Exp.WindowDomain.Closed.RestrictedWindowDomain
import SigmaModel.Proofs.Exp.CentreRows.Proof
import SigmaModel.Proofs.Exp.Precision.Precision
import SigmaModel.Proofs.Obs.TorusStep.SiteDist
import SigmaModel.Proofs.Obs.Energy.BlockSites
import SigmaModel.Proofs.Exp.SquareNormal.Jets

/-!
# MatrixTerms (L1598–L1614, L1621–L1634)

The geometry and finite-word bounds give the common site envelope.
The small-scale inequalities are used only after the block scale and the
chart constants have been selected.
-/

public section

namespace SigmaModel

open ExpMatrixTerms
open scoped Matrix

/-- The ordinary trace and tangent terms have orders two, four, and at least six. -/
theorem MatrixTerms.proof_of (hScale : LargeStep.Stmt) : MatrixTerms.Stmt := by
  classical
  intro n Cl t hn hCl ht
  obtain ⟨_, Lp, Pp, hp⟩ := PrecisionAt.proof n Cl hn hCl
  obtain ⟨_, Lw, Pw, hw⟩ := RestrictedWindowDomain.proof n Cl hn hCl
  obtain ⟨m, Lc, Pc, hm⟩ := CentreBounds.proof n Cl hn hCl
  obtain ⟨Ps, hs⟩ := hScale n (m + 6) Cl hn
  obtain ⟨D, hD, hd⟩ := TorusSiteDist.proof
  refine ⟨2 + 3 * (2 * m + 12), max 2 (max Lp (max Lw Lc)),
    max Ps (max Pp (max Pw Pc)), fun L hL σ a => ?_⟩
  obtain ⟨Wp, hWp, hp⟩ := hp L (by omega) σ a
  obtain ⟨Ww, _, hw⟩ := hw L (by omega) σ a
  obtain ⟨Wc, _, hm⟩ := hm L (by omega) σ a
  refine ⟨max Wp (max Ww Wc), hWp.trans (le_max_left _ _), fun W hW => ?_⟩
  simp only [max_le_iff] at hW
  obtain ⟨Kp0, hKp0, hp⟩ := hp W hW.1
  obtain ⟨Kw0, _, hw⟩ := hw W hW.2.1
  obtain ⟨Kc0, _, hm⟩ := hm W hW.2.2
  refine ⟨max Kp0 (max Kw0 Kc0), hKp0.trans (le_max_left _ _), fun Kc hKc => ?_⟩
  simp only [max_le_iff] at hKc
  obtain ⟨_, _, hp⟩ := hp Kc hKc.1
  obtain ⟨K, hK, hw⟩ := hw Kc hKc.2.1
  obtain ⟨Km, hKm, hm⟩ := hm Kc hKc.2.2
  let Q : ℝ := max 2 (max (3 * Kc) Km)
  have hQ : 2 ≤ Q := le_max_left _ _
  have hQKc : 3 * Kc ≤ Q := (le_max_left _ _).trans (le_max_right _ _)
  have hQKm : Km ≤ Q := (le_max_right _ _).trans (le_max_right _ _)
  have hKc₀ : 0 ≤ Kc := by linarith [hKc.1]
  have hQ₀ : 0 ≤ Q := by linarith
  let Cr := ratioConstant n D t K Q
  have hCr : 1 ≤ Cr := ratioConstant_ge n hD.le (by linarith)
  let Bcard : ℝ := max (ObsEnergy.blockBox L).card (ObsEnergy.blockBox (5 * L)).card
  have hBcard : 0 ≤ Bcard := le_max_of_le_left (Nat.cast_nonneg _)
  let Kfinal := max K (max Km (1 +
    tailBudgetConstant * (loadFactor t * D * 101 ^ 2 * Bcard) * Cr ^ 3))
  have hKfinal : 1 ≤ Kfinal := hK.trans (le_max_left _ _)
  have hfinal : tailBudgetConstant * (loadFactor t * D * 101 ^ 2 * Bcard) * Cr ^ 3 ≤ Kfinal :=
    (le_add_of_nonneg_left zero_le_one).trans ((le_max_right _ _).trans (le_max_right _ _))
  let Hcontrol := 1 + 500 * (L : ℝ) + 4 * Cr + 1024 * K
  have hHcontrol : 1 ≤ Hcontrol := by dsimp [Hcontrol]; linarith [Nat.cast_nonneg (α := ℝ) L]
  have hHC : 4 * Cr ≤ Hcontrol := by dsimp [Hcontrol]; linarith [Nat.cast_nonneg (α := ℝ) L]
  have hHK : 1024 * K ≤ Hcontrol := by dsimp [Hcontrol]; linarith [Nat.cast_nonneg (α := ℝ) L]
  refine ⟨Kfinal, hKfinal, fun P hP => ?_⟩
  simp only [max_le_iff] at hP
  obtain ⟨Hp, hp⟩ := hp P hP.2.1
  obtain ⟨Hw, hw⟩ := hw P hP.2.2.1
  obtain ⟨Hm, hm⟩ := hm P hP.2.2.2
  obtain ⟨Hs, hs⟩ := hs P hP.1 L (by omega) Hcontrol hHcontrol
  refine ⟨max Hs (max Hp (max Hw Hm)), fun H hH k hk X₀ hX₀ => ?_⟩
  simp only [max_le_iff] at hH
  have hp := hp H hH.2.1 k hk X₀ hX₀
  have hw := hw H hH.2.2.1 k hk X₀ hX₀
  have hm := hm H hH.2.2.2 k hk X₀ hX₀
  have hs := hs H hH.1 σ a W Kc k hk X₀ hX₀
  obtain ⟨_, _, _, _, hO, _⟩ := hX₀.kernels
  have hg := hO.grid.lawful
  have hside : X₀.g.side ≤ 5 * L := by rcases hX₀.side with h | h <;> omega
  have hM : 100 * (X₀.g.side : ℝ) ≤ X₀.M := by
    have hside' : (X₀.g.side : ℝ) ≤ 5 * (L : ℝ) := by exact_mod_cast hside
    have hH' : 500 * (L : ℝ) ≤ Hcontrol := by dsimp [Hcontrol]; linarith
    linarith [hs.range.1]
  have hblock : (X₀.g.block.card : ℝ) ≤ Bcard := by
    have hb := ObsEnergy.block_card_le hg
    rw [Fintype.card_coe] at hb
    rcases hX₀.side with h | h
    · rw [h] at hb
      exact (Nat.cast_le.mpr hb).trans (le_max_left _ _)
    · rw [h] at hb
      exact (Nat.cast_le.mpr hb).trans (le_max_right _ _)
  intro 𝕜 _ G G' _ _ X r δ κ hX hReg
  subst X₀
  have hRegK : X.IsRegular r K δ κ true :=
    ⟨hReg.coarse, fun z hz hproj =>
      (mul_le_mul_of_nonneg_right (le_max_left K _) (Nat.cast_nonneg _)).trans
        (hReg.long z hz hproj),
      hReg.order, hReg.smooth, hReg.cover, hReg.small, hReg.small'⟩
  have hRegm : X.IsRegular r Km δ κ true :=
    ⟨hReg.coarse, fun z hz hproj =>
      (mul_le_mul_of_nonneg_right ((le_max_left Km _).trans (le_max_right K _))
        (Nat.cast_nonneg _)).trans (hReg.long z hz hproj),
      hReg.order, hReg.smooth, hReg.cover, hReg.small, hReg.small'⟩
  have hdist := hd G X.T
  have hdist' := hd G' X.T'
  have hArange := (hp G G' X.T X.T' hReg.coarse).range
  have hAw (s : StepState n G G') (R : Finset G') :
      Bg.KernelBound (fun x y : X.freeIn s R => X.T.dist x y) K⁻¹ (X.walkA s R) K K := by
    obtain ⟨_, _, _, _, hA, _⟩ := hw 𝕜 G G' X r δ κ rfl hRegK s R
    exact hA
  have hCw (s : StepState n G G') (R : Finset G') :
      Bg.KernelBound (fun x y : X.freeIn s R => X.T.dist x y) K⁻¹ (X.walkC s R) K K := by
    obtain ⟨_, _, _, _, _, hW⟩ := hw 𝕜 G G' X r δ κ rfl hRegK s R
    obtain ⟨_, hC, _⟩ := hW 0 le_rfl
    have he : X.walkC s R = Matrix.of (fun x y : X.freeIn s R =>
        windowCov X.prec X.T.dist (X.free s.B s.m) X.range 0 x y) := by
      apply Matrix.ext
      intro i j
      rfl
    rw [he]
    simpa only [add_zero, div_one] using hC
  have hbig : 1 + (X.M : ℝ) ≤ X.big := by
    unfold StepData.big
    linarith [hs.one_le_p]
  let B := 32 * X.big * X.u
  let Z := Q * X.big ^ m * X.u
  let q := Cr * X.big ^ (2 * m + 12) * X.eps ^ 2
  obtain ⟨hq, hq', htr, htan, hsmall, hu₁⟩ :=
    scale_controls X m D t K Q Hcontrol hD.le hK hQ₀ hHcontrol hHC hHK hs
  have hu := hs.ratioU.1
  have hbig1 := hs.normal.big
  have hB₀ : 0 ≤ B := by dsimp [B]; positivity
  have hZ₀ : 0 ≤ Z := by dsimp [Z]; positivity
  have hM' : 0 < X.M' := by
    have : (1 : ℝ) ≤ X.M' := hHcontrol.trans hs.range.2
    exact_mod_cast this
  have hKcX : 0 ≤ X.Kc := by rw [hX₀.scaleK]; exact hKc₀
  have hQKcX : 3 * X.Kc ≤ Q := by rw [hX₀.scaleK]; exact hQKc
  let c := countPrefactor X D t
  have hc₀ : 0 ≤ c := by unfold c countPrefactor loadFactor; positivity
  have hdom (s : StepState n G G') (o : G') (P : Finset G') (j : Fin 3)
      (hB : X.supp (.term (.mat j) o P 0) ⊆ s.B)
      (hgood : X.IsGood s (X.supp (.term (.mat j) o P 0)))
      (hsm : X.IsSmall s (wide X.g X.T' X.M 10 (insert o P))) :
      LinkDomain X s P K B Z := by
    apply linkDomain_of_bounds X s hK hQ hQKcX hKcX hg hReg.coarse hdist hM hs.ratioU.1
      hs.ratioU.2.1 hs.ratioU.2.2 hu₁ hbig hArange o P j (hAw s P) (hCw s P) _ hB hgood hsm
    intro Y hY hgoodY x hx hparent
    have hm' := (hm 𝕜 G G' X r δ κ rfl hRegm s Y hY hgoodY).1 x hx hparent
    exact SquareNormal.jet_mono hm'
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hQKm (pow_nonneg (by linarith) _)) hs.ratioU.1.le)
  intro j
  have hsite (j : Fin 3) (l : ℕ) : SiteLe X.T' X.M' t
      (fun p : G' × Finset G' => X.supp (.term (.mat j) p.1 p.2 0))
      (fun p => degreeEnvelope X K B Z l p.1 p.2)
      (12 * c * ((l : ℝ) + 2) ^ 2 * q ^ (l + 1)) :=
    fun y Y hY => degree_site_geometric X hD.le (by linarith) hB₀ hZ₀ hq hdist hdist'
      hg hReg.coarse hM hM' hs.ratioM.2 hs.ratioM.1 hbig l j y t ht htr htan Y hY
  obtain ⟨w, hw', hsite'⟩ := ordinary_kind_le X hReg.order (by linarith : 0 ≤ K)
    hB₀ hZ₀ hc₀ hq hq' ht hg hReg.coarse hdist.nonneg hM hM' hs.ratioM.2 hsmall hAw hCw hdom hsite j
  refine ⟨w, hw', fun y Y hy => (hsite' y Y hy).trans ?_⟩
  exact absorb_envelope X m D t K Q Kfinal Bcard hD.le (by linarith)
    hs.normal.big (by unfold StepData.eps; positivity) hblock hfinal j

end SigmaModel
