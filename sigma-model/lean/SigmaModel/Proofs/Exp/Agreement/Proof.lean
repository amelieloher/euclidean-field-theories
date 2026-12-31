module

public import SigmaModel.Proofs.Exp.Agreement.Cover
public import SigmaModel.Statements.Exp.Assembly
public import SigmaModel.Proofs.Exp.TorusGeometry.Proof

/-! OutputAgrees, paper L1049–L1055, L1752, L2112, L2137. -/

public section

namespace SigmaModel

open Bg.Polymer OutputAgreement

private theorem M'_pos {X : StepData} {Cl : StepClass} {n L : ℕ}
    {σ : ℕ → ℕ → ℝ} {a W Kc P H : ℝ} {k : ℕ}
    (hX : X.IsRegular Cl n L σ a W Kc P H k) (hn : 3 ≤ n)
    (hL : 1 ≤ L) (hH : 2 ≤ H) : 1 ≤ X.M' := by
  rw [hX.scaleM.2, stepM]
  have hg : 0 ≤ stiffGamma n L := by
    unfold stiffGamma
    have hnn : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hl : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hnn) hl) (by positivity)
  have hhk : 2 ≤ stepH n L H (k - 1) := by
    unfold stepH
    linarith [mul_nonneg hg (Nat.cast_nonneg (α := ℝ) (k - 1))]
  exact Nat.ceil_pos.mpr (pow_pos (Real.log_pos (by linarith)) _)

private theorem outputAgrees_of (hg : TorusSelectionGeometry.Stmt)
    (hi : TorusSelectionIntegral.Stmt) : OutputAgrees.Stmt := by
  classical
  intro n Cl hn hCl
  have h := Uniformly.and (by omega : 2 ≤ n) (hg n Cl hn hCl) (hi n Cl hn hCl)
    (by
      intro m m' K K' D _ _ _ hKK h 𝕜 _ G G' _ _ X r δ κ hX hR B w hB hf
      exact h 𝕜 G G' X r δ κ hX (hR.mono hKK) B w (hB.mono hKK) hf)
    (by
      intro m m' K K' D _ _ _ hKK h 𝕜 _ G G' _ _ X r δ κ hX hR B w hB hf
      exact h 𝕜 G G' X r δ κ hX (hR.mono hKK) B w (hB.mono hKK) hf)
  obtain ⟨m, L₀, P₀, h⟩ := h
  refine ⟨m, max L₀ 1, P₀, fun L hL σ a => ?_⟩
  obtain ⟨W₀, hW₀, h⟩ := h L ((le_max_left _ _).trans hL) σ a
  refine ⟨W₀, hW₀, fun W hW => ?_⟩
  obtain ⟨K₀, hK₀, h⟩ := h W hW
  refine ⟨K₀, hK₀, fun Kc hKc => ?_⟩
  obtain ⟨K, hK, h⟩ := h Kc hKc
  refine ⟨max K 3, hK.trans (le_max_left _ _), fun P hP => ?_⟩
  obtain ⟨H₀, h⟩ := h P hP
  refine ⟨max H₀ 2, fun H hH k hk A hA 𝕜 _ G G' _ _ X r δ κ hX hR B w hB hf => ?_⟩
  obtain ⟨hG, hI⟩ := h H ((le_max_left _ _).trans hH) k hk A hA
  have hreg := hR.mono (le_max_left K 3)
  have hbulk := hB.mono (le_max_left K 3)
  obtain ⟨hforward, hbackward⟩ := hG 𝕜 G G' X r δ κ hX hreg B w hbulk hf
  have hintegral := hI 𝕜 G G' X r δ κ hX hreg B w hbulk hf
  have hM : (1 : ℝ) ≤ X.M' := by
    rw [show X.M' = A.M' from congrArg StepData.M' hX]
    exact_mod_cast M'_pos hA hn ((le_max_right _ _).trans hL) ((le_max_right _ _).trans hH)
  have h3 : X.T'.Long 3 := hR.long.mono (by
    have hh := mul_le_mul (le_max_right K (3 : ℝ)) hM (by norm_num) (by positivity)
    linarith)
  have hlong : X.T'.Long (max w 3) :=
    fun z hz hp => max_le (hf.long z hz hp) (h3 z hz hp)
  have hdata : B.toStepData = A := hf.data.trans hX
  have hg : B.g.IsLawful := by
    rw [show B.g = A.g from congrArg StepData.g hdata]
    obtain ⟨_, _, _, _, h⟩ := hA.kernels
    exact h.1.grid.lawful
  have hc : X.T.IsCoarse B.g X.T' := by
    rw [show B.g = X.g from congrArg StepData.g hf.data]
    exact hR.coarse
  have hu : X.u' = B.u' := (congrArg StepData.u' hf.data).symm
  have lift (Q : Finset Lattice) (hQ : IsSmallSet w Q) : LocalLift X B Q := by
    have hs : ∀ R : Finset Lattice, R ⊆ Q → IsSmallSet w R := by
      obtain ⟨c, hp⟩ := hQ
      exact fun R hR => ⟨c, fun x hx => hp x (hR hx)⟩
    refine ⟨hf.plane, ⟨max w 3, by linarith [le_max_right w (3 : ℝ)], hlong, ?_⟩,
      hg, hc, hu, ?_, ?_, ?_⟩
    · obtain ⟨c, hp⟩ := hQ
      exact ⟨c, fun x hx => (hp x hx).trans (le_max_left _ _)⟩
    · intro C
      exact hforward C.val (hs _ C.property.2) C.property.1
    · intro R hRQ C hC hS
      exact hbackward R C (hs _ hRQ) hC hS
    · intro C V
      exact hintegral C.val (hs _ C.property.2) C.property.1 V
  constructor
  · intro Q E hQ hE V
    have h := lift Q hQ
    rw [← hf.plane.2] at hE
    exact ⟨fun o ho => h.smoothOut (Finset.Subset.refl _) hE ho V, h.coverOut E hE V⟩
  · intro Q E hQ hE V
    have h := lift Q hQ
    rw [← hf.plane.2] at hE
    exact ⟨fun o ho => h.lowOut (Finset.Subset.refl _) hE ho V, h.coverOut E hE V⟩

/-- The two background outputs and the signed cover agree on each small lifted key. -/
theorem OutputAgrees.proof_of (hi : TorusSelectionIntegral.Stmt) : OutputAgrees.Stmt :=
  outputAgrees_of TorusSelectionGeometry.proof hi

end SigmaModel
