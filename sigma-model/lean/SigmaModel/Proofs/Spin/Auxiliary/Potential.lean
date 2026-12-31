module

public import SigmaModel.Statements.Spin.Divergence
import SigmaModel.Proofs.Spin.Auxiliary.PotentialSectors
import SigmaModel.Proofs.Spin.Auxiliary.PotentialScales

/-! `SpinAuxPotentialBound.Stmt`, L3297–L3301 and L3322–L3328. -/

public section

open scoped RealInnerProductSpace Matrix

namespace SigmaModel.SpinAuxPotential

open LiftFlatScore LiftFlat

noncomputable section

private def outputConstant {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    (e : Sph n) (w : (spinAux L r).Grp 1 × Fin n → ℝ) : ℝ :=
  (∑ _ : (spinAux L r).Grp 1, (-Real.log (LocDerivative.noiseScale D.b e) - D.b)) +
    (2 * D.σ ^ 20) ^ 2 / 2 * (∑ y, ‖outputClip e D.σ w y‖ ^ 2)

private theorem sector_eq {L r n : ℕ} [NeZero L] {A : ℕ → ℝ}
    (D : SpinAuxiliary L r n) (grid : StepGrid) (hgrid : grid.IsRegular A) (hn : 0 < n)
    (κ : Lattice → ℝ) (R : StepRules) (i : ℕ)
    (f : (spinActionPatch D.σ 0 → Amb n) → ℝ)
    (hQ : D.ops.avg = foldKernel ((spinAux L r).per 1).lift ((spinAux L r).per 0).proj grid.avg)
    (hH : D.ops.gram ((spinAux L r).per 0).step D.c₀ =
      fun x y => foldKernel ((spinAux L r).per 0).lift ((spinAux L r).per 0).proj
        (convKer κ) x y + kerMul (kerT D.ops.avg) D.ops.avg x y)
    (hact : D.action = spinActionFold ((spinAux L r).per 0)
      (fun x q => spinActionMain R i D.σ D.b κ x q + spinActionTranslate f x q))
    (hb : 0 < D.b) (hσ : 0 < D.σ) (hsmall : 2 * spinNoise D.b * D.σ ^ 20 ≤ 1 / 64)
    (e : Sph n) :
    (fun p : JointCoords (spinAux L r) n =>
      D.potential grid (D.outputAt e p.2) p.1 - outputConstant D e p.2) =
      sectorSum (spinAux L r) grid e D.b D.σ κ R i f := by
  funext p
  let X := spinAux L r
  let T := X.per 0
  let K := foldKernel T.lift T.proj (convKer κ)
  have hW := potential_identity hn D grid hgrid e K hQ hH hb hσ hsmall p.1 p.2
  change D.potential grid (D.outputAt e p.2) p.1 - outputConstant D e p.2 = _
  rw [hW, hact]
  simp only [sectorSum, outputConstant, spinActionMain, spinActionFold,
    localPolynomial, Finset.sum_add_distrib]
  dsimp only [K, T, X]
  abel

private theorem reduced_sector_bound {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    (grid : StepGrid) (e : Sph n) (W : JointCoords (spinAux L r) n → ℝ) (B : ℝ)
    (he : (fun p : JointCoords (spinAux L r) n =>
      D.potential grid (D.outputAt e p.2) p.1 - outputConstant D e p.2) = W)
    (h : ∀ p, JetAt 4 W p B) (p : JointCoords (spinAux L r) n) :
    JetAt 4 (D.reducedPotential grid e) p (2 * B) := by
  have hj := anchored_jet (fun p : JointCoords (spinAux L r) n =>
    D.potential grid (D.outputAt e p.2) p.1) (outputConstant D e) B
    (fun p => by rw [he]; exact h p) p
  exact hj

end

end SigmaModel.SpinAuxPotential

namespace SigmaModel

open SpinAuxPotential LiftFlatScore

/-- The clipped auxiliary potential and its four-jet are of order squared
noise, modulo the output-only term in L3324. -/
theorem SpinAuxPotentialBound.proof : SpinAuxPotentialBound.Stmt := by
  classical
  intro n hn φ _ A F c₀ c C hc _
  refine ⟨3, le_rfl, ?_⟩
  intro L _ _ σpoly C_L hCL a K₁ h ha hK₁
  let grid := ordinaryGrid φ L
  by_cases hgrid : grid.IsRegular A
  · obtain ⟨M, hM, hcard⟩ := site_card_bound a L ha
    obtain ⟨B, b₀, d, hB, hb₀, hsector⟩ :=
      sector_jets n grid A F hgrid σpoly C_L K₁ M h hCL hK₁ hM
    refine ⟨2 * B, b₀, d, by positivity, hb₀, ?_⟩
    intro b σ hb hσ₁ hσ₂ r g X O κ C₀ ε ε' hO R i hcoef f hf hword U D e w _ z m hm
    have hb₁ : 1 ≤ b := hb₀.le.trans hb
    have hbpos : 0 < b := zero_lt_one.trans_le hb₁
    obtain ⟨hτ, hσ, hS⟩ := hsector b σ hb hσ₁ hσ₂
    obtain ⟨hcard₀, hcard₁⟩ := hcard b σ hb₁ hσ (by linarith)
    have hCoarse : (X.per 0).IsCoarse grid (X.per 1) :=
      rectChain_isCompatible φ L (towerSide L (spinAuxSide L r) 1)
        (towerSide L (spinAuxSide L r) 1) 1
        (fun _ hj => towerSide_eq_mul L _ hj)
        (fun _ hj => towerSide_eq_mul L _ hj) 0 (by decide)
    have hQ : D.ops.avg = foldKernel (X.per 1).lift (X.per 0).proj grid.avg := by
      change foldKernel (X.per 1).lift (X.per 0).proj O.avg = _
      rw [hO.step.2.2.1]
    have hH : D.ops.gram (X.per 0).step D.c₀ = fun x y =>
        foldKernel (X.per 0).lift (X.per 0).proj (convKer κ) x y +
          kerMul (kerT D.ops.avg) D.ops.avg x y :=
      folded_gram (X.per 0) (X.per 1) hc hO hCoarse
    have he := sector_eq D grid hgrid (show 0 < n by omega) κ R i f hQ hH
      rfl hbpos (zero_lt_one.trans_le hσ) hτ e
    have hJ := reduced_sector_bound D grid e _ (B * spinNoise b ^ 2 * σ ^ d) he
      (hS X hcard₀ hcard₁ κ hO.form R i hcoef f hf hword e) (z, w)
    exact (hJ.norm_le m hm).trans_eq (by ring)
  · refine ⟨1, 2, 0, by norm_num, by norm_num, ?_⟩
    intro b σ hb hσ₁ hσ₂ r g X O κ C₀ ε ε' hO
    exact (hgrid hO.grid).elim

end SigmaModel
