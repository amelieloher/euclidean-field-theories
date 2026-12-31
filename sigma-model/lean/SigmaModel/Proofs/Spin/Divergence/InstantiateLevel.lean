module

public import SigmaModel.Proofs.Spin.Divergence.LevelAssembly
public import SigmaModel.Proofs.Spin.Divergence.LevelGeometry
public import SigmaModel.Proofs.Spin.Divergence.ExceptionalSet

/-!
# Instantiating the fixed-level divergence transfer
L3308–L3317 and L3358–L3371. At a level with the stated scalar and geometric
bounds, the actual folded patch and chart data meet the assembly hypotheses.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace Matrix ENNReal NNReal

namespace SigmaModel.SpinDivergence

open Bg SpinSmoothing
noncomputable section

open Classical in
theorem instantiate_level {L n i : ℕ} [NeZero L]
    (Cs : TransferConstants n) (X : TorusChain) (K : StepRules) (b : ℕ → ℝ) (β : ℝ)
    (Ag : ℕ → ℝ) (hn : 3 ≤ n) (hc : X.IsCompatible K.grid (i+1))
    (hsteps : ∀ k < i+1, (K.grid k).IsRegular Ag ∧ 0 < b k)
    (σ a M Cp : ℝ) (d : ℕ) (J : ℕ) (p : ℝ≥0) (hp : 1 ≤ p) (C' : ℝ)
    (hCp : 0 < Cp) (hC' : 3 ≤ C') (hCsp : Cs.Cspatial*(max 1 (14/Cs.α))^10 ≤ C')
    (hσ : 3 ≤ σ) (hsmall : spinNoise (b i)*(2*σ^20) < 1)
    (κ : Lattice → ℝ) {Fc : FormClass} (hκ : IsForm Fc κ)
    (O : StepOps Lattice Lattice) (c₀ : ℝ)
    (R : (spinActionPatch σ 0 → Amb n) → ℝ)
    (hF : ContDiff ℝ (⊤ : ENat) (ambientMainPatch K i σ (b i) κ + R))
    (hpatch : ∀ (q : Config (spinActionPatch σ 0) n) x U, SpinSkew U → ‖U‖ ≤ 1 →
      |rotDeriv x U (ambientMainPatch K i σ (b i) κ + R) (ambientConfig q)| ≤ Cp*b i*σ^d)
    (hscore : SpinScoreLe K X β b i (fun x q =>
      spinActionMain K i σ (b i) κ x q + spinActionTranslate R x q) p ((b i)^(-M-4)))
    (o : Lattice) :
    let g := K.grid i
    let r := spinRadius a (b i)
    let X₀ := spinAux L r
    let O₀ := g.index o
    let S := spinWindow o r
    let S' := spinWindow O₀ (spinOutputRadius a (b (i+1)))
    let D := spinLevelLaw L K i O κ (b i) σ c₀ R a
    ∀ (Z : TransferGeometry (L := L) (r := r) g (X.per i) (X.per (i+1)) o),
    (X.per i).Long (24*(r:ℝ)) →
    SliceScales Cs D ⌈σ^6⌉₊ (Cp*b i*σ^d) ((b i)^(-M)) J o →
    (Fintype.card (X₀.Grp 0 × RotPlane n):ℝ)*(b i)^(-M-4) ≤ (b i)^(-M) →
    (∀ V : Config (X.Grp (i+1)) n, spinGood (b (i+1)) 3 (spinRestrict (X.per (i+1)) S' V) →
      ∃ W : WeightedAuxiliary (G := X.Grp i) D g (SpinAuxiliary.pullOutput (X.per (i+1)) O₀ V)
        Cs.α Cs.P₀ (1/2) (spinNoise D.b), W.chart.label = Z.label) →
    ((X.spinJoint (n := n) K.grid b β i)
      (transferBad (X.per i) (X.per (i+1)) o O₀ r S' (b i) (b (i+1))))^((p:ℝ)⁻¹) ≤
        ENNReal.ofReal ((b i)^(-M)) →
    ∀ (f : (S → Amb n) → ℝ) (Mf : ℝ) (m : S → ℝ),
      0 ≤ Mf → SpinCOne f →
      (∀ q : Config S n, |f (ambientConfig q)| ≤ Mf) →
      (∀ q : Config S n, ∀ y, 0 ≤ m y ∧ spinSiteDeriv f q y ≤ ENNReal.ofReal (m y)) →
    let T := X.per i
    let T' := X.per (i+1)
    let f₀ := fun q => f (ambientConfig (spinRestrict T S q))
    let f₁ := fun q : Config (X₀.Grp 0) n => f (fun x => q ((X₀.per 0).proj (x.1-g.mat *ᵥ O₀)))
    let Q := fun V : Config (X.Grp (i+1)) n => if spinGood (b (i+1)) 3 (spinRestrict T' S' V)
      then D.predict g f₁ (SpinAuxiliary.pullOutput T' O₀ V) else 0
    StronglyMeasurable Q ∧
    let u := fun q : Config (X.Grp i) n × Config (X.Grp (i+1)) n =>
      spinTransferredField D g T T' o S' (b (i+1)) f₁ J q.1 q.2
    ∃ err : Config (X.Grp i) n × Config (X.Grp (i+1)) n → ℝ,
      StronglyMeasurable u ∧
      SpinLpLe (X.spinJoint K.grid b β i) p err (C'*(b i)^(-M)*(Mf+sSup (insert 0 (Set.range m)))) ∧
      (∀ V, SpinWeakDivergence (X.locBelow K.grid b β i V)
        (fun q => u (q,V)) (fun q => f₀ q-Q V-err (q,V))) ∧
      ∀ q V x, (x ∉ (spinWindow o (6*r)).image T.proj → u (q,V) x = 0) ∧
        ‖u (q,V) x‖ ≤ C'*spinNoise (b i)^2*
          ∑ y : S, Real.exp (-(Cs.α/14)*T.dist x (T.proj y.1)/σ^6)*
            spinDecay (T.dist x (T.proj y.1))*m y := by
  intro g r X₀ O₀ S S' D Z hLong hsc hcard hbudget htail f Mf m hMf hf hMtest hsite
  have hRr : (8:ℝ)*(⌈σ^6⌉₊:ℝ) ≤ r := by exact_mod_cast hsc.patch_radius
  have hr : (1:ℝ) ≤ r := by exact_mod_cast hsc.radius_pos
  have hT : (X.per i).Long (4*(⌈σ^6⌉₊:ℝ)+1) := hLong.mono (by linarith)
  have hX : (X₀.per 0).Long (4*(⌈σ^6⌉₊:ℝ)+1) :=
    (auxiliary_fine_long L r).mono (by linarith)
  let Fpatch := ambientMainPatch (n := n) K i σ (b i) κ + R
  let U₀ := fun x q => spinActionMain K i σ (b i) κ x q + spinActionTranslate R x q
  have hF₀ (q : Config (X.Grp i) n) :
      foldedPatchAction (X.per i) ⌈σ^6⌉₊ hT Fpatch (ambientConfig q) =
        spinActionFold (X.per i) U₀ q :=
    folded_action_trace (X.per i) K i hσ (b i) hκ hT R q
  have hD (q : Config (X₀.Grp 0) n) :
      foldedPatchAction (X₀.per 0) ⌈σ^6⌉₊ hX Fpatch (ambientConfig q) = D.action q :=
    folded_action_trace (X₀.per 0) K i hσ (b i) hκ hX R q
  let bad := transferBad (n := n) (X.per i) (X.per (i+1)) o O₀ r S' (b i) (b (i+1))
  have hbad := transferBad_measurable (n := n) (X.per i) (X.per (i+1)) o O₀ r S' (b i) (b (i+1))
  have hgood (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n) (hq : (q,V) ∉ bad) :
      spinGood (b (i+1)) 3 (spinRestrict (X.per (i+1)) S' V) ∧
      spinGood D.b 3 (spinRestrict (X.per i) (spinWindow o (6*r)) q) ∧
      ‖(q ((X.per i).proj o):Amb n) -
        SpinAuxiliary.pole (SpinAuxiliary.pullOutput (L := L) (r := r) (X.per (i+1)) O₀ V)‖ ≤
        spinNoise D.b*Real.log D.b/3 := by
    have hh := not_not.mp hq
    rw [pull_pole]
    exact ⟨hh.2.1,hh.1,hh.2.2⟩
  let qconst : Sph n := ⟨EuclideanSpace.single ⟨0,by omega⟩ 1,by
    simp⟩
  have hm (y : S) : 0 ≤ m y := (hsite (fun _ => qconst) y).1
  have hb := (hsteps i (by omega)).2
  exact fixed_level_transfer Cs X K b β Ag hn hc hsteps D rfl (show 2 ≤ σ by linarith) hsmall
    o Z S' hbudget ⌈σ^6⌉₊ hT hX Fpatch hF (Cp*b i*σ^d) (by positivity) hpatch hD U₀ hF₀
    p hp ((b i)^(-M)) ((b i)^(-M-4)) C' (by positivity) (by positivity) hscore hcard
    J hsc hC' hCsp bad hbad htail hgood f Mf hMf hf hMtest m hm (fun q y => (hsite q y).2)

end

end SigmaModel.SpinDivergence
