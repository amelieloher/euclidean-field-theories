module

public import SigmaModel.Proofs.Spin.Divergence.TransferData
public import SigmaModel.Proofs.Spin.Divergence.GoodSlice
public import SigmaModel.Proofs.Spin.Divergence.JointResidual

/-!
# Quantitative fixed-output assembly
L3308–L3317 and L3358–L3367. Use the chosen inverse field, its exact weak
divergence, and the spatially localized score error at each realized output.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace Matrix ENNReal

namespace SigmaModel.SpinDivergence

open Bg LiftFlatScore
noncomputable section

variable {L r n : ℕ} [NeZero L] {G H : Type} [Fintype G] [Fintype H]
  [AddCommGroup G] [AddCommGroup H] [DecidableEq G]
variable {D : SpinAuxiliary L r n} {g : StepGrid}

structure SliceScales (C : TransferConstants n) (D : SpinAuxiliary L r n)
    (R : ℕ) (P δ : ℝ) (J : ℕ) (o : Lattice) : Prop where
  radius_pos : 0 < r
  patch_radius : 8*R ≤ r
  cutoff_scale : 2*(6*r : ℕ)*(3*Real.log D.b^2)+Real.log D.b/3 ≤ D.σ^16
  cutoff_small : C.Ccut*(Fintype.card ((spinAux L r).Grp 0):ℝ)*C.Cinv*
    spinNoise D.b*Fintype.card (spinWindow o r) ≤ 1
  field_small : C.Cspatial*spinNoise D.b^2*Fintype.card (spinWindow o r) ≤ 1
  strip_small : (Fintype.card ((spinAux L r).Grp 0):ℝ)*Fintype.card (RotPlane n)*
    (C.Cspatial*spinNoise D.b^2*Fintype.card (spinWindow o r)*
      Real.exp (-C.α*((r : ℝ)/28)/D.σ^6)*(2*((2*(R : ℝ)+1)^2*P))) ≤ δ
  residual_small : 2*spinNoise D.b^(J+1) ≤ δ

open Classical in
theorem slice_assembly (C : TransferConstants n) (T : Periods G) (T' : Periods H)
    (o : Lattice) (Z : TransferGeometry (L := L) (r := r) g T T' o)
    (S' : Finset Lattice) (b' : ℝ) (V : Config H n)
    (hV : spinGood b' 3 (spinRestrict T' S' V))
    (W : WeightedAuxiliary (G := G) D g (SpinAuxiliary.pullOutput T' (g.index o) V)
      C.α C.P₀ (1/2) (spinNoise D.b))
    (hlabel : W.chart.label = Z.label)
    (Ag : ℕ → ℝ) (hn : 2 ≤ n) (hg : g.IsRegular Ag) (hb : 0 < D.b)
    (R : ℕ) (hT : T.Long (4*(R : ℝ)+1)) (hX : ((spinAux L r).per 0).Long (4*(R : ℝ)+1))
    (F : (spinWindow 0 R → Amb n) → ℝ) (hF : ContDiff ℝ (⊤ : ENat) F)
    (P δ : ℝ) (hP : 0 ≤ P) (hδ : 0 ≤ δ)
    (hpatch : ∀ q : Config (spinWindow 0 R) n, ∀ x U, SpinSkew U → ‖U‖ ≤ 1 →
      |rotDeriv x U F (ambientConfig q)| ≤ P)
    (hD : ∀ q, foldedPatchAction ((spinAux L r).per 0) R hX F (ambientConfig q) = D.action q)
    (J : ℕ) (hsc : SliceScales C D R P δ J o)
    (U : (G → Amb n) → ℝ) (hU : Differentiable ℝ U) (c : ℝ)
    (good : Config G n → Prop)
    (hgood : ∀ q, good q →
      spinGood D.b 3 (spinRestrict T (spinWindow o (6*r)) q) ∧
      ‖(q (T.proj o) : Amb n) - SpinAuxiliary.pole
        (SpinAuxiliary.pullOutput (L := L) (r := r) T' (g.index o) V)‖ ≤
          spinNoise D.b*Real.log D.b/3)
    (f : (spinWindow o r → Amb n) → ℝ) (Mf : ℝ) (hMf : 0 ≤ Mf) (hf : SpinCOne f)
    (hM : ∀ q : Config (spinWindow o r) n, |f (ambientConfig q)| ≤ Mf)
    (m : spinWindow o r → ℝ) (hm : ∀ y, 0 ≤ m y)
    (hsite : ∀ q : Config (spinWindow o r) n, ∀ y,
      spinSiteDeriv f q y ≤ ENNReal.ofReal (m y)) :
    let f₀ := fun q => f (ambientConfig (spinRestrict T (spinWindow o r) q))
    let f₁ := fun q : Config ((spinAux L r).Grp 0) n => f (fun y => q (Z.sourceIndex y))
    let Q := D.predict g f₁ (SpinAuxiliary.pullOutput T' (g.index o) V)
    let u := fun q => spinTransferredField D g T T' o S' b' f₁ J q V
    let M := sSup (insert 0 (Set.range m))
    let A := fun w => U w + observationAction g D.b T T' hg.lawful Z.actual_coarse V w-c
    let e := fun q (x : (spinAux L r).Grp 0) (a : RotPlane n) =>
      rotDeriv (Z.label x) (planeGenerator a) U (ambientConfig q) -
        rotDeriv (Z.label x) (planeGenerator a) (foldedPatchAction T R hT F) (ambientConfig q)
    ∃ U₁ : (G → Amb n) → G → Amb n, ContDiff ℝ 1 U₁ ∧
      (∀ q, U₁ (ambientConfig q) = u q) ∧
      (∀ q x, ‖u q x‖ ≤ (C.Cspatial*(max 1 (14/C.α))^10)*spinNoise D.b^2*
        ∑ y : spinWindow o r, Real.exp (-(C.α/14)*T.dist x (T.proj y.1)/D.σ^6)*
          spinDecay (T.dist x (T.proj y.1))*m y) ∧
      ∀ q, |f₀ q-Q-sphereDivergence A U₁ q| ≤
        (if good q then 0 else 2*Mf+M)+δ*(Mf+M)+M*∑ x, ∑ a, |e q x a| := by
  intro f₀ f₁ Q u M A e
  let B := W.toAuxiliaryTransfer
  let X := spinAux L r
  let I := B.inverse f₁ J
  have hM₀ : 0 ≤ M := source_sup_nonneg m
  have hσ : 0 < D.σ := by rw [← B.sigma_eq]; linarith [B.chart.sigma_ge]
  have hγ := SpinPredictionBounds.noise_pos hb
  have hlabel' (x : X.Grp 0) : B.chart.label x = Z.label x :=
    congrArg (fun l => l x) hlabel
  have hlabel'' (x : X.Grp 0) : B.chart.label x =
      T.proj (SpinAuxiliary.inputLift g (g.index o) x) := hlabel' x
  have hvel := C.velocity (X := X.Grp 0) B.chart.pole B.chart.noise B.chart.σ
    (by linarith [B.chart.sigma_ge]) (by rw [abs_of_pos B.chart.noise_pos]; exact B.chart.small)
  obtain ⟨hsrc,hsrc',hI,hQ,hres,hsite'⟩ := source_budget C.α C.P₀ C.α_pos C.P₀_ge
    W C.Cvel C.Cvel_nonneg hvel Z.sourceIndex f hf m Mf hM hm hsite J
  have hU₁ := B.chart.field_smooth I hI
  have hUeq (q : Config G n) : B.chart.field I (ambientConfig q) = u q :=
    (transferred_field_eq D g T T' o S' b' f₁ J V hV B hlabel'' q).symm
  have hs := slice_velocity_bounds B.chart I Z.sourceIndex m hm C.α C.Cinv C.Cfield C.Ccut
    C.α_pos C.Cinv_nonneg C.Cfield_nonneg C.Ccut_pos.le (C.field B.chart I)
    (C.cutoff B.chart) (by simpa only [B.noise_eq,B.sigma_eq,TransferConstants.Cinv] using hsite')
    (by rw [B.noise_eq]; exact hsc.cutoff_small)
    (by rw [B.noise_eq]; exact hsc.field_small)
  obtain ⟨hsp,hcut,hfield,hfar⟩ := hs
  refine ⟨B.chart.field I,hU₁,hUeq,?_,?_⟩
  · intro q x
    rw [← hUeq]
    by_cases hx : x ∈ Set.range B.chart.label
    · obtain ⟨y,rfl⟩ := hx
      refine (hsp q y).trans ?_
      rw [B.noise_eq,B.sigma_eq]
      have hterm (v : spinWindow o r) :=
        inverse_weight_transfer C.α_pos hσ (Tools.dist_nonneg _ _ _) (Tools.dist_nonneg _ _ _)
          (lifted_distance_bound g T o Z.aux_coarse Z.window v y)
      rw [hlabel'' y]
      calc
        _ ≤ C.Cspatial*spinNoise D.b^2*∑ v : spinWindow o r,
            ((max 1 (14/C.α))^10*Real.exp (-(C.α/14)*
              T.dist (T.proj (SpinAuxiliary.inputLift g (g.index o) y)) (T.proj v.1)/D.σ^6)*
              spinDecay (T.dist (T.proj (SpinAuxiliary.inputLift g (g.index o) y))
                (T.proj v.1)))*m v :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_right (hterm v) (hm v)) (by positivity [C.Cspatial_nonneg])
        _ = _ := by
          rw [Finset.mul_sum,Finset.mul_sum]
          exact Finset.sum_congr rfl (fun v _ => by ring)
    · rw [B.chart.field_outside I x hx,norm_zero]
      exact mul_nonneg (by positivity [C.Cspatial_nonneg]) (Finset.sum_nonneg fun y _ => by
        exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (by
          have hd := Tools.dist_nonneg T x (T.proj y.1)
          unfold spinDecay
          positivity)) (hm y))
  · intro q
    have hA := B.action_smooth Ag hn hg hb Z.aux_coarse
      (foldedPatchAction (X.per 0) R hX F) (folded_patch_smooth (X.per 0) R hX F hF) hD
    let E := M*∑ x, ∑ a, |e q x a|+δ*M
    have hE : 0 ≤ E := by dsimp only [E]; positivity
    have hg' : good q → (∀ x, 0 < inner ℝ (B.chart.pole : Amb n)
        (q (B.chart.label x) : Amb n)) ∧ B.chart.cutoff (B.chart.coords (ambientConfig q)) = 1 := by
      intro hh
      have h := hgood q hh
      apply input_cutoff_plateau B.chart T o (6*r) q D.b hb B.noise_eq
        (fun x => ⟨_,Z.window x,hlabel'' x⟩) h.1
      · rw [B.pole_eq]
        exact h.2
      · rw [B.sigma_eq]
        exact hsc.cutoff_scale
    have hscore (hχ : B.chart.cutoff (B.chart.coords (ambientConfig q)) ≠ 0)
        (hpos : ∀ x, 0 < inner ℝ (B.chart.pole : Amb n) (q (B.chart.label x) : Amb n)) :=
      localized_score_bound T T' o V B Ag hn hg hb Z.aux_coarse Z.actual_coarse hlabel''
        Z.window Z.margin R hsc.radius_pos hsc.patch_radius hT hX F hF P hP hpatch U hU c hD I
        q hχ hpos M (M*(C.Cspatial*spinNoise D.b^2*Fintype.card (spinWindow o r)*
          Real.exp (-C.α*((r : ℝ)/28)/D.σ^6))) hM₀
        (by positivity [C.Cspatial_nonneg]) (hfield q)
        (fun x hx => by
          have hh := hfar q x ((r : ℝ)/28) (by positivity) (fun y => (hx y).le)
          rwa [B.noise_eq,B.sigma_eq] at hh)
    have hres' := good_slice_residual B Z.sourceIndex f Mf hMf hM A hA
      (fun i => C.Cvel*spinNoise D.b*∑ y ∈ Finset.univ.filter
        (fun y => Z.sourceIndex y = i.1), m y) J q (good q) M δ E hM₀ hδ hE
      hsrc hsrc' hI hQ ((hres _).trans (by
        calc
          _ = 2*spinNoise D.b^(J+1)*Mf := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hsc.residual_small hMf))
      (hcut _) hg' (fun hχ hpos => (hscore hχ hpos).trans (by
        simp_rw [hlabel']
        dsimp only [E,e]
        have hh := mul_le_mul_of_nonneg_right hsc.strip_small hM₀
        linarith only [show (Fintype.card (X.Grp 0):ℝ)*Fintype.card (RotPlane n)*
          (M*(C.Cspatial*spinNoise D.b^2*Fintype.card (spinWindow o r)*
            Real.exp (-C.α*((r : ℝ)/28)/D.σ^6))*(2*((2*(R : ℝ)+1)^2*P))) ≤ δ*M by
            convert hh using 1; ring]))
    rw [sphereDivergence_chart]
    have he : f (fun y => (q (B.chart.label (Z.sourceIndex y)) : Amb n)) = f₀ q := by
      apply congrArg f
      funext y
      rw [hlabel',Z.label_source]
      rfl
    rw [he] at hres'
    refine hres'.trans_eq ?_
    dsimp only [E]
    ring

end

end SigmaModel.SpinDivergence
