module

public import SigmaModel.Statements.Pin.Primitive
public import SigmaModel.Proofs.Tools.History.SmoothKernel
public import SigmaModel.Proofs.Bg.Sphere.Shortest.Smooth
public import SigmaModel.Proofs.Lift.ErrorApprox.Smooth
public import SigmaModel.Proofs.Tools.TorusDist.Distance

/-! Continuity of the explicit one-step fields used at L4601–L4647. -/

public section

namespace SigmaModel.PinMixed

open Bg
open scoped Matrix Matrix.Norms.Elementwise

private noncomputable def blend {n : ℕ} (δ : ℝ) (a b : Amb n) : Amb n :=
  a + descendingCutoff (δ^2) ((2*δ)^2) (‖b-a‖^2) • (b-a)

private theorem blend_bound {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4)
    (a b : Amb n) : ‖blend δ a b - a‖ ≤ 1 / 2 := by
  let t := descendingCutoff (δ^2) ((2*δ)^2) (‖b-a‖^2)
  have ht₀ : 0 ≤ t := sub_nonneg.mpr (Real.smoothTransition.le_one _)
  have ht₁ : t ≤ 1 := sub_le_self _ (Real.smoothTransition.nonneg _)
  by_cases h : 2 * δ ≤ ‖b-a‖
  · have hzero : t = 0 := by
      unfold t descendingCutoff
      rw [Real.smoothTransition.one_of_one_le]
      · ring
      · apply (le_div_iff₀ (by nlinarith : 0 < (2*δ)^2 - δ^2)).mpr
        nlinarith [sq_le_sq₀ (by positivity : 0 ≤ 2*δ) (norm_nonneg _) |>.mpr h]
    change ‖a + t • (b-a) - a‖ ≤ _
    simp [hzero]
  · change ‖a + t • (b-a) - a‖ ≤ _
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht₀]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht₁).trans (by linarith)

private theorem blend_inner {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4)
    (a b : Sph n) : 0 < inner ℝ (a : Amb n) (blend δ a b) := by
  have ha : ‖(a : Amb n)‖ = 1 := by simp
  have he := real_inner_le_norm (a : Amb n) ((a : Amb n) - blend δ a b)
  rw [ha, one_mul, ← norm_neg, neg_sub] at he
  rw [inner_sub_right, real_inner_self_eq_norm_sq, ha] at he
  linarith [blend_bound hδ hδ' (a : Amb n) (b : Amb n)]

theorem rotation_continuous {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    Continuous (fun z : Sph n × Sph n => pinRotation δ z.1 z.2) := by
  let a (z : Sph n × Sph n) : Amb n := z.1
  let b (z : Sph n × Sph n) : Amb n := z.2
  let v (z : Sph n × Sph n) := blend δ (a z) (b z)
  have ha : Continuous a := continuous_subtype_val.comp continuous_fst
  have hb : Continuous b := continuous_subtype_val.comp continuous_snd
  have ht : Continuous (fun z => descendingCutoff (δ^2) ((2*δ)^2)
      (‖b z - a z‖^2)) := by
    unfold descendingCutoff
    exact continuous_const.sub (Real.smoothTransition.continuous.comp
      (((hb.sub ha).norm.pow 2).sub continuous_const |>.div_const _))
  have hv : Continuous v := ha.add (ht.smul (hb.sub ha))
  have hinner (z : Sph n × Sph n) : 0 < inner ℝ (a z) (v z) :=
    blend_inner hδ hδ' z.1 z.2
  have hne (z : Sph n × Sph n) : v z ≠ 0 := by
    intro hz
    simpa [hz] using hinner z
  let u (z : Sph n × Sph n) : Amb n := ‖v z‖⁻¹ • v z
  have hu : Continuous u := (hv.norm.inv₀ fun z => norm_ne_zero_iff.mpr (hne z)).smul hv
  have hpos (z : Sph n × Sph n) : -1 < inner ℝ (a z) (u z) := by
    simp only [u, real_inner_smul_right]
    have := mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hne z))) (hinner z)
    linarith
  have hrot : ContinuousOn (fun p : Amb n × Amb n => shortestRotation p.1 p.2)
      {p | -1 < inner ℝ p.1 p.2} :=
    (Shortest.rotation_contDiffOn (a := Prod.fst) (b := Prod.snd)
      contDiff_fst.contDiffOn contDiff_snd.contDiffOn (fun _ h => h)).continuousOn
  change Continuous ((fun p : Amb n × Amb n => shortestRotation p.1 p.2) ∘ fun z =>
    (a z, u z))
  exact hrot.comp_continuous (ha.prodMk hu) (fun z => hpos z)

/-- Smooth extension of the conditional action, with both spin inputs retained. -/
theorem conditional_extension {n : ℕ} (hn : 3 ≤ n) (X : TorusChain)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (A : ℕ → ℝ) (i : ℕ)
    (hr : ∀ j ≤ i, (g j).IsRegular A ∧ 0 < b j) :
    ∃ F : ((X.Grp i → Amb n) × (X.Grp (i+1) → Amb n)) → ℝ,
      ContDiff ℝ (⊤ : ENat) F ∧ ∀ q V,
        F (ambientConfig q, ambientConfig V) = X.pinConditionalAction g b β i V q := by
  obtain ⟨F, hF, eF⟩ := LiftErrorApproxProof.marginal_action_extension hn X g b β A i
    (fun j hj => hr j hj.le)
  let T := LocDerivative.ambientTransition (n := n) X (g i) (b i) i
  have hs := LocDerivative.ambientTransition_smooth X BlockKernel.proof
    (by omega : 2 ≤ n) (hr i le_rfl).1 (hr i le_rfl).2 i
  have hpos (p) : 0 < T p := Finset.prod_pos fun _ _ =>
    LocDerivative.blockKernel_pos (by omega : 0 < n) (hr i le_rfl).1 _ _ _
  refine ⟨fun p => F p.1 - Real.log (T (p.2,p.1)), (hF.comp contDiff_fst).sub
    ((hs.comp (contDiff_snd.prodMk contDiff_fst)).log fun p => (hpos _).ne'), ?_⟩
  intro q V
  exact congrArg (fun x => x - Real.log (T (ambientConfig V, ambientConfig q))) (eF q)

private theorem partial_continuous {Ω G E : Type*} [TopologicalSpace Ω]
    [Fintype G] [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (q : Ω → Config G n) (hq : Continuous q) (r : Ω → E) (hr : Continuous r)
    (α : LiftLabel G n) (F : ((G → Amb n) × E) → ℝ)
    (hF : ContDiff ℝ (⊤ : ENat) F) :
    Continuous (fun z => liftBasisDeriv α (fun v => F (ambientConfig v, r z)) (q z)) := by
  classical
  have hq' := LocDerivative.ambientConfig_continuous.comp hq
  let U (p : E × (G → Amb n)) := rotDeriv α.1 (planeGenerator α.2) (fun v => F (v,p.1)) p.2
  have hU : Continuous U := by
    have hp : ContDiff ℝ (⊤ : ENat)
        (Function.uncurry (fun (p : E × (G → Amb n)) (v : G → Amb n) => F (v,p.1))) :=
      hF.comp (contDiff_snd.prodMk (contDiff_fst.comp contDiff_fst))
    have hd : ContDiff ℝ (⊤ : ENat) (fun p : E × (G → Amb n) =>
        fderiv ℝ (fun v => F (v,p.1)) p.2) :=
      hp.fderiv contDiff_snd (by simp)
    exact (hd.clm_apply
      ((siteGenerator α.1 (planeGenerator α.2)).contDiff.comp contDiff_snd)).continuous
  have he (z : Ω) :
      liftBasisDeriv α (fun v => F (ambientConfig v, r z)) (q z) =
        U (r z, ambientConfig (q z)) :=
    Tools.liftBasisDeriv_eq_rotDeriv α (F := fun v => F (v, r z))
      ((hF.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) (q z)
  simp_rw [he]
  exact hU.comp (hr.prodMk hq')

private theorem source_extension {n L : ℕ} [NeZero L] {D : LiftStepData n L}
    {X : TorusChain} {i order : ℕ} (hD : PinPatchCoefficients D order X i)
    (S : PinSource (X.Grp (i+1)) n) (x y : LiftLabel (X.Grp i) n) :
    ∃ F : ((X.Grp i → Amb n) × (X.Grp (i+1) → Amb n)) → ℝ,
      ContDiff ℝ (⊤ : ENat) F ∧ ∀ q V,
        F (ambientConfig q, ambientConfig V) = D.pinLocalTensor order X i q V S x y := by
  obtain ⟨F, hF, eF⟩ := (hD S).2 x y |>.1
  refine ⟨fun p => F (Sum.elim p.1 p.2), hF.comp ?_, ?_⟩
  · apply contDiff_pi.mpr
    intro z
    cases z with
    | inl j => exact (contDiff_apply ℝ _ j).comp contDiff_fst
    | inr j => exact (contDiff_apply ℝ _ j).comp contDiff_snd
  · intro q V
    have he : Sum.elim (ambientConfig q) (ambientConfig V) =
        ambientConfig (Sum.elim q V) := by funext j; cases j <;> rfl
    change F (Sum.elim (ambientConfig q) (ambientConfig V)) = _
    rw [he]
    exact eF (Sum.elim q V)

/-- Joint smooth extension of the local tensor in spins and outgoing coefficients. -/
theorem local_extension {n L : ℕ} [NeZero L] {D : LiftStepData n L}
    {X : TorusChain} {i order : ℕ} (hD : PinPatchCoefficients D order X i)
    (x y : LiftLabel (X.Grp i) n) :
    ∃ F : ((X.Grp i → Amb n) × ((X.Grp (i+1) → Amb n) ×
        PinPair (X.Grp (i+1)) n)) → ℝ,
      ContDiff ℝ (⊤ : ENat) F ∧ ∀ q V hT,
        F (ambientConfig q, ambientConfig V, hT) = D.pinLocal order X i q V hT.1 hT.2 x y := by
  classical
  choose C hC eC using fun S => source_extension hD S x y
  let F (z : (X.Grp i → Amb n) × ((X.Grp (i+1) → Amb n) ×
      PinPair (X.Grp (i+1)) n)) :=
    (∑ a, z.2.2.1 a * C (.inl a) (z.1,z.2.1)) +
      (∑ a, ∑ b, z.2.2.2 a b * C (.inr (a,b)) (z.1,z.2.1)) / 2
  refine ⟨F, ?_, ?_⟩
  · unfold F
    apply ContDiff.add
    · exact ContDiff.sum fun a _ => (by fun_prop : ContDiff ℝ (⊤ : ENat)
        (fun z : (X.Grp i → Amb n) × ((X.Grp (i+1) → Amb n) ×
          PinPair (X.Grp (i+1)) n) => z.2.2.1 a)).mul
        ((hC (.inl a)).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))
    · apply ContDiff.div_const
      apply ContDiff.sum
      intro a _
      apply ContDiff.sum
      intro b _
      exact (by fun_prop : ContDiff ℝ (⊤ : ENat)
        (fun z : (X.Grp i → Amb n) × ((X.Grp (i+1) → Amb n) ×
          PinPair (X.Grp (i+1)) n) => z.2.2.2 a b)).mul
        ((hC (.inr (a,b))).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))
  · intro q V hT
    simp only [F, LiftStepData.pinLocal, Matrix.of_apply, eC]

section Pointwise

variable {Ω : Type} [TopologicalSpace Ω]
variable {G H : Type} [Fintype G] [Fintype H] {n : ℕ}
variable {q : Ω → Config G n} {V : Ω → Config H n}
variable (hq : Continuous q) (hV : Continuous V)

omit [Fintype G] in
private theorem gen_cont {A : Ω → LiftLabel G n → ℝ}
    (hA : Continuous A) (x : G) : Continuous (fun z => liftGenerator (A z) x) := by
  unfold liftGenerator
  exact continuous_finsetSum _ fun τ _ =>
    ((continuous_apply (x,τ)).comp hA).smul continuous_const

private theorem matrix_cont {A : Ω → Amb n →L[ℝ] Amb n} (hA : Continuous A) :
    Continuous (fun z => spinMatrix (A z)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  unfold spinMatrix
  fun_prop

omit [Fintype G] in
private theorem comm_cont {A B : Ω → LiftLabel G n → ℝ}
    (hA : Continuous A) (hB : Continuous B) : Continuous (fun z => pinComm (A z) (B z)) := by
  apply continuous_pi
  intro x
  unfold pinComm liftPlaneCoord
  have h₁ := matrix_cont ((gen_cont hA x.1).clm_comp (gen_cont hB x.1))
  have h₂ := matrix_cont ((gen_cont hB x.1).clm_comp (gen_cont hA x.1))
  exact ((continuous_apply x.2.1.1).comp
    ((continuous_apply x.2.1.2).comp (h₁.sub h₂)))

omit [Fintype G] in
include hq in
private theorem vertical_cont {A : Ω → LiftLabel G n → ℝ}
    (hA : Continuous A) : Continuous (fun z => pinVertical (q z) (A z)) := by
  apply continuous_pi
  intro a
  have h := matrix_cont (gen_cont hA a.1)
  have hv : Continuous (fun z => (q z a.1 : Amb n)) :=
    continuous_subtype_val.comp ((continuous_apply a.1).comp hq)
  unfold pinVertical FormCalc.verticalPart FormCalc.horizontalPart
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
  fun_prop

omit [Fintype G] in
private theorem mulVec_cont {U : Ω → Matrix (LiftLabel G n) (LiftLabel H n) ℝ}
    {A : Ω → LiftLabel H n → ℝ} (hU : Continuous U) (hA : Continuous A) :
    Continuous (fun z => U z *ᵥ A z) := by
  apply continuous_pi
  intro a
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun b _ => (((continuous_apply b).comp
    ((continuous_apply a).comp hU))).mul ((continuous_apply b).comp hA)

include hq hV in
private theorem pair_trace_cont {F : Config G n → Config H n → ℝ}
    (hF : ∃ f : ((G → Amb n) × (H → Amb n)) → ℝ, ContDiff ℝ (⊤ : ENat) f ∧
      ∀ q V, f (ambientConfig q, ambientConfig V) = F q V) :
    Continuous (fun z => F (q z) (V z)) := by
  obtain ⟨f, hf, ef⟩ := hF
  simp_rw [← ef]
  exact hf.continuous.comp ((LocDerivative.ambientConfig_continuous.comp hq).prodMk
    (LocDerivative.ambientConfig_continuous.comp hV))

include hq hV in
private theorem bracket_cont {U : LiftKernel G H n} (hU : LiftSmoothKernel U)
    (A B : LiftLabel H n → ℝ) : Continuous (fun z => pinBracket U A B (q z) (V z)) := by
  have hu : Continuous (fun z => U (q z) (V z)) :=
    (Tools.smoothKernel_continuous hU).comp (hq.prodMk hV)
  have hv := mulVec_cont hu (continuous_const (y := A))
  have hw := mulVec_cont hu (continuous_const (y := B))
  have hcomm := comm_cont hv hw
  have hfirst := mulVec_cont hu (continuous_const (y := pinComm A B))
  have hU' := hU
  obtain ⟨F,hF,eF⟩ := hU'
  have hs (B : LiftLabel H n → ℝ) (a : LiftLabel G n) :
      ∃ f : ((G → Amb n) × (H → Amb n)) → ℝ, ContDiff ℝ (⊤ : ENat) f ∧
        ∀ q V, f (ambientConfig q, ambientConfig V) = (U q V *ᵥ B) a := by
    refine ⟨fun z => (F z *ᵥ B) a, ?_, fun q V => by dsimp only; rw [eF]⟩
    unfold Matrix.mulVec dotProduct
    exact ContDiff.sum fun b _ => (contDiff_pi.mp (contDiff_pi.mp hF a) b).mul contDiff_const
  apply continuous_pi
  intro a
  have h₁ := (continuous_apply a).comp hfirst
  have h₂ := (continuous_apply a).comp hcomm
  have h₃ := pair_trace_cont hq hV (Tools.liftAlong_smooth hU A (hs B a))
  have h₄ := pair_trace_cont hq hV (Tools.liftAlong_smooth hU B (hs A a))
  exact ((h₁.sub h₂).add h₃).sub h₄

end Pointwise

section Step

variable {Ω : Type} [TopologicalSpace Ω] {n L : ℕ} [NeZero L]
variable {X : TorusChain} {i order : ℕ} {D : LiftStepData n L}
variable {q : Ω → Config (X.Grp i) n} {V : Ω → Config (X.Grp (i+1)) n}
variable {hT : Ω → PinPair (X.Grp (i+1)) n}
variable (hq : Continuous q) (hV : Continuous V) (hhT : Continuous hT)

include hq hV hhT in
theorem local_continuous (hD : PinPatchCoefficients D order X i) :
    Continuous (fun z => D.pinLocal order X i (q z) (V z) (hT z).1 (hT z).2) := by
  apply continuous_pi
  intro a
  apply continuous_pi
  intro b
  obtain ⟨F,hF,eF⟩ := local_extension hD a b
  simp_rw [← eF]
  exact hF.continuous.comp ((LocDerivative.ambientConfig_continuous.comp hq).prodMk
    ((LocDerivative.ambientConfig_continuous.comp hV).prodMk hhT))

include hq hV hhT in
private theorem div_continuous (hD : PinPatchCoefficients D order X i)
    {U : Config (X.Grp i) n → Config (X.Grp (i+1)) n → ℝ}
    (hU : ∃ F : ((X.Grp i → Amb n) × (X.Grp (i+1) → Amb n)) → ℝ,
      ContDiff ℝ (⊤ : ENat) F ∧ ∀ q V, F (ambientConfig q, ambientConfig V) = U q V) :
    Continuous (fun z => pinDiv (fun r => U r (V z))
      (fun r => D.pinLocal order X i r (V z) (hT z).1 (hT z).2) (q z)) := by
  have hc := local_continuous hq hV hhT hD
  obtain ⟨F,hF,eF⟩ := hU
  have hd (a : LiftLabel (X.Grp i) n) : Continuous (fun z =>
      liftBasisDeriv a (fun r => U r (V z)) (q z)) := by
    simp_rw [← eF]
    exact partial_continuous q hq _ (LocDerivative.ambientConfig_continuous.comp hV) a F hF
  have hl (a b : LiftLabel (X.Grp i) n) : Continuous (fun z =>
      liftBasisDeriv a (fun r => D.pinLocal order X i r (V z) (hT z).1 (hT z).2 a b)
        (q z)) := by
    obtain ⟨F,hF,eF⟩ := local_extension hD a b
    simp_rw [← eF]
    exact partial_continuous q hq _ ((LocDerivative.ambientConfig_continuous.comp hV).prodMk hhT)
      a F hF
  apply continuous_pi
  intro b
  unfold pinDiv liftDiv
  apply Continuous.add
  · exact continuous_finsetSum _ fun a _ =>
      ((((continuous_apply b).comp ((continuous_apply a).comp hc)).mul (hd a))).sub (hl a b)
  · apply Continuous.div_const
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun c _ =>
      (((continuous_apply c).comp ((continuous_apply a).comp hc))).mul continuous_const

include hq hV hhT in
private theorem field_continuous (hU : LiftSmoothKernel (D.kernel X i)) :
    Continuous (fun z => D.pinFieldSource X i (q z) (V z) (hT z)) := by
  have hu := (Tools.smoothKernel_continuous hU).comp (hq.prodMk hV)
  have ha := vertical_cont hV (continuous_fst.comp hhT)
  have hfirst := mulVec_cont hu ha
  unfold LiftStepData.pinFieldSource
  apply hfirst.add
  apply continuous_pi
  intro a
  unfold pinBracketTwo
  apply Continuous.div_const
  exact continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun c _ =>
    (((continuous_apply c).comp ((continuous_apply b).comp (continuous_snd.comp hhT)))).mul
      ((continuous_apply a).comp (bracket_cont hq hV hU (pinBasis b) (pinBasis c)))

omit [NeZero L] in
include hq hV in
private theorem cutoff_continuous (x y : X.Grp i) (r near far : ℝ) :
    Continuous (fun z => D.pinCutoff X i x y r near far (q z) (V z)) := by
  classical
  have hq' (x : X.Grp i) : Continuous (fun z => (q z x : Amb n)) :=
    continuous_subtype_val.comp ((continuous_apply x).comp hq)
  have hV' (x : X.Grp (i+1)) : Continuous (fun z => (V z x : Amb n)) :=
    continuous_subtype_val.comp ((continuous_apply x).comp hV)
  unfold LiftStepData.pinCutoff
  apply continuous_finsetProd
  intro a _
  unfold descendingCutoff
  apply continuous_const.sub
  apply Real.smoothTransition.continuous.comp
  apply Continuous.div_const
  apply Continuous.sub _ continuous_const
  apply Continuous.pow _ 2

  rcases a with e | e | x <;> simp only [TorusChain.liftPatchChords] <;>
    split_ifs <;> try exact continuous_const
  · unfold TorusChain.liftFineChord Periods.diff
    exact continuous_const.mul ((hq' _).sub (hq' _)).norm
  · unfold TorusChain.liftFineChord Periods.diff
    exact continuous_const.mul ((hV' _).sub (hV' _)).norm
  · unfold TorusChain.liftParentChord
    exact continuous_const.mul ((hq' _).sub (hV' _)).norm

private theorem conjugated_entry_cont {G H : Type} {n : ℕ}
    (q : Ω → Config G n) (V : Ω → Config H n) (h : Ω → LiftLabel H n → ℝ)
    (hq : Continuous q) (hV : Continuous V) (hh : Continuous h)
    (x : G) (Y : H) (a b : Fin n) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    Continuous (fun z =>
      (spinMatrix (pinRotation δ (V z Y) (q z x)) * spinMatrix (liftGenerator (h z) Y) *
        (spinMatrix (pinRotation δ (V z Y) (q z x)))ᵀ) a b) := by
  have hp : Continuous (fun z : Ω => (V z Y, q z x)) :=
    (((continuous_apply Y).comp hV).prodMk ((continuous_apply x).comp hq))
  have ho : Continuous ((fun p : Sph n × Sph n => pinRotation δ p.1 p.2) ∘
      (fun z : Ω => (V z Y, q z x))) :=
    (rotation_continuous hδ hδ').comp hp
  have hm := matrix_cont ho
  have hg := matrix_cont (gen_cont hh Y)
  have hm' (j k : Fin n) : Continuous (fun z => spinMatrix
      (pinRotation δ (V z Y) (q z x)) j k) :=
    (continuous_apply k).comp ((continuous_apply j).comp hm)
  have hg' (j k : Fin n) : Continuous (fun z => spinMatrix (liftGenerator (h z) Y) j k) :=
    (continuous_apply k).comp ((continuous_apply j).comp hg)
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact continuous_finsetSum _ fun j _ =>
    (continuous_finsetSum _ fun k _ => (hm' a k).mul (hg' k j)).mul (hm' b j)

omit [NeZero L] in
include hq hV hhT in
private theorem transport_continuous (K : ℝ) (hK : 0 < K)
    (hb : Real.exp 1 < D.strength) :
    Continuous (fun z => D.pinTransport K X i (q z) (V z) (hT z).1) := by
  apply continuous_pi
  intro a
  unfold LiftStepData.pinTransport
  apply continuous_finsetSum
  intro Y _
  dsimp only
  let δ := min (1/4) (K * spinNoise D.strength * Real.log D.strength *
    (1 + (X.per (i+1)).dist ((X.per i).blockOf D.grid (X.per (i+1)) a.1) Y))
  have hδ : 0 < δ := by
    have hlog : 0 < Real.log D.strength :=
      Real.log_pos (Real.one_lt_exp_iff.mpr zero_lt_one |>.trans hb)

    have hg : 0 < spinNoise D.strength := inv_pos.mpr (Real.sqrt_pos_of_pos
      ((Real.exp_pos _).trans hb))
    have hd := Tools.dist_nonneg (X.per (i+1))
      ((X.per i).blockOf D.grid (X.per (i+1)) a.1) Y
    dsimp [δ]
    positivity
  exact continuous_const.mul (conjugated_entry_cont q V (fun z => (hT z).1)
    hq hV (continuous_fst.comp hhT) a.1 Y a.2.1.2 a.2.1.1 δ hδ (min_le_left _ _))

include hq hV hhT in
theorem step_continuous (K : ℝ) (hK : 0 < K) (hb : Real.exp 1 < D.strength)
    (hD : PinPatchCoefficients D order X i) (hU : LiftSmoothKernel (D.kernel X i))
    {U : Config (X.Grp i) n → Config (X.Grp (i+1)) n → ℝ}
    (hact : ∃ F : ((X.Grp i → Amb n) × (X.Grp (i+1) → Amb n)) → ℝ,
      ContDiff ℝ (⊤ : ENat) F ∧ ∀ q V, F (ambientConfig q, ambientConfig V) = U q V) :
    Continuous (fun z => D.pinStep order K X i (fun r => U r (V z)) (q z) (V z) (hT z)) := by
  have hH := transport_continuous hq hV hhT K hK hb
  have hc := local_continuous hq hV hhT hD
  have hf := field_continuous hq hV hhT hU
  have hd := div_continuous hq hV hhT hD hact
  have he := vertical_cont hq ((hf.sub hd).sub hH)
  have hu := (Tools.smoothKernel_continuous hU).comp (hq.prodMk hV)
  apply Continuous.prodMk
  · apply continuous_pi
    intro a
    exact ((continuous_apply a).comp hH).add
      ((cutoff_continuous (D := D) hq hV a.1 a.1 _ _ _).mul ((continuous_apply a).comp he))
  · change Continuous (fun z => D.pinLocal order X i (q z) (V z) (hT z).1 (hT z).2 +
      liftTensor (D.kernel X i (q z) (V z)) (hT z).2)
    apply hc.add
    apply continuous_pi
    intro a
    apply continuous_pi
    intro b
    unfold liftTensor
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have hu' (a b) := (continuous_apply b).comp ((continuous_apply a).comp hu)
    have ht' (a b : LiftLabel (X.Grp (i+1)) n) :=
      (continuous_apply b).comp ((continuous_apply a).comp (continuous_snd.comp hhT))
    exact continuous_finsetSum _ fun c _ =>
      (continuous_finsetSum _ fun d _ => (hu' a d).mul (ht' d c)).mul (hu' b c)

end Step

end SigmaModel.PinMixed
