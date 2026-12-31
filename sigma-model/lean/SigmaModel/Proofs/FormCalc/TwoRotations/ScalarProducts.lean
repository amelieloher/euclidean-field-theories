module

public import SigmaModel.Proofs.FormCalc.TwoRotations.FormProducts
import SigmaModel.Proofs.Bg.Forms.Graph.SmoothFormDense
import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass

/-!
# Products with zero-forms (RotationScore, L5924–L5928).
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.FormCalc.TwoRotations

variable {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']
  {𝕜 : Type} [RCLike 𝕜] {n p : ℕ}

variable {μ : Measure (Config κ n)} {μ' : Measure (Config κ' n)}
  {ν : Measure (Config ι n)} [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [IsFiniteMeasure ν]
  (D : ProductData μ μ' ν)

noncomputable def scalarLp (A : FormSp 𝕜 μ p) (B : FormSp 𝕜 μ' 0) :
    Lp (Arr 𝕜 ι n p) 2 ν :=
  productLp (scalarProductCLM (κ' := κ') (n := n) (p := p) (𝕜 := 𝕜) D.hs)
    (scalarProductCLM_norm (κ' := κ') (n := n) (p := p) (𝕜 := 𝕜) D.hs) D.law A.val B.val

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem scalarLp_ae (A : FormSp 𝕜 μ p) (B : FormSp 𝕜 μ' 0)
    (W : Config κ n → Idx κ n p → 𝕜) (W' : Config κ' n → Idx κ' n 0 → 𝕜)
    (hA : IsClass A W) (hB : IsClass B W') :
    scalarLp D A B =ᵐ[ν] fun q =>
      arr (fun I => W' (q ∘ D.t) default * extendSlots D.s (W (q ∘ D.s)) I) := by
  have h₁ := D.law.quasiMeasurePreserving.tendsto_ae.eventually
    ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ')).tendsto_ae.eventually hA)
  have h₂ := D.law.quasiMeasurePreserving.tendsto_ae.eventually
    ((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ')).tendsto_ae.eventually hB)
  filter_upwards [productLp_ae (scalarProductCLM (κ' := κ') (n := n) (p := p) (𝕜 := 𝕜) D.hs)
    (scalarProductCLM_norm (κ' := κ') (n := n) (p := p) (𝕜 := 𝕜) D.hs)
    D.law A.val B.val, h₁, h₂] with q h h₁ h₂
  exact h.trans (by rw [scalarProductCLM_apply, h₁, h₂, component_arr_eq, component_arr_eq])

private theorem scalarLp_smooth (a : Smooth 𝕜 κ n p) (b : Smooth 𝕜 κ' n 0) :
    scalarLp D (cls μ a.val) (cls μ' b.val) =
      (cls ν (scalarProduct (pull D.s a) (pull D.t b)).val).val := by
  have ha := ((Bg.SmoothFormClass.proof 𝕜 κ n p a (fun _ => 1)).2.2 μ).1
  have hb := ((Bg.SmoothFormClass.proof 𝕜 κ' n 0 b (fun _ => 1)).2.2 μ').1
  let c := scalarProduct (pull D.s a) (pull D.t b)
  have hc := ((Bg.SmoothFormClass.proof 𝕜 ι n p c (fun _ => 1)).2.2 ν).1
  apply Lp.ext
  filter_upwards [scalarLp_ae D _ _ _ _ ha hb, hc] with q hq hq'
  change _ = (cls ν c.val).val q
  rw [hq, hq']
  congr 1
  funext I
  simp only [c, Smooth.val, scalarProduct_coeff, pull_coeff D.s D.hs,
    pull_zero_coeff D.t D.ht]
  rfl

omit [IsFiniteMeasure ν] in
private theorem scalarLp_continuous_left (B : FormSp 𝕜 μ' 0) :
    Continuous (fun A : FormSp 𝕜 μ p => scalarLp D A B) := by
  unfold scalarLp
  exact (productLp_continuous_left (scalarProductCLM (κ' := κ') (n := n) (p := p) (𝕜 := 𝕜) D.hs)
    (scalarProductCLM_norm (κ' := κ') (n := n) (p := p) (𝕜 := 𝕜) D.hs)
    D.law B.val).comp continuous_subtype_val

omit [IsFiniteMeasure ν] in
private theorem scalarLp_continuous_right (A : FormSp 𝕜 μ p) :
    Continuous (fun B : FormSp 𝕜 μ' 0 => scalarLp D A B) := by
  unfold scalarLp
  exact (productLp_continuous_right (scalarProductCLM (κ' := κ') (n := n) (p := p) (𝕜 := 𝕜) D.hs)
    (scalarProductCLM_norm (κ' := κ') (n := n) (p := p) (𝕜 := 𝕜) D.hs)
    D.law A.val).comp continuous_subtype_val

theorem scalarLp_mem (A : FormSp 𝕜 μ p) (B : FormSp 𝕜 μ' 0) :
    scalarLp D A B ∈ formSpace 𝕜 ν p := by
  have hclosed := isClosed_formSpace (𝕜 := 𝕜) ν p
  have hd₁ := Bg.SmoothFormDense.proof 𝕜 κ n p μ
  have hd₂ := Bg.SmoothFormDense.proof 𝕜 κ' n 0 μ'
  have hsmooth (a : Smooth 𝕜 κ n p) (b : Smooth 𝕜 κ' n 0) :
      scalarLp D (cls μ a.val) (cls μ' b.val) ∈ formSpace 𝕜 ν p := by
    rw [scalarLp_smooth D]
    exact Subtype.property _
  have hA (b : Smooth 𝕜 κ' n 0) :
      scalarLp D A (cls μ' b.val) ∈ formSpace 𝕜 ν p := by
    have hc := scalarLp_continuous_left (p := p) D (cls μ' b.val)
    have hs := hclosed.preimage hc
    have hin : {X : FormSp 𝕜 μ p | ∃ a : Smooth 𝕜 κ n p, X = cls μ a.val} ⊆
        (fun X => scalarLp D X (cls μ' b.val)) ⁻¹' (formSpace 𝕜 ν p : Set _) := by
      rintro X ⟨a, rfl⟩
      exact hsmooth a b
    exact closure_minimal hin hs (hd₁ A)
  have hc := scalarLp_continuous_right D A
  have hs := hclosed.preimage hc
  have hin : {Y : FormSp 𝕜 μ' 0 | ∃ b : Smooth 𝕜 κ' n 0, Y = cls μ' b.val} ⊆
      (fun Y => scalarLp D A Y) ⁻¹' (formSpace 𝕜 ν p : Set _) := by
    rintro Y ⟨b, rfl⟩
    exact hA b
  exact closure_minimal hin hs (hd₂ B)

/-- Multiplication of a form by a scalar on the independent factor. -/
noncomputable def scalarForm (A : FormSp 𝕜 μ p) (B : FormSp 𝕜 μ' 0) :
    FormSp 𝕜 ν p :=
  ⟨scalarLp D A B, scalarLp_mem D A B⟩

theorem scalarForm_norm (A : FormSp 𝕜 μ p) (B : FormSp 𝕜 μ' 0) :
    ‖scalarForm D A B‖ = ‖A‖ * ‖B‖ :=
  by
    change ‖scalarLp D A B‖ = _
    unfold scalarLp
    exact productLp_norm (scalarProductCLM (κ' := κ') (n := n) (p := p) (𝕜 := 𝕜) D.hs)
      (scalarProductCLM_norm (κ' := κ') (n := n) (p := p) (𝕜 := 𝕜) D.hs) D.law A.val B.val

theorem scalarForm_smooth (a : Smooth 𝕜 κ n p) (b : Smooth 𝕜 κ' n 0) :
    scalarForm D (cls μ a.val) (cls μ' b.val) =
      cls ν (scalarProduct (pull D.s a) (pull D.t b)).val := by
  apply Subtype.ext
  exact scalarLp_smooth D a b

theorem scalarForm_class (A : FormSp 𝕜 μ p) (B : FormSp 𝕜 μ' 0)
    (W : Config κ n → Idx κ n p → 𝕜) (W' : Config κ' n → Idx κ' n 0 → 𝕜)
    (hA : IsClass A W) (hB : IsClass B W') :
    IsClass (scalarForm D A B)
      (fun q => fun I => W' (q ∘ D.t) default * extendSlots D.s (W (q ∘ D.s)) I) :=
  scalarLp_ae D A B W W' hA hB

theorem scalarForm_add_left (A A' : FormSp 𝕜 μ p) (B : FormSp 𝕜 μ' 0) :
    scalarForm D (A + A') B = scalarForm D A B + scalarForm D A' B := by
  apply Subtype.ext
  change scalarLp D (A + A') B = scalarLp D A B + scalarLp D A' B
  unfold scalarLp
  exact productLp_add_left (scalarProductCLM (κ' := κ') (n := n) (p := p) (𝕜 := 𝕜) D.hs)
    (scalarProductCLM_norm (κ' := κ') (n := n) (p := p) (𝕜 := 𝕜) D.hs) D.law A.val A'.val B.val

theorem scalarForm_add_right (A : FormSp 𝕜 μ p) (B B' : FormSp 𝕜 μ' 0) :
    scalarForm D A (B + B') = scalarForm D A B + scalarForm D A B' := by
  apply Subtype.ext
  change scalarLp D A (B + B') = scalarLp D A B + scalarLp D A B'
  unfold scalarLp
  exact productLp_add_right (scalarProductCLM (κ' := κ') (n := n) (p := p) (𝕜 := 𝕜) D.hs)
    (scalarProductCLM_norm (κ' := κ') (n := n) (p := p) (𝕜 := 𝕜) D.hs) D.law A.val B.val B'.val

theorem scalarForm_continuous_left (B : FormSp 𝕜 μ' 0) :
    Continuous (fun A : FormSp 𝕜 μ p => scalarForm D A B) := by
  exact (scalarLp_continuous_left (p := p) D B).subtype_mk _

theorem scalarForm_continuous_right (A : FormSp 𝕜 μ p) :
    Continuous (fun B : FormSp 𝕜 μ' 0 => scalarForm D A B) := by
  exact (scalarLp_continuous_right D A).subtype_mk _

end SigmaModel.FormCalc.TwoRotations

