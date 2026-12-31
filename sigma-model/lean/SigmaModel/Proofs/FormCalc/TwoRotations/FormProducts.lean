module

public import SigmaModel.Defs.FormCalc.Laws
public import SigmaModel.Proofs.FormCalc.TwoRotations.LpProducts
public import SigmaModel.Proofs.FormCalc.TwoRotations.SmoothProducts
import SigmaModel.Proofs.Bg.Forms.Graph.SmoothFormDense
import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass
import SigmaModel.Proofs.Bg.Forms.Classes.FieldClass

/-!
# Products of forms in independent regions
TwoRotations and RotationScore, L4836 and L5928.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.FormCalc.TwoRotations

variable {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']
  {𝕜 : Type} [RCLike 𝕜] {n p : ℕ}

/-- Two disjoint families of labels with independent laws. -/
structure ProductData (μ : Measure (Config κ n)) (μ' : Measure (Config κ' n))
    (ν : Measure (Config ι n)) where
  s : κ → ι
  t : κ' → ι
  hs : Function.Injective s
  ht : Function.Injective t
  disjoint : Disjoint (Set.range s) (Set.range t)
  law : MeasurePreserving (fun q => (q ∘ s, q ∘ t)) ν (μ.prod μ')

variable {μ : Measure (Config κ n)} {μ' : Measure (Config κ' n)}
  {ν : Measure (Config ι n)} [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [IsFiniteMeasure ν]
  (D : ProductData μ μ' ν)

noncomputable def wedgeLp (A : FormSp 𝕜 μ p) (B : FormSp 𝕜 μ' 1) :
    Lp (Arr 𝕜 ι n (p + 1)) 2 ν :=
  productLp (insertOneCLM D.hs D.ht D.disjoint)
    (insertOneCLM_norm D.hs D.ht D.disjoint) D.law A.val B.val

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem wedgeLp_ae (A : FormSp 𝕜 μ p) (B : FormSp 𝕜 μ' 1)
    (W : Config κ n → Idx κ n p → 𝕜) (W' : Config κ' n → Idx κ' n 1 → 𝕜)
    (hA : IsClass A W) (hB : IsClass B W') :
    wedgeLp D A B =ᵐ[ν] fun q => arr (insertOne D.s D.t (W (q ∘ D.s)) (W' (q ∘ D.t))) := by
  have h₁ := D.law.quasiMeasurePreserving.tendsto_ae.eventually
    ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ')).tendsto_ae.eventually hA)
  have h₂ := D.law.quasiMeasurePreserving.tendsto_ae.eventually
    ((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ')).tendsto_ae.eventually hB)
  filter_upwards [productLp_ae (insertOneCLM D.hs D.ht D.disjoint)
    (insertOneCLM_norm D.hs D.ht D.disjoint) D.law A.val B.val, h₁, h₂] with q h h₁ h₂
  exact h.trans (by rw [insertOneCLM_apply, h₁, h₂, component_arr_eq, component_arr_eq])

private theorem wedgeLp_smooth (a : Smooth 𝕜 κ n p) (b : Smooth 𝕜 κ' n 1) :
    wedgeLp D (cls μ a.val) (cls μ' b.val) =
      (cls ν (wedgeLeft (pull D.t b) (pull D.s a)).val).val := by
  have ha := ((Bg.SmoothFormClass.proof 𝕜 κ n p a (fun _ => 1)).2.2 μ).1
  have hb := ((Bg.SmoothFormClass.proof 𝕜 κ' n 1 b (fun _ => 1)).2.2 μ').1
  let c := wedgeLeft (pull D.t b) (pull D.s a)
  have hc := ((Bg.SmoothFormClass.proof 𝕜 ι n (p + 1) c (fun _ => 1)).2.2 ν).1
  apply Lp.ext
  filter_upwards [wedgeLp_ae D _ _ _ _ ha hb, hc] with q hq hq'
  change _ = (cls ν c.val).val q
  rw [hq, hq']
  congr 1
  funext I
  simp only [c, Smooth.val, wedgeLeft_coeff, pull_coeff D.s D.hs,
    pull_coeff D.t D.ht, insertOne]
  rfl

omit [IsFiniteMeasure ν] in
private theorem wedgeLp_continuous_left (B : FormSp 𝕜 μ' 1) :
    Continuous (fun A : FormSp 𝕜 μ p => wedgeLp D A B) := by
  unfold wedgeLp
  exact (productLp_continuous_left (insertOneCLM D.hs D.ht D.disjoint)
    (insertOneCLM_norm D.hs D.ht D.disjoint) D.law B.val).comp continuous_subtype_val

omit [IsFiniteMeasure ν] in
private theorem wedgeLp_continuous_right (A : FormSp 𝕜 μ p) :
    Continuous (fun B : FormSp 𝕜 μ' 1 => wedgeLp D A B) := by
  unfold wedgeLp
  exact (productLp_continuous_right (insertOneCLM D.hs D.ht D.disjoint)
    (insertOneCLM_norm D.hs D.ht D.disjoint) D.law A.val).comp continuous_subtype_val

theorem wedgeLp_mem (A : FormSp 𝕜 μ p) (B : FormSp 𝕜 μ' 1) :
    wedgeLp D A B ∈ formSpace 𝕜 ν (p + 1) := by
  have hclosed := isClosed_formSpace (𝕜 := 𝕜) ν (p + 1)
  have hd₁ := Bg.SmoothFormDense.proof 𝕜 κ n p μ
  have hd₂ := Bg.SmoothFormDense.proof 𝕜 κ' n 1 μ'
  have hsmooth (a : Smooth 𝕜 κ n p) (b : Smooth 𝕜 κ' n 1) :
      wedgeLp D (cls μ a.val) (cls μ' b.val) ∈ formSpace 𝕜 ν (p + 1) := by
    rw [wedgeLp_smooth D]
    exact Subtype.property _
  have hA (b : Smooth 𝕜 κ' n 1) :
      wedgeLp D A (cls μ' b.val) ∈ formSpace 𝕜 ν (p + 1) := by
    have hc := wedgeLp_continuous_left (p := p) D (cls μ' b.val)
    have hs := hclosed.preimage hc
    have hin : {X : FormSp 𝕜 μ p | ∃ a : Smooth 𝕜 κ n p, X = cls μ a.val} ⊆
        (fun X => wedgeLp D X (cls μ' b.val)) ⁻¹' (formSpace 𝕜 ν (p + 1) : Set _) := by
      rintro X ⟨a, rfl⟩
      exact hsmooth a b
    exact closure_minimal hin hs (hd₁ A)
  have hc := wedgeLp_continuous_right D A
  have hs := hclosed.preimage hc
  have hin : {Y : FormSp 𝕜 μ' 1 | ∃ b : Smooth 𝕜 κ' n 1, Y = cls μ' b.val} ⊆
      (fun Y => wedgeLp D A Y) ⁻¹' (formSpace 𝕜 ν (p + 1) : Set _) := by
    rintro Y ⟨b, rfl⟩
    exact hA b
  exact closure_minimal hin hs (hd₂ B)

/-- The one-form from the second factor wedged on the left of the first form. -/
noncomputable def wedgeForm (A : FormSp 𝕜 μ p) (B : FormSp 𝕜 μ' 1) :
    FormSp 𝕜 ν (p + 1) :=
  ⟨wedgeLp D A B, wedgeLp_mem D A B⟩

theorem wedgeForm_norm (A : FormSp 𝕜 μ p) (B : FormSp 𝕜 μ' 1) :
    ‖wedgeForm D A B‖ = ‖A‖ * ‖B‖ :=
  by
    change ‖wedgeLp D A B‖ = _
    unfold wedgeLp
    exact productLp_norm (insertOneCLM D.hs D.ht D.disjoint)
      (insertOneCLM_norm D.hs D.ht D.disjoint) D.law A.val B.val

theorem wedgeForm_smooth (a : Smooth 𝕜 κ n p) (b : Smooth 𝕜 κ' n 1) :
    wedgeForm D (cls μ a.val) (cls μ' b.val) =
      cls ν (wedgeLeft (pull D.t b) (pull D.s a)).val := by
  apply Subtype.ext
  exact wedgeLp_smooth D a b

theorem wedgeForm_class (A : FormSp 𝕜 μ p) (B : FormSp 𝕜 μ' 1)
    (W : Config κ n → Idx κ n p → 𝕜) (W' : Config κ' n → Idx κ' n 1 → 𝕜)
    (hA : IsClass A W) (hB : IsClass B W') :
    IsClass (wedgeForm D A B)
      (fun q => insertOne D.s D.t (W (q ∘ D.s)) (W' (q ∘ D.t))) :=
  wedgeLp_ae D A B W W' hA hB

theorem wedgeForm_add_left (A A' : FormSp 𝕜 μ p) (B : FormSp 𝕜 μ' 1) :
    wedgeForm D (A + A') B = wedgeForm D A B + wedgeForm D A' B := by
  apply Subtype.ext
  change wedgeLp D (A + A') B = wedgeLp D A B + wedgeLp D A' B
  unfold wedgeLp
  exact productLp_add_left (insertOneCLM D.hs D.ht D.disjoint)
    (insertOneCLM_norm D.hs D.ht D.disjoint) D.law A.val A'.val B.val

theorem wedgeForm_add_right (A : FormSp 𝕜 μ p) (B B' : FormSp 𝕜 μ' 1) :
    wedgeForm D A (B + B') = wedgeForm D A B + wedgeForm D A B' := by
  apply Subtype.ext
  change wedgeLp D A (B + B') = wedgeLp D A B + wedgeLp D A B'
  unfold wedgeLp
  exact productLp_add_right (insertOneCLM D.hs D.ht D.disjoint)
    (insertOneCLM_norm D.hs D.ht D.disjoint) D.law A.val B.val B'.val

theorem wedgeForm_continuous_left (B : FormSp 𝕜 μ' 1) :
    Continuous (fun A : FormSp 𝕜 μ p => wedgeForm D A B) := by
  exact (wedgeLp_continuous_left (p := p) D B).subtype_mk _

theorem wedgeForm_continuous_right (A : FormSp 𝕜 μ p) :
    Continuous (fun B : FormSp 𝕜 μ' 1 => wedgeForm D A B) := by
  exact (wedgeLp_continuous_right D A).subtype_mk _

end SigmaModel.FormCalc.TwoRotations
