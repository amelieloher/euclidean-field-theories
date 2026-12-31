module

public import SigmaModel.Proofs.FormCalc.TwoRotations.GraphProducts
import SigmaModel.Proofs.Bg.Forms.Smoothing.Proof
import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphClosed
import SigmaModel.Proofs.Bg.Forms.Graph.SmoothFormDense
import SigmaModel.Proofs.Bg.Forms.Codifferential.Adjoint

/-!
# Adjunction in the closed exterior graphs
The form closure in L4840 and the scale adjunction in L5935–L5938.
-/

public section

open MeasureTheory Filter
open scoped InnerProductSpace Topology

namespace SigmaModel.FormCalc.TwoRotations

variable {𝕜 ι κ κ' : Type} [RCLike 𝕜] [Fintype ι] [Fintype κ] [Fintype κ'] {n p : ℕ}

/-- Smooth graph approximation for an element in the codifferential domain. -/
theorem codiff_approx (hn : 2 ≤ n) (U : (ι → Amb n) → ℝ)
    (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) (w : ι → ℝ)
    (A : FormSp 𝕜 (expLaw U) (p + 1)) (Z : FormSp 𝕜 (expLaw U) p)
    (h : Bg.GraphAdjoint (extGraph 𝕜 (expLaw U) w p) A Z) :
    ∃ a : ℕ → Smooth 𝕜 ι n (p + 1),
      Tendsto (fun k => cls (expLaw U) (a k).val) atTop (𝓝 A) ∧
      Tendsto (fun k => cls (expLaw U) ((a k).codiff U w)) atTop (𝓝 Z) := by
  let := Bg.Codifferential.finite_expLaw hU.continuous
  obtain ⟨M, hM, hstrong, hg⟩ := Bg.FormSmoothing.proof 𝕜 ι n hn U hU
  obtain ⟨f, hf, hfLim⟩ := (hg p w Z A).2 h
  choose a ha using fun k => hM (p + 1) k A
  have hd := (Bg.ExtGraphClosed.proof 𝕜 ι n p U hU w).2.1
  have he (k : ℕ) : f k = cls (expLaw U) ((a k).codiff U w) := by
    have hf' := hf k
    rw [ha k] at hf'
    have ha' := (Bg.SmoothFormCodiff.proof 𝕜 ι n p U hU w (a k)).2
    apply hd.eq_of_inner_left 𝕜
    rintro Y ⟨T, hT⟩
    exact (hf' _ hT).trans (ha' _ hT).symm
  refine ⟨a, ?_, ?_⟩
  · simpa only [ha] using hstrong (p + 1) A
  · exact hfLim.congr he

variable (D : SeparateSystem (ι := ι) (κ := κ) (κ' := κ') (n := n))

private theorem wedge_adjoint_smooth_left
    (a : Smooth 𝕜 κ n (p + 1)) (v : ℝ) (B : FormSp 𝕜 (expLaw D.U') 1)
    (V : FormSp 𝕜 (expLaw D.potential) (p + 1))
    (T : FormSp 𝕜 (expLaw D.potential) (p + 1 + 1))
    (hT : WithLp.toLp 2 (V, T) ∈ extGraph 𝕜 (expLaw D.potential) (fun _ => v) (p + 1))
    (hV : ∀ᵐ q ∂expLaw D.potential, ∀ I : Idx ι n (p + 1),
      (∀ k, (I k).1 ∈ Set.range D.s) → (V : Config ι n → Arr 𝕜 ι n (p + 1)) q I = 0) :
    ⟪wedgeForm D.data (cls (expLaw D.U) (a.codiff D.U (fun _ => v))) B, V⟫_𝕜 =
      -⟪wedgeForm D.data (cls (expLaw D.U) a.val) B, T⟫_𝕜 := by
  let S : Set (FormSp 𝕜 (expLaw D.U') 1) := {Y | ∃ b : Smooth 𝕜 κ' n 1,
    Y = cls (expLaw D.U') b.val}
  have hd : Dense S := Bg.SmoothFormDense.proof 𝕜 κ' n 1 (expLaw D.U')
  have h₁ := (wedgeForm_continuous_right D.data
    (cls (expLaw D.U) (a.codiff D.U (fun _ => v)))).inner (𝕜 := 𝕜)
      (continuous_const (y := V))
  have h₂ := ((wedgeForm_continuous_right D.data
    (cls (expLaw D.U) a.val)).inner (𝕜 := 𝕜) (continuous_const (y := T))).neg
  have hc := isClosed_eq h₁ h₂
  exact closure_minimal (show S ⊆ _ from by
    rintro Y ⟨b, rfl⟩
    exact wedge_smooth_adjoint D a b v V T hT hV) hc (hd B)

/-- One adjunction of a closed codifferential in a wedge product. -/
theorem wedge_adjoint (hn : 2 ≤ n) (v : ℝ)
    (A : FormSp 𝕜 (expLaw D.U) (p + 1)) (Z : FormSp 𝕜 (expLaw D.U) p)
    (hA : Bg.GraphAdjoint (extGraph 𝕜 (expLaw D.U) (fun _ => v) p) A Z)
    (B : FormSp 𝕜 (expLaw D.U') 1)
    (V : FormSp 𝕜 (expLaw D.potential) (p + 1))
    (T : FormSp 𝕜 (expLaw D.potential) (p + 1 + 1))
    (hT : WithLp.toLp 2 (V, T) ∈ extGraph 𝕜 (expLaw D.potential) (fun _ => v) (p + 1))
    (hV : ∀ᵐ q ∂expLaw D.potential, ∀ I : Idx ι n (p + 1),
      (∀ k, (I k).1 ∈ Set.range D.s) → (V : Config ι n → Arr 𝕜 ι n (p + 1)) q I = 0) :
    ⟪wedgeForm D.data Z B, V⟫_𝕜 = -⟪wedgeForm D.data A B, T⟫_𝕜 := by
  obtain ⟨a, ha, hz⟩ := codiff_approx hn D.U D.smooth (fun _ => v) A Z hA
  have h₁ := (wedgeForm_continuous_left (p := p) D.data B).tendsto Z |>.comp hz
  have h₂ := (wedgeForm_continuous_left (p := p + 1) D.data B).tendsto A |>.comp ha
  have h₁' := h₁.inner (𝕜 := 𝕜) (tendsto_const_nhds (x := V))
  have h₂' := (h₂.inner (𝕜 := 𝕜) (tendsto_const_nhds (x := T))).neg
  exact tendsto_nhds_unique h₁' (h₂'.congr fun k =>
    (wedge_adjoint_smooth_left D (a k) v B V T hT hV).symm)

private theorem scalar_adjoint_smooth_left
    (a : Smooth 𝕜 κ n (p + 1)) (v : ℝ) (B : FormSp 𝕜 (expLaw D.U') 0)
    (V : FormSp 𝕜 (expLaw D.potential) p)
    (T : FormSp 𝕜 (expLaw D.potential) (p + 1))
    (hT : WithLp.toLp 2 (V, T) ∈ extGraph 𝕜 (expLaw D.potential) (fun _ => v) p) :
    ⟪scalarForm D.data (cls (expLaw D.U) (a.codiff D.U (fun _ => v))) B, V⟫_𝕜 =
      ⟪scalarForm D.data (cls (expLaw D.U) a.val) B, T⟫_𝕜 := by
  let S : Set (FormSp 𝕜 (expLaw D.U') 0) := {Y | ∃ b : Smooth 𝕜 κ' n 0,
    Y = cls (expLaw D.U') b.val}
  have hd : Dense S := Bg.SmoothFormDense.proof 𝕜 κ' n 0 (expLaw D.U')
  have h₁ := (scalarForm_continuous_right D.data
    (cls (expLaw D.U) (a.codiff D.U (fun _ => v)))).inner (𝕜 := 𝕜)
      (continuous_const (y := V))
  have h₂ := (scalarForm_continuous_right D.data
    (cls (expLaw D.U) a.val)).inner (𝕜 := 𝕜) (continuous_const (y := T))
  have hc := isClosed_eq h₁ h₂
  exact closure_minimal (show S ⊆ _ from by
    rintro Y ⟨b, rfl⟩
    exact scalar_smooth_adjoint D a b v V T hT) hc (hd B)

/-- One adjunction of a closed codifferential in a product with a scalar. -/
theorem scalar_adjoint (hn : 2 ≤ n) (v : ℝ)
    (A : FormSp 𝕜 (expLaw D.U) (p + 1)) (Z : FormSp 𝕜 (expLaw D.U) p)
    (hA : Bg.GraphAdjoint (extGraph 𝕜 (expLaw D.U) (fun _ => v) p) A Z)
    (B : FormSp 𝕜 (expLaw D.U') 0)
    (V : FormSp 𝕜 (expLaw D.potential) p)
    (T : FormSp 𝕜 (expLaw D.potential) (p + 1))
    (hT : WithLp.toLp 2 (V, T) ∈ extGraph 𝕜 (expLaw D.potential) (fun _ => v) p) :
    ⟪scalarForm D.data Z B, V⟫_𝕜 = ⟪scalarForm D.data A B, T⟫_𝕜 := by
  obtain ⟨a, ha, hz⟩ := codiff_approx hn D.U D.smooth (fun _ => v) A Z hA
  have h₁ := (scalarForm_continuous_left (p := p) D.data B).tendsto Z |>.comp hz
  have h₂ := (scalarForm_continuous_left (p := p + 1) D.data B).tendsto A |>.comp ha
  have h₁' := h₁.inner (𝕜 := 𝕜) (tendsto_const_nhds (x := V))
  have h₂' := h₂.inner (𝕜 := 𝕜) (tendsto_const_nhds (x := T))
  exact tendsto_nhds_unique h₁' (h₂'.congr fun k =>
    (scalar_adjoint_smooth_left D (a k) v B V T hT).symm)

end SigmaModel.FormCalc.TwoRotations

