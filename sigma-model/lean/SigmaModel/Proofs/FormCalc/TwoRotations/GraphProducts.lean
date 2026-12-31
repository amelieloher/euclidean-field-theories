module

public import SigmaModel.Proofs.FormCalc.TwoRotations.ScalarProducts
public import SigmaModel.Proofs.FormCalc.TwoRotations.CodiffProducts
import SigmaModel.Proofs.Bg.Forms.Codifferential.Adjoint
import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass
import SigmaModel.Proofs.Bg.Forms.Classes.FieldClass

/-!
# Adjunction for smooth products on independent regions
TwoRotations and RotationScore (L4836–L4840 and L5924–L5938).
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.FormCalc.TwoRotations

variable {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']
  {𝕜 : Type} [RCLike 𝕜] {n p : ℕ}

/-- Complementary regions with smooth additive potentials. -/
structure SeparateSystem where
  s : κ → ι
  t : κ' → ι
  hs : Function.Injective s
  ht : Function.Injective t
  compl : IsCompl (Set.range s) (Set.range t)
  U : (κ → Amb n) → ℝ
  U' : (κ' → Amb n) → ℝ
  smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) U
  smooth' : ContDiff ℝ (↑(⊤ : ℕ∞)) U'
  potential : (ι → Amb n) → ℝ
  potential_eq : potential = fun u => U (u ∘ s) + U' (u ∘ t)

namespace SeparateSystem

variable (D : SeparateSystem (ι := ι) (κ := κ) (κ' := κ') (n := n))

/-- Smoothness follows from the two linear restrictions. -/
theorem potential_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) D.potential := by
  rw [D.potential_eq]
  exact (D.smooth.comp (restrictCLM D.s).contDiff).add
    (D.smooth'.comp (restrictCLM D.t).contDiff)

instance : IsFiniteMeasure (expLaw D.U) := Bg.Codifferential.finite_expLaw D.smooth.continuous
instance : IsFiniteMeasure (expLaw D.U') := Bg.Codifferential.finite_expLaw D.smooth'.continuous
instance : IsFiniteMeasure (expLaw D.potential) :=
  Bg.Codifferential.finite_expLaw D.potential_smooth.continuous

@[expose] noncomputable def data : ProductData (expLaw D.U) (expLaw D.U') (expLaw D.potential) :=
  ⟨D.s, D.t, D.hs, D.ht, D.compl.disjoint,
    by rw [D.potential_eq]
       exact expLaw_split D.s D.t D.hs D.ht D.compl D.U D.U' D.smooth.continuous
         D.smooth'.continuous⟩

/-- Exchange the two factors while retaining the same full potential. -/
@[expose] def swap : SeparateSystem (ι := ι) (κ := κ') (κ' := κ) (n := n) :=
  ⟨D.t, D.s, D.ht, D.hs, D.compl.symm, D.U', D.U, D.smooth', D.smooth,
    D.potential, D.potential_eq.trans (funext fun _ => add_comm _ _)⟩

end SeparateSystem

private theorem class_eq {ν : Measure (Config ι n)} {A B : FormSp 𝕜 ν p}
    {W : Config ι n → Idx ι n p → 𝕜} (ha : IsClass A W) (hb : IsClass B W) :
    A = B := by
  apply Subtype.ext
  exact Lp.ext (ha.trans hb.symm)

private theorem class_sub {ν : Measure (Config ι n)} {A B : FormSp 𝕜 ν p}
    {W W' : Config ι n → Idx ι n p → 𝕜} (ha : IsClass A W) (hb : IsClass B W') :
    IsClass (A - B) (fun q I => W q I - W' q I) := by
  filter_upwards [ha, hb, Lp.coeFn_sub A.val B.val] with q ha hb hq
  change ((A - B).val : Config ι n → Arr 𝕜 ι n p) q = _
  rw [show (A - B).val = A.val - B.val from rfl]
  rw [hq, Pi.sub_apply, ha, hb]
  apply PiLp.ext
  intro I
  simp [arr, PiLp.sub_apply, mul_sub]

/-- Smooth codifferentials have their indicated component classes. -/
theorem codiff_class (U : (ι → Amb n) → ℝ) (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U)
    (a : Smooth 𝕜 ι n (p + 1)) (w : ι → ℝ) :
    IsClass (cls (expLaw U) (a.codiff U w)) (a.codiff U w) := by
  let := Bg.Codifferential.finite_expLaw hU.continuous
  obtain ⟨b, hb⟩ := (Bg.SmoothFormCodiff.proof 𝕜 ι n p U hU w a).1
  rw [← hb]
  exact ((Bg.SmoothFormClass.proof 𝕜 ι n p b w).2.2 (expLaw U)).1

variable (D : SeparateSystem (ι := ι) (κ := κ) (κ' := κ') (n := n))

/-- Product rule for codifferentials, at the level of square-integrable classes. -/
theorem wedge_codiff_class (a : Smooth 𝕜 κ n (p + 1)) (b : Smooth 𝕜 κ' n 1) (v : ℝ) :
    cls (expLaw D.potential) ((wedgeLeft (pull D.t b) (pull D.s a)).codiff D.potential
      (fun _ => v)) =
    scalarForm D.data (cls (expLaw D.U) a.val) (cls (expLaw D.U') (b.codiff D.U' (fun _ => v))) -
      wedgeForm D.data (cls (expLaw D.U) (a.codiff D.U (fun _ => v)))
        (cls (expLaw D.U') b.val) := by
  have ha := ((Bg.SmoothFormClass.proof 𝕜 κ n (p + 1) a (fun _ => v)).2.2 (expLaw D.U)).1
  have hb := ((Bg.SmoothFormClass.proof 𝕜 κ' n 1 b (fun _ => v)).2.2 (expLaw D.U')).1
  have hda := codiff_class D.U D.smooth a (fun _ => v)
  have hdb := codiff_class D.U' D.smooth' b (fun _ => v)
  apply class_eq (codiff_class D.potential D.potential_smooth _ _)
  have hc := class_sub
    (scalarForm_class D.data _ _ _ _ ha hdb)
    (wedgeForm_class D.data _ _ _ _ hda hb)
  have he : (fun q I => (b.codiff D.U' (fun _ => v) (q ∘ D.t) default) *
      extendSlots D.s (a.val (q ∘ D.s)) I -
      insertOne D.s D.t (a.codiff D.U (fun _ => v) (q ∘ D.s)) (b.val (q ∘ D.t)) I) =
      (wedgeLeft (pull D.t b) (pull D.s a)).codiff D.potential (fun _ => v) := by
    funext q I
    rw [wedge_pull_codiff D.hs D.ht D.compl.disjoint]
    have hda' (J : Idx ι n p) :
        (pull D.s a).codiff D.potential (fun _ => v) q J =
          extendSlots D.s (a.codiff D.U (fun _ => v) (q ∘ D.s)) J :=
      by rw [D.potential_eq]
         exact pull_codiff D.hs D.ht D.compl D.U D.U' D.smooth D.smooth' a v q J
    have hdb' := pull_codiff D.ht D.hs D.compl.symm D.U' D.U
      D.smooth' D.smooth b v q default
    have hpot : (fun u : ι → Amb n => D.U' (u ∘ D.t) + D.U (u ∘ D.s)) = D.potential := by
      funext u
      rw [D.potential_eq]
      exact add_comm _ _
    rw [hpot] at hdb'
    simp only [hda']
    rw [hdb']
    rw [Subsingleton.elim (default : Idx ι n 0) (slotMap D.t default),
      extendSlots_apply D.ht]
    simp only [Smooth.val, pull_coeff D.s D.hs, pull_coeff D.t D.ht, insertOne]
    rfl
  rw [← he]
  exact hc

theorem scalar_codiff_class (a : Smooth 𝕜 κ n (p + 1)) (b : Smooth 𝕜 κ' n 0) (v : ℝ) :
    cls (expLaw D.potential) ((scalarProduct (pull D.s a) (pull D.t b)).codiff D.potential
      (fun _ => v)) =
    scalarForm D.data (cls (expLaw D.U) (a.codiff D.U (fun _ => v))) (cls (expLaw D.U') b.val) := by
  have ha := codiff_class D.U D.smooth a (fun _ => v)
  have hb := ((Bg.SmoothFormClass.proof 𝕜 κ' n 0 b (fun _ => v)).2.2 (expLaw D.U')).1
  apply class_eq (codiff_class D.potential D.potential_smooth _ _)
  have hc := scalarForm_class D.data _ _ _ _ ha hb
  have he : (fun q I => b.val (q ∘ D.t) default *
      extendSlots D.s (a.codiff D.U (fun _ => v) (q ∘ D.s)) I) =
      (scalarProduct (pull D.s a) (pull D.t b)).codiff D.potential (fun _ => v) := by
    funext q I
    rw [scalar_pull_codiff D.hs D.ht D.compl.disjoint]
    have h := pull_codiff D.hs D.ht D.compl D.U D.U' D.smooth D.smooth' a v q I
    rw [D.potential_eq, h]
    simp only [Smooth.val, pull_zero_coeff D.t D.ht]
    rfl
  rw [← he]
  exact hc

/-- A scalar times a form supported in one region is orthogonal to a test
which vanishes on that region's pure label tuples. -/
theorem scalarForm_orthogonal (A : FormSp 𝕜 (expLaw D.U) p)
    (B : FormSp 𝕜 (expLaw D.U') 0) (V : FormSp 𝕜 (expLaw D.potential) p)
    (hV : ∀ᵐ q ∂expLaw D.potential, ∀ I : Idx ι n p,
      (∀ k, (I k).1 ∈ Set.range D.s) → (V : Config ι n → Arr 𝕜 ι n p) q I = 0) :
    ⟪scalarForm D.data A B, V⟫_𝕜 = 0 := by
  obtain ⟨W, _, _, hW⟩ := (Bg.FieldClass.proof 𝕜 κ n p (expLaw D.U)).2.2 A
  obtain ⟨W', _, _, hW'⟩ := (Bg.FieldClass.proof 𝕜 κ' n 0 (expLaw D.U')).2.2 B
  have h := scalarForm_class D.data A B W W' hW hW'
  change ⟪(scalarForm D.data A B).val, V.val⟫_𝕜 = 0
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [h, hV] with q hq hv
  rw [show (scalarForm D.data A B).val q = _ from hq, PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro I _
  by_cases hi : ∀ k, (I k).1 ∈ Set.range D.s
  · have hz := hv I hi
    change V.val q I = 0 at hz
    rw [RCLike.inner_apply, hz, zero_mul]
  · push Not at hi
    have hz := extendSlots_zero (W (q ∘ D.s)) hi
    simp [arr, SeparateSystem.data, hz, RCLike.inner_apply]

/-- Moving a codifferential of the first factor to the exterior derivative of the test. -/
theorem wedge_smooth_adjoint (a : Smooth 𝕜 κ n (p + 1)) (b : Smooth 𝕜 κ' n 1) (v : ℝ)
    (V : FormSp 𝕜 (expLaw D.potential) (p + 1))
    (T : FormSp 𝕜 (expLaw D.potential) (p + 1 + 1))
    (hT : WithLp.toLp 2 (V, T) ∈ extGraph 𝕜 (expLaw D.potential) (fun _ => v) (p + 1))
    (hV : ∀ᵐ q ∂expLaw D.potential, ∀ I : Idx ι n (p + 1),
      (∀ k, (I k).1 ∈ Set.range D.s) → (V : Config ι n → Arr 𝕜 ι n (p + 1)) q I = 0) :
    ⟪wedgeForm D.data (cls (expLaw D.U) (a.codiff D.U (fun _ => v)))
      (cls (expLaw D.U') b.val), V⟫_𝕜 =
      -⟪wedgeForm D.data (cls (expLaw D.U) a.val) (cls (expLaw D.U') b.val), T⟫_𝕜 := by
  have h := (Bg.SmoothFormCodiff.proof 𝕜 ι n (p + 1) D.potential D.potential_smooth
    (fun _ => v) (wedgeLeft (pull D.t b) (pull D.s a))).2 _ hT
  change ⟪cls (expLaw D.potential) _, V⟫_𝕜 = ⟪cls (expLaw D.potential) _, T⟫_𝕜 at h
  have he : wedgeForm D.data (cls (expLaw D.U) a.val) (cls (expLaw D.U') b.val) =
      cls (expLaw D.potential) (wedgeLeft (pull D.t b) (pull D.s a)).val :=
    wedgeForm_smooth D.data a b
  rw [wedge_codiff_class D, ← he, inner_sub_left,
    scalarForm_orthogonal D _ _ V hV, zero_sub] at h
  linear_combination -h

/-- The scalar factor is unchanged by the adjunction. -/
theorem scalar_smooth_adjoint (a : Smooth 𝕜 κ n (p + 1)) (b : Smooth 𝕜 κ' n 0) (v : ℝ)
    (V : FormSp 𝕜 (expLaw D.potential) p)
    (T : FormSp 𝕜 (expLaw D.potential) (p + 1))
    (hT : WithLp.toLp 2 (V, T) ∈ extGraph 𝕜 (expLaw D.potential) (fun _ => v) p) :
    ⟪scalarForm D.data (cls (expLaw D.U) (a.codiff D.U (fun _ => v)))
      (cls (expLaw D.U') b.val), V⟫_𝕜 =
      ⟪scalarForm D.data (cls (expLaw D.U) a.val) (cls (expLaw D.U') b.val), T⟫_𝕜 := by
  have h := (Bg.SmoothFormCodiff.proof 𝕜 ι n p D.potential D.potential_smooth
    (fun _ => v) (scalarProduct (pull D.s a) (pull D.t b))).2 _ hT
  change ⟪cls (expLaw D.potential) _, V⟫_𝕜 = ⟪cls (expLaw D.potential) _, T⟫_𝕜 at h
  have he : scalarForm D.data (cls (expLaw D.U) a.val) (cls (expLaw D.U') b.val) =
      cls (expLaw D.potential) (scalarProduct (pull D.s a) (pull D.t b)).val :=
    scalarForm_smooth D.data a b
  rwa [scalar_codiff_class D, ← he] at h

end SigmaModel.FormCalc.TwoRotations
