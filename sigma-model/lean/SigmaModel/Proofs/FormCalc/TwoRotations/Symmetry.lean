module

public import SigmaModel.Proofs.FormCalc.TwoRotations.GraphProducts
public import SigmaModel.Statements.FormCalc.TwoLabels
import SigmaModel.Proofs.Bg.Forms.Classes.FieldClass

/-!
# Identifying the product classes and reversing the factors
TwoRotations and RotationScore (L4836, L5928).
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.FormCalc.TwoRotations

variable {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']
  {𝕜 : Type} [RCLike 𝕜] {n p : ℕ}

theorem form_eq_of_class {ν : Measure (Config ι n)} {A B : FormSp 𝕜 ν p}
    {W : Config ι n → Idx ι n p → 𝕜} (hA : IsClass A W) (hB : IsClass B W) : A = B := by
  apply Subtype.ext
  exact Lp.ext (hA.trans hB.symm)

theorem cls_of_class {ν : Measure (Config ι n)} {A : FormSp 𝕜 ν p}
    {W : Config ι n → Idx ι n p → 𝕜} (hA : IsClass A W) : cls ν W = A := by
  apply form_eq_of_class _ hA
  apply (Bg.FieldClass.proof 𝕜 ι n p ν).1
  · exact (Lp.memLp A.val).ae_eq hA
  · filter_upwards [hA, A.property] with q hq hm using hq ▸ hm

theorem class_neg {ν : Measure (Config ι n)} {A : FormSp 𝕜 ν p}
    {W : Config ι n → Idx ι n p → 𝕜} (hA : IsClass A W) :
    IsClass (-A) (fun q I => -W q I) := by
  filter_upwards [hA, Lp.coeFn_neg A.val] with q hq hn
  change (-A).val q = _
  rw [show (-A).val = -A.val from rfl, hn, Pi.neg_apply, hq]
  apply PiLp.ext
  intro I
  simp [arr, PiLp.neg_apply]

omit [Fintype ι] in
theorem extendOne_eq_slots {s : κ → ι} (hs : Function.Injective s)
    (W : Idx κ n 1 → 𝕜) (I : Idx ι n 1) :
    extendOne s W (I 0) = extendSlots s W I := by
  have he : ∀ k : Fin 1, I k = I 0 := fun k => congrArg I (Subsingleton.elim _ _)
  by_cases h : (I 0).1 ∈ Set.range s
  · obtain ⟨x, hx⟩ := h
    let J : Idx κ n 1 := fun _ => (x, (I 0).2)
    have hI : slotMap s J = I := by
      funext k
      change (s x, (I 0).2) = I k
      rw [he k, hx]
    rw [← hI, extendSlots_apply hs]
    unfold extendOne
    have hinj : Function.Injective (Prod.map s (id : Fin n → Fin n)) :=
      hs.prodMap Function.injective_id
    exact hinj.extend_apply _ _ (J 0)
  · rw [extendSlots_zero W ⟨0, h⟩]
    unfold extendOne
    apply Function.extend_apply'
    rintro ⟨b, hb⟩
    exact h ⟨b.1, congrArg Prod.fst hb⟩

omit [Fintype ι] [Fintype κ] [Fintype κ'] in
theorem insertOne_one (s : κ → ι) (t : κ' → ι)
    (A : Idx κ n 1 → 𝕜) (B : Idx κ' n 1 → 𝕜) (I : Idx ι n 2) :
    insertOne s t A B I =
      extendSlots t B (fun _ => I 0) * extendSlots s A (fun _ => I 1) -
      extendSlots t B (fun _ => I 1) * extendSlots s A (fun _ => I 0) := by
  rw [insertOne, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul,
    ← sub_eq_add_neg]
  have h0 : I ∘ (0 : Fin 2).succAbove = fun _ : Fin 1 => I 1 :=
    funext fun k => by fin_cases k; rfl
  have h1 : I ∘ (1 : Fin 2).succAbove = fun _ : Fin 1 => I 0 :=
    funext fun k => by fin_cases k; rfl
  rw [h0, h1]

omit [Fintype ι] in
theorem insertOne_wedgeArr (s : κ → ι) (t : κ' → ι) (hs : Function.Injective s)
    (ht : Function.Injective t) (A : Idx κ n 1 → 𝕜) (B : Idx κ' n 1 → 𝕜) (I : Idx ι n 2) :
    wedgeArr (extendOne s A) (extendOne t B) I = -insertOne s t A B I := by
  rw [insertOne_one]
  simp only [wedgeArr, Bg.wedgeCoeffs]
  rw [extendOne_eq_slots hs A (fun _ => I 0), extendOne_eq_slots hs A (fun _ => I 1),
    extendOne_eq_slots ht B (fun _ => I 0), extendOne_eq_slots ht B (fun _ => I 1)]
  ring

variable (D : SeparateSystem (ι := ι) (κ := κ) (κ' := κ') (n := n))

/-- Reversing the factors of a wedge of one-forms negates the class. -/
theorem wedge_swap (A : FormSp 𝕜 (expLaw D.U) 1) (B : FormSp 𝕜 (expLaw D.U') 1) :
    wedgeForm D.swap.data B A = -wedgeForm D.data A B := by
  obtain ⟨W, _, _, hW⟩ := (Bg.FieldClass.proof 𝕜 κ n 1 (expLaw D.U)).2.2 A
  obtain ⟨W', _, _, hW'⟩ := (Bg.FieldClass.proof 𝕜 κ' n 1 (expLaw D.U')).2.2 B
  have h₁ := wedgeForm_class D.swap.data B A W' W hW' hW
  have h₂ := class_neg (wedgeForm_class D.data A B W W' hW hW')
  apply form_eq_of_class h₁
  have he : (fun q I => -insertOne D.s D.t (W (q ∘ D.s)) (W' (q ∘ D.t)) I) =
      fun q I => insertOne D.t D.s (W' (q ∘ D.t)) (W (q ∘ D.s)) I := by
    funext q I
    rw [insertOne_one, insertOne_one]
    ring
  exact he ▸ h₂

/-- The wedge with a zero-form in the first factor multiplies the appended one-form. -/
theorem wedge_zero_swap (A : FormSp 𝕜 (expLaw D.U) 1) (B : FormSp 𝕜 (expLaw D.U') 0) :
    wedgeForm D.swap.data B A = scalarForm D.data A B := by
  obtain ⟨W, _, _, hW⟩ := (Bg.FieldClass.proof 𝕜 κ n 1 (expLaw D.U)).2.2 A
  obtain ⟨W', _, _, hW'⟩ := (Bg.FieldClass.proof 𝕜 κ' n 0 (expLaw D.U')).2.2 B
  have h₁ := wedgeForm_class D.swap.data B A W' W hW' hW
  have h₂ := scalarForm_class D.data A B W W' hW hW'
  apply form_eq_of_class h₁
  have he : (fun q I => W' (q ∘ D.t) default * extendSlots D.s (W (q ∘ D.s)) I) =
      fun q I => insertOne D.t D.s (W' (q ∘ D.t)) (W (q ∘ D.s)) I := by
    funext q I
    rw [insertOne, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_mul]
    rw [Subsingleton.elim (I ∘ (0 : Fin 1).succAbove) (slotMap D.t default),
      extendSlots_apply D.ht]
    have hI : (fun _ : Fin 1 => I 0) = I := funext fun k => congrArg I (Subsingleton.elim _ _)
    rw [hI, mul_comm]
  exact he ▸ h₂

end SigmaModel.FormCalc.TwoRotations
