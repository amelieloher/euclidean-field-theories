module

public import SigmaModel.Proofs.FormCalc.TwoRotations.ClosedAdjunction
public import SigmaModel.Proofs.FormCalc.TwoRotations.Symmetry
public import SigmaModel.Proofs.FormCalc.TwoRotations.ResidualScales

/-!
# Both one-factor pairing bounds
For TwoRotations and RotationScore (L4836–L4847 and L5935–L5938).
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.FormCalc.TwoRotations

open Bg

variable {𝕜 ι κ κ' : Type} [RCLike 𝕜] [Fintype ι] [Fintype κ] [Fintype κ'] {n : ℕ}

private def pairHom {E F H : Type*} [AddCommGroup E] [AddCommGroup F]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (P : E → F → H)
    (hl : ∀ a a' b, P (a + a') b = P a b + P a' b)
    (hr : ∀ a b b', P a (b + b') = P a b + P a b') (V : H) : E →+ F →+ 𝕜 :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => ⟪P a b, V⟫_𝕜)
    (fun b b' => by rw [hr, inner_add_left])) (fun a a' => by
      ext b
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, hl, inner_add_left])

private theorem inner_bound {E F H : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (P : E → F → H)
    (hP : ∀ a b, ‖P a b‖ = ‖a‖ * ‖b‖)
    (a : E) (b : F) (V : H) {e : ℝ} (he : ‖V‖ ≤ e) :
    ‖⟪P a b, V⟫_𝕜‖ ≤ ‖a‖ * ‖b‖ * e := by
  exact (norm_inner_le_norm _ _).trans (by rw [hP]; gcongr)

variable (D : SeparateSystem (ι := ι) (κ := κ) (κ' := κ') (n := n))

/-- Pairing of two rotations with a mixed-label Hodge test. -/
noncomputable def wedgePairing (hn : 2 ≤ n) (v : ℝ)
    (V : WithLp 2 (FormSp 𝕜 (expLaw D.potential) 2 × PairSp 𝕜 (expLaw D.potential) 1))
    (hV : V ∈ hodgeGraph 𝕜 (expLaw D.potential) (fun _ => v) 1)
    (hsupp : ∀ᵐ q ∂expLaw D.potential, ∀ I : Idx ι n 2,
      ((I 0).1 ∈ Set.range D.s ↔ (I 1).1 ∈ Set.range D.s) →
      (V.fst : Config ι n → Arr 𝕜 ι n 2) q I = 0) :
    ResidualPairing (extGraph 𝕜 (expLaw D.U) (fun _ => v) 1)
      (extGraph 𝕜 (expLaw D.U') (fun _ => v) 1) ‖V‖ where
  pair := pairHom (wedgeForm D.data) (wedgeForm_add_left D.data)
    (wedgeForm_add_right D.data) V.fst
  plain x y := inner_bound (wedgeForm D.data) (wedgeForm_norm D.data) x y V.fst
    (WithLp.norm_fst_le _ V)
  left x y t ht := by
    have hT : WithLp.toLp 2 (V.fst, V.snd.snd) ∈
        extGraph 𝕜 (expLaw D.potential) (fun _ => v) 2 :=
      hV.2
    have hS : ∀ᵐ q ∂expLaw D.potential, ∀ I : Idx ι n 2,
        (∀ k, (I k).1 ∈ Set.range D.s) → (V.fst : Config ι n → Arr 𝕜 ι n 2) q I = 0 := by
      filter_upwards [hsupp] with q hq I hI
      exact hq I ⟨fun _ => hI 1, fun _ => hI 0⟩
    change ‖⟪wedgeForm D.data x y, V.fst⟫_𝕜‖ ≤ _
    rw [wedge_adjoint D hn v t x ht y V.fst V.snd.snd hT hS, norm_neg]
    exact inner_bound (wedgeForm D.data) (wedgeForm_norm D.data) t y V.snd.snd
      ((WithLp.norm_snd_le _ V.snd).trans (WithLp.norm_snd_le _ V))
  right x y t ht := by
    have hT : WithLp.toLp 2 (V.fst, V.snd.snd) ∈
        extGraph 𝕜 (expLaw D.potential) (fun _ => v) 2 :=
      hV.2
    have hS : ∀ᵐ q ∂expLaw D.potential, ∀ I : Idx ι n 2,
        (∀ k, (I k).1 ∈ Set.range D.t) → (V.fst : Config ι n → Arr 𝕜 ι n 2) q I = 0 := by
      filter_upwards [hsupp] with q hq I hI
      exact hq I ⟨fun h => False.elim (Set.disjoint_left.mp D.compl.disjoint h (hI 0)),
        fun h => False.elim (Set.disjoint_left.mp D.compl.disjoint h (hI 1))⟩
    have he := wedge_adjoint D.swap hn v t y ht x V.fst V.snd.snd hT hS
    rw [wedge_swap D x y] at he
    change ⟪-wedgeForm D.data x y, V.fst⟫_𝕜 =
      -⟪(wedgeForm D.swap.data t x : FormSp 𝕜 (expLaw D.potential) 3), V.snd.snd⟫_𝕜 at he
    rw [inner_neg_left] at he
    have he' : ⟪wedgeForm D.data x y, V.fst⟫_𝕜 =
        ⟪wedgeForm D.swap.data t x, V.snd.snd⟫_𝕜 := neg_inj.mp he
    change ‖⟪wedgeForm D.data x y, V.fst⟫_𝕜‖ ≤ _
    rw [he', mul_comm ‖x‖]
    exact inner_bound (wedgeForm D.swap.data) (wedgeForm_norm D.swap.data) t x V.snd.snd
      ((WithLp.norm_snd_le _ V.snd).trans (WithLp.norm_snd_le _ V))

/-- Pairing of a rotation and a scalar score, tested on the rotation's region. -/
noncomputable def scorePairing (hn : 2 ≤ n) (v : ℝ)
    (V : WithLp 2 (FormSp 𝕜 (expLaw D.potential) 1 × PairSp 𝕜 (expLaw D.potential) 0))
    (hV : V ∈ hodgeGraph 𝕜 (expLaw D.potential) (fun _ => v) 0)
    (hsupp : ∀ᵐ q ∂expLaw D.potential, ∀ I : Idx ι n 1,
      (I 0).1 ∈ Set.range D.t → (V.fst : Config ι n → Arr 𝕜 ι n 1) q I = 0) :
    ResidualPairing (extGraph 𝕜 (expLaw D.U) (fun _ => v) 1)
      (extGraph 𝕜 (expLaw D.U') (fun _ => v) 0) ‖V‖ where
  pair := pairHom (scalarForm D.data) (scalarForm_add_left D.data)
    (scalarForm_add_right D.data) V.fst
  plain x y := inner_bound (scalarForm D.data) (scalarForm_norm D.data) x y V.fst
    (WithLp.norm_fst_le _ V)
  left x y t ht := by
    have hT : WithLp.toLp 2 (V.fst, V.snd.snd) ∈
        extGraph 𝕜 (expLaw D.potential) (fun _ => v) 1 :=
      hV.2
    change ‖⟪scalarForm D.data x y, V.fst⟫_𝕜‖ ≤ _
    rw [scalar_adjoint D hn v t x ht y V.fst V.snd.snd hT]
    exact inner_bound (scalarForm D.data) (scalarForm_norm D.data) t y V.snd.snd
      ((WithLp.norm_snd_le _ V.snd).trans (WithLp.norm_snd_le _ V))
  right x y t ht := by
    have hT : WithLp.toLp 2 (V.fst, V.snd.snd) ∈
        extGraph 𝕜 (expLaw D.potential) (fun _ => v) 1 :=
      hV.2
    have hS : ∀ᵐ q ∂expLaw D.potential, ∀ I : Idx ι n 1,
        (∀ k, (I k).1 ∈ Set.range D.t) → (V.fst : Config ι n → Arr 𝕜 ι n 1) q I = 0 := by
      filter_upwards [hsupp] with q hq I hI
      exact hq I (hI 0)
    have he := wedge_adjoint D.swap hn v t y ht x V.fst V.snd.snd hT hS
    rw [wedge_zero_swap D x y] at he
    change ⟪scalarForm D.data x y, V.fst⟫_𝕜 =
      -⟪(wedgeForm D.swap.data t x : FormSp 𝕜 (expLaw D.potential) 2), V.snd.snd⟫_𝕜 at he
    change ‖⟪scalarForm D.data x y, V.fst⟫_𝕜‖ ≤ _
    rw [he, norm_neg, mul_comm ‖x‖]
    exact inner_bound (wedgeForm D.swap.data) (wedgeForm_norm D.swap.data) t x V.snd.snd
      ((WithLp.norm_snd_le _ V.snd).trans (WithLp.norm_snd_le _ V))

theorem wedgePairing_apply (hn : 2 ≤ n) (v : ℝ)
    (V : WithLp 2 (FormSp 𝕜 (expLaw D.potential) 2 × PairSp 𝕜 (expLaw D.potential) 1))
    (hV) (hsupp) (x : FormSp 𝕜 (expLaw D.U) 1) (y : FormSp 𝕜 (expLaw D.U') 1) :
    (wedgePairing D hn v V hV hsupp).pair x y = ⟪wedgeForm D.data x y, V.fst⟫_𝕜 := by
  rw [wedgePairing]
  unfold pairHom
  rfl

theorem scorePairing_apply (hn : 2 ≤ n) (v : ℝ)
    (V : WithLp 2 (FormSp 𝕜 (expLaw D.potential) 1 × PairSp 𝕜 (expLaw D.potential) 0))
    (hV) (hsupp) (x : FormSp 𝕜 (expLaw D.U) 1) (y : FormSp 𝕜 (expLaw D.U') 0) :
    (scorePairing D hn v V hV hsupp).pair x y = ⟪scalarForm D.data x y, V.fst⟫_𝕜 := by
  rw [scorePairing]
  unfold pairHom
  rfl

end SigmaModel.FormCalc.TwoRotations
