module

public import YMFlow.M2.Proofs.Curls.Lsum
public import YMFlow.Defs.Lattice
import YMFlow.Lib.Misc.Misc01

/-!
# l.curls, one slot: cubes, the boundary, the Koszul homotopy (06:387-401)

A cube of `ℤ⁴` is `(x, S)`, `S` the set of its directions; `bd` is the boundary on chains
(`(bd w)(x,T) = Σ_{β∉T} sgn(β,T) (w(x-e_β, T∪β) - w(x, T∪β))`, the contraction with `h`), `R a` the
restriction `k_a = 0`, `Dl α` the division by `e^{ik_α}-1`, `Wd α` the wedge with `e_α`, `Pk a` the
restriction `k_0 = ⋯ = k_{a-1} = 0`, and `Qh = Σ_α Wd α ∘ Dl α ∘ Pk α` the homotopy of 06:389, centred at
the origin. Main result: `bd (Qh w) + Qh (bd w) = w - Pk 4 w` for summable `w`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.Curls

open YMFlow

/-- A cube of `ℤ⁴`: its lowest corner and its directions. -/
abbrev Cell := Pt ℤ × Finset Dir

/-- `sgn(β,T) = (-1)^{#{γ ∈ T : γ < β}}`. -/
def sgn (β : Dir) (T : Finset Dir) : ℝ := (-1) ^ (T.filter (· < β)).card

theorem sgn_mul_self (β : Dir) (T : Finset Dir) : sgn β T * sgn β T = 1 := by
  unfold sgn; rw [← pow_add, ← two_mul, pow_mul]; simp

theorem sgn_insert {β β' : Dir} {T : Finset Dir} (h : β' ∉ T) :
    sgn β (insert β' T) = (if β' < β then -1 else 1) * sgn β T := by
  unfold sgn
  rw [Finset.filter_insert]
  split_ifs with hlt
  · rw [Finset.card_insert_of_notMem (by simp [h]), pow_succ]; ring
  · ring

theorem sub_unit_apply_ne {x : Pt ℤ} {β a : Dir} (h : a ≠ β) : (x - unit β : Pt ℤ) a = x a := by
  simp [Lib.Misc.unit_apply, h]

theorem update_sub_unit {x : Pt ℤ} {β a : Dir} (h : a ≠ β) (j : ℤ) :
    Function.update (x - unit β) a j = Function.update x a j - unit β := by
  funext b
  by_cases hb : b = a
  · subst hb; simp [Lib.Misc.unit_apply, h]
  · simp [Function.update_of_ne hb]

theorem update_sub_unit_self (x : Pt ℤ) (a : Dir) (j : ℤ) :
    Function.update x a j - unit a = Function.update x a (j - 1) := by
  funext b
  by_cases hb : b = a
  · subst hb; simp [Lib.Misc.unit_apply]
  · simp [Lib.Misc.unit_apply, hb]

theorem lsum_add_fun {ι : Type} (f g : ι → ℝ) : lsum ι (fun j => f j + g j) = lsum ι f + lsum ι g :=
  map_add (lsum ι) f g

theorem lsum_mul_fun {ι : Type} (a : ℝ) (f : ι → ℝ) : lsum ι (fun j => a * f j) = a * lsum ι f :=
  map_smul (lsum ι) a f

theorem lsum_sub_fun {ι : Type} (f g : ι → ℝ) : lsum ι (fun j => f j - g j) = lsum ι f - lsum ι g :=
  map_sub (lsum ι) f g

theorem lsum_sum_fun {ι κ : Type} (s : Finset κ) (f : κ → ι → ℝ) :
    lsum ι (fun j => ∑ b ∈ s, f b j) = ∑ b ∈ s, lsum ι (f b) := by
  rw [← map_sum]; congr 1; funext j; simp

theorem lsum_zero_fun {ι : Type} : lsum ι (fun _ => 0) = 0 := map_zero (lsum ι)

theorem hl_smul (a : ℤ) (f : ℤ → ℝ) (c : ℝ) : hl a (fun j => c * f j) = c * hl a f := by
  have := hl_linear a f f c 0
  simpa using this

theorem hl_add (a : ℤ) (f g : ℤ → ℝ) : hl a (fun j => f j + g j) = hl a f + hl a g := by
  have := hl_linear a f g 1 1
  simpa using this

theorem hl_zero (a : ℤ) : hl a (fun _ => 0) = 0 := by
  have := hl_smul a (fun _ => 0) 0
  simpa using this

/-! ## The operators -/

/-- One term of the boundary: the contraction in the direction `β`. -/
def bdβ (β : Dir) : (Cell → ℝ) →ₗ[ℝ] (Cell → ℝ) where
  toFun w c := if β ∈ c.2 then 0 else
    sgn β c.2 * (w (c.1 - unit β, insert β c.2) - w (c.1, insert β c.2))
  map_add' w v := by funext c; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' a w := by funext c; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- The boundary `bd = Σ_β bdβ β` (the contraction with `h(k)`). -/
def bd : (Cell → ℝ) →ₗ[ℝ] (Cell → ℝ) := ∑ β : Dir, bdβ β

theorem bdβ_apply (β : Dir) (w : Cell → ℝ) (c : Cell) : bdβ β w c = if β ∈ c.2 then 0 else
    sgn β c.2 * (w (c.1 - unit β, insert β c.2) - w (c.1, insert β c.2)) := rfl

theorem bd_eq_sum (w : Cell → ℝ) : bd w = ∑ β : Dir, bdβ β w := LinearMap.sum_apply _ _ _

theorem bd_apply (w : Cell → ℝ) (c : Cell) : bd w c = ∑ β : Dir, bdβ β w c := by
  rw [bd_eq_sum, Finset.sum_apply]

/-- The restriction `k_a = 0`: the sum over the line in the direction `a`, put at `x_a = 0`, on the
components without `e_a`. -/
def R (a : Dir) : (Cell → ℝ) →ₗ[ℝ] (Cell → ℝ) where
  toFun w c := if c.1 a = 0 ∧ a ∉ c.2 then lsum ℤ (fun j => w (Function.update c.1 a j, c.2)) else 0
  map_add' w v := by
    funext c; simp only [Pi.add_apply]; split_ifs
    · exact lsum_add_fun _ _
    · ring
  map_smul' a w := by
    funext c; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs
    · exact lsum_mul_fun _ _
    · ring

theorem R_apply (a : Dir) (w : Cell → ℝ) (c : Cell) : R a w c =
    if c.1 a = 0 ∧ a ∉ c.2 then lsum ℤ (fun j => w (Function.update c.1 a j, c.2)) else 0 := rfl

/-- The division by `e^{ik_α} - 1` (06:389), on each line in the direction `α`. -/
def Dl (α : Dir) : (Cell → ℝ) →ₗ[ℝ] (Cell → ℝ) where
  toFun g c := hl (c.1 α) (fun j => g (Function.update c.1 α j, c.2))
  map_add' w v := by funext c; exact hl_add _ _ _
  map_smul' a w := by funext c; exact hl_smul _ _ _

theorem Dl_apply (α : Dir) (g : Cell → ℝ) (c : Cell) :
    Dl α g c = hl (c.1 α) (fun j => g (Function.update c.1 α j, c.2)) := rfl

/-- The wedge with `e_α`. -/
def Wd (α : Dir) : (Cell → ℝ) →ₗ[ℝ] (Cell → ℝ) where
  toFun g c := if α ∈ c.2 then sgn α (c.2.erase α) * g (c.1, c.2.erase α) else 0
  map_add' w v := by funext c; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' a w := by funext c; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

theorem Wd_apply (α : Dir) (g : Cell → ℝ) (c : Cell) :
    Wd α g c = if α ∈ c.2 then sgn α (c.2.erase α) * g (c.1, c.2.erase α) else 0 := rfl

/-- `Pk a` is the restriction `k_0 = ⋯ = k_{a-1} = 0` (06:387, `u^{(a)}`). -/
def Pk : ℕ → (Cell → ℝ) →ₗ[ℝ] (Cell → ℝ)
  | 0 => LinearMap.id
  | a + 1 => if h : a < 4 then R ⟨a, h⟩ ∘ₗ Pk a else Pk a

/-- The homotopy `Q = Σ_α e_α ∧ D_α u^{(α)}` (06:389), centred at the origin. -/
def Qh : (Cell → ℝ) →ₗ[ℝ] (Cell → ℝ) := ∑ α : Dir, Wd α ∘ₗ Dl α ∘ₗ Pk α.val

theorem Pk_succ (a : Dir) : Pk (a.val + 1) = R a ∘ₗ Pk a.val := by
  simp [Pk, a.isLt]

theorem Qh_eq_sum (w : Cell → ℝ) : Qh w = ∑ α : Dir, Wd α (Dl α (Pk α.val w)) :=
  LinearMap.sum_apply _ _ _

theorem Qh_apply (w : Cell → ℝ) (c : Cell) : Qh w c = ∑ α : Dir, Wd α (Dl α (Pk α.val w)) c := by
  rw [Qh_eq_sum, Finset.sum_apply]

/-! ## Summability -/

theorem summable_iff_enorm {ι : Type} (v : ι → ℝ) : Summable v ↔ ∑' i, ‖v i‖ₑ ≠ ⊤ := by
  rw [tsum_enorm_ne_top_iff_summable_norm]
  simp only [Real.norm_eq_abs]
  exact summable_abs_iff.symm

/-- A sum over the cubes where a map is injective on the relevant cubes. -/
theorem tsum_ite_comp_le {ι κ : Type} (p : ι → Prop) [DecidablePred p] (m : ι → κ)
    (hm : ∀ a b, p a → p b → m a = m b → a = b) (g : κ → ℝ≥0∞) :
    ∑' a, (if p a then g (m a) else 0) ≤ ∑' b, g b := by
  have e1 : (fun a => if p a then g (m a) else 0) = Set.indicator {a | p a} (fun a => g (m a)) := by
    funext a; simp [Set.indicator]
  rw [e1, ← tsum_subtype]
  exact ENNReal.tsum_comp_le_tsum_of_injective (f := fun a : {a | p a} => m a)
    (fun a b h => Subtype.ext (hm a b a.2 b.2 h)) g

theorem tsum_cell (g : Cell → ℝ≥0∞) : ∑' c : Cell, g c = ∑' x : Pt ℤ, ∑' S : Finset Dir, g (x, S) :=
  ENNReal.tsum_prod'

theorem summable_line {v : Cell → ℝ} (hv : Summable v) (x : Pt ℤ) (a : Dir) (S : Finset Dir) :
    Summable fun j : ℤ => v (Function.update x a j, S) := by
  refine hv.comp_injective (i := fun j : ℤ => (Function.update x a j, S)) fun j j' h => ?_
  have := congrArg (fun c : Cell => c.1 a) h
  simpa using this

theorem summable_R {v : Cell → ℝ} (hv : Summable v) (a : Dir) : Summable (R a v) := by
  rw [summable_iff_enorm] at hv ⊢
  refine ne_top_of_le_ne_top hv ?_
  rw [tsum_cell, tsum_cell, ENNReal.tsum_comm, ENNReal.tsum_comm (f := fun x S => ‖v (x, S)‖ₑ)]
  refine ENNReal.tsum_le_tsum fun S => ?_
  calc ∑' x : Pt ℤ, ‖R a v (x, S)‖ₑ
      ≤ ∑' x : Pt ℤ, (if x a = 0 then ∑' j : ℤ, ‖v (Function.update x a j, S)‖ₑ else 0) := by
        refine ENNReal.tsum_le_tsum fun x => ?_
        rw [R_apply]
        split_ifs with h1 h2 h2
        · exact enorm_lsum_le _
        · exact absurd h1.1 h2
        · simp
        · simp
    _ = ∑' x : Pt ℤ, ‖v (x, S)‖ₑ := tsum_upd_enn a 0 (fun x => ‖v (x, S)‖ₑ)

theorem summable_Pk {w : Cell → ℝ} (hw : Summable w) : ∀ a, Summable (Pk a w)
  | 0 => hw
  | a + 1 => by
    unfold Pk
    split_ifs with h
    · exact summable_R (summable_Pk hw a) _
    · exact summable_Pk hw a

theorem summable_bdβ {v : Cell → ℝ} (hv : Summable v) (β : Dir) : Summable (bdβ β v) := by
  have hv' := hv
  rw [summable_iff_enorm] at hv ⊢
  have hinj : ∀ (y : Pt ℤ), ∀ a b : Cell, β ∉ a.2 → β ∉ b.2 →
      (a.1 + y, insert β a.2) = (b.1 + y, insert β b.2) → a = b := by
    intro y a b ha hb h
    simp only [Prod.mk.injEq, add_left_inj] at h
    refine Prod.ext h.1 ?_
    rw [← Finset.erase_insert ha, ← Finset.erase_insert hb, h.2]
  have h1 := tsum_ite_comp_le (fun c : Cell => β ∉ c.2) (fun c => (c.1 + -unit β, insert β c.2))
    (hinj (-unit β)) (fun c => ‖v c‖ₑ)
  have h2 := tsum_ite_comp_le (fun c : Cell => β ∉ c.2) (fun c => (c.1 + 0, insert β c.2))
    (hinj 0) (fun c => ‖v c‖ₑ)
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hv, hv⟩) ?_
  refine le_trans ?_ (add_le_add h1 h2)
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun c => ?_
  rw [bdβ_apply]
  split_ifs with h
  · simp
  · simp only [add_zero, ← sub_eq_add_neg]
    rcases neg_one_pow_eq_or ℝ (c.2.filter (· < β)).card with hs | hs
    · rw [sgn, hs, one_mul]; exact enorm_sub_le
    · rw [sgn, hs, neg_one_mul, enorm_neg]; exact enorm_sub_le

theorem summable_bd {v : Cell → ℝ} (hv : Summable v) : Summable (bd v) := by
  have : bd v = fun c => ∑ β : Dir, bdβ β v c := funext (bd_apply v)
  rw [this]
  exact summable_sum fun β _ => summable_bdβ hv β

end YMFlow.M2.Proofs.Curls
