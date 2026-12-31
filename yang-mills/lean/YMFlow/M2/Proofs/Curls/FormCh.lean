module

public import YMFlow.M2.Proofs.Curls.Expand
public import YMFlow.M2.Proofs.Curls.NormOps
public import YMFlow.M1.Defs.Nodes

/-!
# l.curls: the chain of a form

For fixed elements `X_s` of the Lie algebra, a form `F` of degree `n` is the chain `toCh F Xs` of `n`
slots, `F(e_1,…,e_n)[Xs]` at the cubes of links and zero elsewhere. It is translation invariant if `F`
is, closed in every slot if `F` vanishes on gradients, and good if `‖F‖_ν < ∞`.
(`evalFin_*` and `gradFin_single` are copied, with small changes, from the M2 proof of x.quadeven,
`Proofs/QuadEven/Grad.lean`.)
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Curls

open YMFlow

variable {N : ℕ}

/-- The direction of a cube of degree one. -/
def idx (S : Finset Dir) : Dir := if h : ∃ a, S = {a} then h.choose else 0

theorem idx_single (a : Dir) : idx {a} = a := by
  have h : ∃ a', ({a} : Finset Dir) = {a'} := ⟨a, rfl⟩
  rw [idx, dif_pos h]
  exact (Finset.singleton_inj.1 h.choose_spec).symm

/-- The link of a cube of degree one. -/
def linkOf (c : Cell) : Link ℤ := (c.1, idx c.2)

theorem linkOf_lc (e : Link ℤ) : linkOf (lc e) = e := by
  simp [linkOf, lc, idx_single]

theorem lc_linkOf {c : Cell} (h : ∃ a, c.2 = {a}) : lc (linkOf c) = c := by
  obtain ⟨a, ha⟩ := h
  simp only [lc, linkOf, ha, idx_single]
  exact Prod.ext rfl ha.symm

/-- The chain of a form. -/
def toCh {n : ℕ} (F : Form N n) (Xs : Fin n → Lie N) : Ch n := fun cs =>
  if ∀ s, ∃ a, (cs s).2 = {a} then F (fun s => linkOf (cs s)) Xs else 0

theorem toCh_lc {n : ℕ} (F : Form N n) (Xs : Fin n → Lie N) (es : Fin n → Link ℤ) :
    toCh F Xs (fun s => lc (es s)) = F es Xs := by
  rw [toCh, if_pos fun s => ⟨(es s).2, rfl⟩]
  simp only [linkOf_lc]

theorem degSupp_toCh {n : ℕ} (F : Form N n) (Xs : Fin n → Lie N) (s : Fin n) :
    DegSupp (toCh F Xs) s 1 := by
  intro cs h
  rw [toCh] at h
  split_ifs at h with h1
  · obtain ⟨a, ha⟩ := h1 s; rw [ha]; rfl
  · exact absurd rfl h

theorem TI_toCh {n : ℕ} {F : Form N n} (hF : F.TransInv) (Xs : Fin n → Lie N) : TI (toCh F Xs) := by
  intro z cs
  simp only [toCh, tau, shiftC]
  split_ifs
  · exact congrFun (congrArg DFunLike.coe (hF z (fun s => linkOf (cs s)))) Xs
  · rfl

/-! ## Linearity -/

theorem toCh_add {n : ℕ} (F G : Form N n) (Xs : Fin n → Lie N) :
    toCh (F + G) Xs = toCh F Xs + toCh G Xs := by
  funext cs; simp only [toCh, Pi.add_apply]; split_ifs <;> simp

theorem toCh_smul {n : ℕ} (c : ℝ) (F : Form N n) (Xs : Fin n → Lie N) :
    toCh (c • F) Xs = c • toCh F Xs := by
  funext cs; simp only [toCh, Pi.smul_apply]; split_ifs <;> simp

theorem toCh_update_add {n : ℕ} (F : Form N n) (Xs : Fin n → Lie N) (s : Fin n) (X Y : Lie N) :
    toCh F (Function.update Xs s (X + Y)) =
      toCh F (Function.update Xs s X) + toCh F (Function.update Xs s Y) := by
  funext cs; simp only [toCh, Pi.add_apply]; split_ifs
  · exact (F _).map_update_add _ _ _ _
  · simp

theorem toCh_update_smul {n : ℕ} (F : Form N n) (Xs : Fin n → Lie N) (s : Fin n) (c : ℝ) (X : Lie N) :
    toCh F (Function.update Xs s (c • X)) = c • toCh F (Function.update Xs s X) := by
  funext cs; simp only [toCh, Pi.smul_apply]; split_ifs
  · exact (F _).map_update_smul _ _ _ _
  · simp

/-! ## Norms -/

/-- The norms of the coefficients, as a function of cubes. -/
def Gn {n : ℕ} (F : Form N n) : En n := fun cs =>
  if ∀ s, ∃ a, (cs s).2 = {a} then ‖F (fun s => linkOf (cs s))‖ₑ else 0

theorem TIe_Gn {n : ℕ} {F : Form N n} (hF : F.TransInv) : TIe (Gn F) := by
  intro z cs
  simp only [Gn, tau, shiftC]
  split_ifs
  · rw [show (fun s => linkOf ((cs s).1 + z, (cs s).2)) = fun s => ((linkOf (cs s)).1 + z,
      (linkOf (cs s)).2) from rfl, hF z]
  · rfl

theorem enorm_toCh_le {n : ℕ} (F : Form N n) (Xs : Fin n → Lie N) (cs : Fin n → Cell) :
    ‖toCh F Xs cs‖ₑ ≤ (∏ s, ‖Xs s‖ₑ) * Gn F cs := by
  simp only [toCh, Gn]
  split_ifs
  · have := (F (fun s => linkOf (cs s))).le_opNNNorm Xs
    rw [mul_comm]
    simp only [enorm, ← ENNReal.ofNNReal_finsetProd, ← ENNReal.coe_mul]
    exact_mod_cast this
  · simp

theorem Nm_const_mul {n : ℕ} (ν : ℝ) (i : Fin n) (c : ℝ≥0∞) (f : En n) :
    Nm ν i (fun cs => c * f cs) = c * Nm ν i f := by
  unfold Nm
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun cs => ?_
  split_ifs <;> ring

theorem dm_lc {n : ℕ} (es : Fin n → Link ℤ) : dm (fun s => lc (es s)) = tupleDiam es := rfl

theorem tsum_link_le {n : ℕ} (ν : ℝ) (i : Fin n) (F : Form N n) :
    ∑' es : Fin n → Link ℤ, (if (es i).1 = 0 then
      ENNReal.ofReal (Real.exp (ν * tupleDiam es)) * ‖F es‖ₑ else 0) ≤ 4 * F.wnorm ν := by
  have h1 : ∀ es : Fin n → Link ℤ, (if (es i).1 = 0 then
      ENNReal.ofReal (Real.exp (ν * tupleDiam es)) * ‖F es‖ₑ else 0) =
      ∑ a : Dir, if es i = ((0 : Pt ℤ), a) then
        ENNReal.ofReal (Real.exp (ν * tupleDiam es)) * ‖F es‖ₑ else 0 := by
    intro es
    by_cases h : (es i).1 = 0
    · rw [if_pos h, Finset.sum_eq_single (es i).2]
      · rw [if_pos (show es i = ((0 : Pt ℤ), (es i).2) from Prod.ext h rfl)]
      · intro b _ hb; rw [if_neg]; intro h'; exact hb (by rw [h'])
      · simp
    · rw [if_neg h]
      refine (Finset.sum_eq_zero fun a _ => ?_).symm
      rw [if_neg]; intro h'; exact h (by rw [h'])
  simp only [h1]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  calc ∑ a : Dir, ∑' es : Fin n → Link ℤ, (if es i = ((0 : Pt ℤ), a) then
        ENNReal.ofReal (Real.exp (ν * tupleDiam es)) * ‖F es‖ₑ else 0)
      ≤ ∑ _a : Dir, F.wnorm ν := Finset.sum_le_sum fun a _ => by
        refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (e : Link ℤ) (i : Fin n) =>
          ∑' es : {es : Fin n → Link ℤ // es i = e},
            ENNReal.ofReal (Real.exp (ν * tupleDiam es.1)) * (‖F es.1‖₊ : ℝ≥0∞)) ((0 : Pt ℤ), a) i)
        refine Eq.trans ?_ (tsum_subtype {es : Fin n → Link ℤ | es i = ((0 : Pt ℤ), a)}
          (fun es => ENNReal.ofReal (Real.exp (ν * tupleDiam es)) * (‖F es‖₊ : ℝ≥0∞))).symm
        refine tsum_congr fun es => ?_
        simp only [Set.indicator, Set.mem_setOf_eq]
        rfl
    _ = 4 * F.wnorm ν := by simp

theorem Nm_Gn_le {n : ℕ} (ν : ℝ) (i : Fin n) (F : Form N n) : Nm ν i (Gn F) ≤ 4 * F.wnorm ν := by
  refine le_trans (le_of_eq ?_) (tsum_link_le ν i F)
  unfold Nm
  rw [← Function.Injective.tsum_eq (g := fun (es : Fin n → Link ℤ) s => lc (es s))]
  · refine tsum_congr fun es => ?_
    have hG : Gn F (fun s => lc (es s)) = ‖F es‖ₑ := by
      rw [Gn, if_pos fun s => ⟨(es s).2, rfl⟩]
      simp only [linkOf_lc]
    simp only [wt, dm_lc, hG]
    rfl
  · intro es es' h
    funext s
    have := congrFun h s
    simp only [lc, Prod.mk.injEq, Finset.singleton_inj] at this
    exact Prod.ext this.1 this.2
  · intro cs hcs
    simp only [Function.mem_support, ne_eq] at hcs
    have hall : ∀ s, ∃ a, (cs s).2 = {a} := by
      by_contra h
      apply hcs
      simp [Gn, h]
    exact ⟨fun s => linkOf (cs s), funext fun s => lc_linkOf (hall s)⟩

theorem good_toCh {n : ℕ} {F : Form N n} (hF : F.TransInv) {ν : ℝ} (hν : 0 < ν) (hfin : F.wnorm ν ≠ ⊤)
    (Xs : Fin n → Lie N) : Good (toCh F Xs) := by
  refine ⟨TI_toCh hF Xs, ν, hν, fun i => ne_top_of_le_ne_top ?_ (Nm_mono ν i
    (g := fun cs => (∏ s, ‖Xs s‖ₑ) * Gn F cs) fun cs => enorm_toCh_le F Xs cs)⟩
  rw [Nm_const_mul]
  refine ENNReal.mul_ne_top ?_ (ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hfin) (Nm_Gn_le ν i F))
  exact ENNReal.prod_ne_top fun s _ => enorm_ne_top

end YMFlow.M2.Proofs.Curls
