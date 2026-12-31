module

public import SigmaModel.Defs.Mob.Projection
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Child-offset reindexing for the projection product telescope, L5324–L5333. -/

public section

namespace SigmaModel.MobProjectionGramAux

/-- Split each coordinate into its child-cell index and its within-cell index. -/
def childEquiv {s d S : ℕ} (h : s * d = S) :
    MobOffset d × MobOffset s ≃ MobOffset S :=
  (Equiv.prodProdProdComm (Fin d) (Fin d) (Fin s) (Fin s)).trans
    (Equiv.prodCongr
      (finProdFinEquiv.trans (finCongr ((Nat.mul_comm d s).trans h)))
      (finProdFinEquiv.trans (finCongr ((Nat.mul_comm d s).trans h))))

theorem childEquiv_apply {s d S : ℕ} [NeZero S] (h : s * d = S)
    (a : MobOffset d) (x : MobOffset s) :
    childEquiv h (a, x) = mobChild a x := by
  have hi (i : Fin d) (j : Fin s) : s * i.val + j.val < S := by
    have hm := Nat.mul_le_mul_left s (Nat.succ_le_of_lt i.isLt)
    rw [Nat.mul_succ, h] at hm
    omega
  apply Prod.ext <;> apply Fin.ext
  · change x.1.val + s * a.1.val = (Fin.ofNat S (s * a.1.val + x.1.val)).val
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (hi a.1 x.1), Nat.add_comm]
  · change x.2.val + s * a.2.val = (Fin.ofNat S (s * a.2.val + x.2.val)).val
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (hi a.2 x.2), Nat.add_comm]

theorem child_decode {s d S : ℕ} [NeZero s] [NeZero d] [NeZero S] (h : s * d = S)
    (a : MobOffset d) (x : MobOffset s) :
    let z : MobOffset S := mobChild a x
    (Fin.ofNat d (z.1.val / s), Fin.ofNat d (z.2.val / s)) = a ∧
      (Fin.ofNat s z.1.val, Fin.ofNat s z.2.val) = x := by
  have hs : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have hi (i : Fin d) (j : Fin s) : s * i.val + j.val < S := by
    have hm := Nat.mul_le_mul_left s (Nat.succ_le_of_lt i.isLt)
    rw [Nat.mul_succ, h] at hm
    omega
  have hdiv (i : Fin d) (j : Fin s) :
      (Fin.ofNat d ((Fin.ofNat S (s * i.val + j.val)).val / s)) = i := by
    apply Fin.ext
    rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (hi i j), Nat.mul_add_div hs,
      Nat.div_eq_of_lt j.isLt, add_zero, Nat.mod_eq_of_lt i.isLt]
  have hmod (i : Fin d) (j : Fin s) :
      (Fin.ofNat s (Fin.ofNat S (s * i.val + j.val)).val) = j := by
    apply Fin.ext
    rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (hi i j),
      Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  exact ⟨Prod.ext (hdiv _ _) (hdiv _ _), Prod.ext (hmod _ _) (hmod _ _)⟩

theorem child_read {t w n s d S : ℕ} [NeZero S] (h : s * d = S)
    (a : Site t w) (q : Config (Site t w) n) (z : MobOffset d) (x : MobOffset s) :
    mobCellSpins a q (mobChild (sParent := S) z x) =
      mobCellSpins (a + (((s * z.1.val : ℕ) : ZMod t), ((s * z.2.val : ℕ) : ZMod w))) q x := by
  rw [← childEquiv_apply h]
  unfold mobCellSpins
  apply congrArg q
  ext <;> simp [childEquiv, mobSite, finProdFinEquiv, add_assoc, add_comm]

end SigmaModel.MobProjectionGramAux

