module

public import YMFlow.M3.Proofs.Ends.Vx

/-!
# l.ends, helper: densities of graphs

`Dn dS D`: the density `D` of a connected graph is invariant (summed over the colours) and decays exponentially. Its sums per cell converge
absolutely, do not depend on the slot in the cell and are linear. `Vx.fold_cs`: in the density `V(x,y)W(y)G(x)` the sum over `y` is a vertex.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.Lib.Ward
open YMFlow.Lib.Misc (enorm4_nonneg)

variable {N : ℕ} {S : Type} {X : Lie N} {dS : SiteData S} {cp : S → Pt ℤ} {I J I₁ I₂ : Type}

/-- The sites of a space with a cell. -/
structure StOk (N : ℕ) (dS : SiteData S) (cp : S → Pt ℤ) : Prop where
  ok : SOk dS
  fc : FinCell dS
  cell : CellPt dS cp
  wt : IsWt (wS (N := N) dS)

/-- A density: invariant, with exponential decay. -/
structure Dn [Fintype I] [DecidableEq I] (dS : SiteData S) (D : (I → S × LieIdx N) → T3) : Prop where
  inv : Inv dS D
  fd : ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∃ A : ℝ, 0 ≤ A ∧ Fd dS c K A D

section

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {D D' : (I → S × LieIdx N) → T3}

namespace Dn

theorem sc (hS : StOk N dS cp) (h : Dn dS D) (k : I) : Sc cp k D := by
  obtain ⟨c, hc, K, A, hA, h⟩ := h.fd
  exact sc_of_fd hS.ok hS.fc hS.cell hc hA h k

theorem move (hS : StOk N dS cp) (h : Dn dS D) (k k' : I) : cs cp k D = cs cp k' D :=
  cs_move hS.ok hS.cell h.inv k' (h.sc hS k) (h.sc hS k')

theorem add (h : Dn dS D) (h' : Dn dS D') : Dn dS fun g => D g + D' g where
  inv u s := by
    show ∑ α : I → LieIdx N, (D _ + D' _) = ∑ α : I → LieIdx N, (D _ + D' _)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h.inv u s, h'.inv u s]
  fd := by
    obtain ⟨c, hc, K, A, hA, h⟩ := h.fd
    obtain ⟨c', hc', K', A', hA', h'⟩ := h'.fd
    exact ⟨min c c', lt_min hc hc', max K K', A + A', add_nonneg hA hA',
      (h.weak hA (min_le_left _ _) (le_max_left _ _) le_rfl).add (h'.weak hA' (min_le_right _ _) (le_max_right _ _) le_rfl)⟩

/-- An invariant weight with a polynomial bound. -/
theorem smul (h : Dn dS D) {w : (I → S) → ℝ} (hw : ∀ u s, w (fun r => dS.shift u (s r)) = w s) {B : ℝ} {L : ℕ} (hB : 0 ≤ B)
    (hb : ∀ g : I → S × LieIdx N, |w fun r => (g r).1| ≤ B * wg dS g ^ L) : Dn dS fun g => w (fun r => (g r).1) • D g where
  inv := h.inv.smul hw
  fd := by
    obtain ⟨c, hc, K, A, hA, h⟩ := h.fd
    exact ⟨c, hc, K + L, A * B, mul_nonneg hA hB, h.smul (w := fun g => w fun r => (g r).1) hB hb⟩

theorem const (h : Dn dS D) (a : ℝ) : Dn dS fun g => a • D g :=
  h.smul (w := fun _ => a) (fun _ _ => rfl) (B := |a|) (L := 0) (abs_nonneg a) fun g => by simp

theorem congr (h : Dn dS D) (e : ∀ g, D' g = D g) : Dn dS D' := by rw [show D' = D from funext e]; exact h

theorem equiv (e : I ≃ J) (h : Dn dS D) : Dn dS fun g : J → S × LieIdx N => D fun r => g (e r) where
  inv u s := by
    have h1 := h.inv u fun r => s (e r)
    have k : ∀ f : (I → LieIdx N) → T3, ∑ α : J → LieIdx N, f (fun r => α (e r)) = ∑ α : I → LieIdx N, f α := fun f =>
      (e.arrowCongr (Equiv.refl (LieIdx N))).symm.sum_comp f
    exact (k fun α => D fun r => (dS.shift u (s (e r)), α r)).trans (h1.trans (k fun α => D fun r => (s (e r), α r)).symm)
  fd := by
    obtain ⟨c, hc, K, A, hA, h⟩ := h.fd
    exact ⟨c, hc, _, A, hA, h.pull hA e.surjective⟩

/-- **Relabelling the slots**, with any slot in the cell. -/
theorem relabel (hS : StOk N dS cp) (e : I ≃ J) (h : Dn dS D) (j : J) (k : I) :
    cs cp j (fun g : J → S × LieIdx N => D fun r => g (e r)) = cs cp k D := by
  rw [← cs_equiv e k D]
  exact (h.equiv e).move hS j (e k)

theorem cs_add (hS : StOk N dS cp) (h : Dn dS D) (h' : Dn dS D') (k : I) :
    cs cp k (fun g => D g + D' g) = cs cp k D + cs cp k D' := (Ends.cs_add (h.sc hS k) (h'.sc hS k)).2

theorem cs_const (hS : StOk N dS cp) (h : Dn dS D) (a : ℝ) (k : I) : cs cp k (fun g => a • D g) = a • cs cp k D :=
  (Ends.cs_smul a (h.sc hS k)).2

theorem of {V G : (I → S × LieIdx N) → T3} (hV : Vx X dS V) (hG : Tp X dS G) : Dn dS fun g => V g * G g where
  inv := hV.cv.inv hG.cv
  fd := by
    obtain ⟨c, hc, K, A, hA, h⟩ := hV.fd
    obtain ⟨L, B, hB, h'⟩ := hG.gb
    exact ⟨c, hc, K + L, A * B, mul_nonneg hA hB, h.mul h' hA⟩

end Dn

/-- **The fold of a density**: in `V(x,y)W(y)G(x)` the sum over `y` is the vertex `U(x)`. -/
theorem Vx.fold_cs [Nonempty I] (hS : StOk N dS cp) {V : (I ⊕ J → S × LieIdx N) → T3} {W : (J → S × LieIdx N) → T3} (hV : Cv X dS V)
    (hW : Cv X dS W) (hD : ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∃ A : ℝ, 0 ≤ A ∧ Fd dS c K A fun g => V g * W fun r => g (.inr r))
    {G : (I → S × LieIdx N) → T3} (hG : Tp X dS G) :
    Dn dS (fun z => V z * W (fun r => z (.inr r)) * G fun r => z (.inl r)) ∧
      ∀ (k : I) (q : I ⊕ J), cs cp k (fun x => (∑' y : J → S × LieIdx N, V (Sum.elim x y) * W y) * G x) =
        cs cp q fun z => V z * W (fun r => z (.inr r)) * G fun r => z (.inl r) := by
  have hd : Dn dS (fun z => V z * W (fun r => z (.inr r)) * G fun r => z (.inl r)) := by
    refine ⟨?_, ?_⟩
    · have h := hV.inv (hG.cv.mul hW)
      intro u s
      refine Eq.trans ?_ ((h u s).trans ?_) <;> exact Finset.sum_congr rfl fun _ _ => by ring
    · obtain ⟨c, hc, K, A, hA, hD⟩ := hD
      obtain ⟨L, B, hB, h'⟩ := hG.gb
      exact ⟨c, hc, _, A * B, mul_nonneg hA hB, hD.mul (h'.pull hB Sum.inl) hA⟩
  refine ⟨hd, fun k q => ?_⟩
  rw [hd.move hS q (.inl k), (cs_iter (hd.sc hS (.inl k))).2]
  have hf := (Vx.fold hS.ok hS.wt hV hW hD).1
  exact cs_congr fun x _ => (hf x).summable.tsum_mul_right (G x) |>.symm

end

end YMFlow.M3.Proofs.Ends
