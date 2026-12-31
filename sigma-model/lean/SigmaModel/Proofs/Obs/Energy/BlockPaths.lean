module

public import SigmaModel.Statements.Obs.Energy
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths

/-! The paths used for block Poincaré in `PrecisionBounds` (L1239, L6663–L6667). -/

public section

namespace SigmaModel.ObsEnergy

/-- The oriented unit edges with both endpoints in the block. -/
abbrev BlockEdge (g : StepGrid) :=
  {e : g.block × Fin 2 // (e.1 : Lattice) + unitStep e.2 ∈ g.block}

/-- Endpoints of an internal edge at the plane block. -/
@[expose] def blockEnds {g : StepGrid} (e : BlockEdge g) : g.block × g.block :=
  (e.val.1, ⟨(e.val.1 : Lattice) + unitStep e.val.2, e.property⟩)

private theorem stepNorm_one {z : Lattice} (h : stepNorm z = 1) :
    ∃ μ, z = unitStep μ ∨ z = -unitStep μ := by
  unfold stepNorm at h
  have he : ((z 0).natAbs = 1 ∧ (z 1).natAbs = 0) ∨
      ((z 0).natAbs = 0 ∧ (z 1).natAbs = 1) := by omega
  rcases he with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · rw [Int.natAbs_eq_iff] at h₀
    rw [Int.natAbs_eq_zero] at h₁
    refine ⟨0, h₀.imp (fun hz => ?_) (fun hz => ?_)⟩ <;>
      funext i <;> fin_cases i <;> simp [unitStep, hz, h₁]
  · rw [Int.natAbs_eq_zero] at h₀
    rw [Int.natAbs_eq_iff] at h₁
    refine ⟨1, h₁.imp (fun hz => ?_) (fun hz => ?_)⟩ <;>
      funext i <;> fin_cases i <;> simp [unitStep, hz, h₀]

private def blockGraph (g : StepGrid) : SimpleGraph g.block where
  Adj x y := ∃ e : BlockEdge g, blockEnds e = (x, y) ∨ blockEnds e = (y, x)
  symm := ⟨by rintro x y ⟨e, h⟩; exact ⟨e, h.symm⟩⟩
  loopless := ⟨fun x ⟨e, h⟩ => by
    have hxy := h.elim id id
    have h₀ := congrArg (fun p : g.block × g.block => (p.1 : Lattice)) hxy
    have h₁ := congrArg (fun p : g.block × g.block => (p.2 : Lattice)) hxy
    have he : unitStep e.val.2 = 0 := by
      change (e.val.1 : Lattice) = x.val at h₀
      change (e.val.1 : Lattice) + unitStep e.val.2 = x.val at h₁
      exact add_left_cancel (h₁.trans (h₀.symm.trans (add_zero _).symm))
    have hi := congrFun he e.val.2
    generalize e.val.2 = i at hi
    fin_cases i <;> simp [unitStep] at hi⟩

private theorem block_adj_step {g : StepGrid} (x y : g.block)
    (h : stepNorm (y.val - x.val) = 1) : (blockGraph g).Adj x y := by
  obtain ⟨μ, h | h⟩ := stepNorm_one h
  · have he : x.val + unitStep μ = y.val := by rw [← h]; abel
    exact ⟨⟨(x, μ), he ▸ y.property⟩, Or.inl (Prod.ext rfl (Subtype.ext he))⟩
  · have he : y.val + unitStep μ = x.val := by rw [← neg_neg (unitStep μ), ← h]; abel
    exact ⟨⟨(y, μ), he ▸ x.property⟩, Or.inr (Prod.ext rfl (Subtype.ext he))⟩

private theorem block_reachable {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    (x y : g.block) : (blockGraph g).Reachable x y := by
  obtain ⟨k, v, -, h₀, h₁, hm, hs⟩ := hg.path x x.property y y.property
  have hr (j : ℕ) (hj : j ≤ k) : (blockGraph g).Reachable x ⟨v j, hm j hj⟩ := by
    induction j with
    | zero =>
      rw [show (⟨v 0, hm 0 hj⟩ : g.block) = x from Subtype.ext h₀]
    | succ j ih =>
      exact (ih (Nat.le_of_succ_le hj)).trans
        (block_adj_step _ _ (hs j (Nat.lt_of_succ_le hj))).reachable
  exact (Subtype.ext h₁ : (⟨v k, hm k le_rfl⟩ : g.block) = y) ▸ hr k le_rfl

/-- Every pair of block sites admits a path with distinct internal edges. -/
theorem block_paths {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A) (x y : g.block) :
    ∃ (k : ℕ) (v : Fin (k + 1) → g.block) (edge : Fin k ↪ BlockEdge g),
      k ≤ Fintype.card g.block ∧ v 0 = x ∧ v (Fin.last k) = y ∧
        ∀ j, blockEnds (edge j) = (v j.castSucc, v j.succ) ∨
          blockEnds (edge j) = (v j.succ, v j.castSucc) := by
  classical
  obtain ⟨w⟩ := block_reachable hg x y
  let p : (blockGraph g).Walk x y := w.toPath
  have hp : p.IsPath := w.toPath.property
  have hcard := hp.support_nodup.length_le_card
  rw [SimpleGraph.Walk.length_support] at hcard
  let adj (j : Fin p.length) : ∃ e : BlockEdge g,
      blockEnds e = (p.getVert j, p.getVert (j + 1 : ℕ)) ∨
        blockEnds e = (p.getVert (j + 1 : ℕ), p.getVert j) :=
    p.adj_getVert_succ j.isLt
  let edge (j : Fin p.length) := (adj j).choose
  have he (j : Fin p.length) := (adj j).choose_spec
  have hinj : Function.Injective edge := by
    intro i j h
    have hi := he i
    have hj := he j
    change blockEnds (edge i) = _ ∨ blockEnds (edge i) = _ at hi
    change blockEnds (edge j) = _ ∨ blockEnds (edge j) = _ at hj
    rw [h] at hi
    have inj {a b : ℕ} (ha : a ≤ p.length) (hb : b ≤ p.length)
        (hab : p.getVert a = p.getVert b) : a = b := hp.getVert_injOn ha hb hab
    apply Fin.ext
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact inj i.isLt.le j.isLt.le (Prod.mk.inj (hi.symm.trans hj)).1
    · obtain ⟨h₀, h₁⟩ := Prod.mk.inj (hi.symm.trans hj)
      have := inj i.isLt.le j.isLt h₀
      have := inj i.isLt j.isLt.le h₁
      omega
    · obtain ⟨h₀, h₁⟩ := Prod.mk.inj (hi.symm.trans hj)
      have := inj i.isLt j.isLt.le h₀
      have := inj i.isLt.le j.isLt h₁
      omega
    · exact inj i.isLt.le j.isLt.le (Prod.mk.inj (hi.symm.trans hj)).2
  exact ⟨p.length, fun j => p.getVert j, ⟨edge, hinj⟩, by omega,
    p.getVert_zero, p.getVert_length, he⟩

end SigmaModel.ObsEnergy
