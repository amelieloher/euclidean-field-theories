module

public import SigmaModel.Statements.Del.ReverseBias
import SigmaModel.Proofs.Del.ReverseHistoryBias.Increment
import SigmaModel.Proofs.Del.ReverseHistoryBias.Moves
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-!
# The transport increment under the deletion of a far history
(for `DelReverseHistoryBias`), P2:L3812–3814. The increment of the transport identity changes,
under the deletion of a history far from `o`, by the second difference of the incoming energy,
which decays by e.clk.inc.
-/

public section

namespace SigmaModel.DelReverseHistoryBias

open Compact Hist Stiff Grad Del

theorem setDistance_le {R : ℕ} [NeZero R] {o x : Site R R} {A : Finset (Site R R)}
    (hx : x ∈ A) : setDistance {o} A ≤ siteDist o x := by
  have hm : (o, x) ∈ ({o} : Finset (Site R R)) ×ˢ A :=
    Finset.mem_product.2 ⟨Finset.mem_singleton_self _, hx⟩
  unfold setDistance
  rw [dite_eq_left ⟨_, hm⟩]
  exact Finset.inf'_le (fun p => siteDist p.1 p.2) hm

/-- The exponential ratio changes by at most its bound times the change of the exponent. -/
theorem abs_ratio_sub_le {t Z M x y : ℝ} (ht : 0 ≤ t) (hZ : 0 < Z)
    (hx : t * Real.exp x / Z ≤ M) (hy : t * Real.exp y / Z ≤ M) :
    |t * Real.exp x / Z - t * Real.exp y / Z| ≤ M * |x - y| := by
  have key : ∀ a b : ℝ, b ≤ a → t * Real.exp a / Z ≤ M →
      t * Real.exp a / Z - t * Real.exp b / Z ≤ M * (a - b) := by
    intro a b hab ha
    have h2 := Real.add_one_le_exp (b - a)
    have h3 : Real.exp b = Real.exp a * Real.exp (b - a) := by
      rw [← Real.exp_add]
      ring_nf
    have h4 : 0 ≤ t * Real.exp a / Z := div_nonneg (mul_nonneg ht (Real.exp_pos _).le) hZ.le
    have h5 : t * Real.exp a / Z - t * Real.exp b / Z =
        t * Real.exp a / Z * (1 - Real.exp (b - a)) := by
      rw [h3]
      ring
    rw [h5]
    exact (mul_le_mul_of_nonneg_left (by linarith : 1 - Real.exp (b - a) ≤ a - b) h4).trans
      (mul_le_mul_of_nonneg_right ha (by linarith))
  have mono : ∀ a b : ℝ, b ≤ a → 0 ≤ t * Real.exp a / Z - t * Real.exp b / Z := by
    intro a b hab
    refine sub_nonneg.2 (div_le_div_of_nonneg_right ?_ hZ.le)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hab) ht
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (mono x y h), abs_of_nonneg (sub_nonneg.2 h)]
    exact key x y h hx
  · rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (mono y x h), abs_of_nonneg (sub_nonneg.2 h)]
    exact key y x h hy

variable {g : Grid} [LinearOrder g.TestLabel] {D : ConditionalData g 2}
  {p : StepData g.X g.Y g.Y g.TestLabel 3}

theorem inc_erase_le (hg : g.Legal) {tests : Tests} (h1 : D.tests = tests) {θ : ℝ}
    {alloc : Allocation g}
    (hobs : ObservationStep g p D.φ tests D.incoming.U D.centres θ alloc)
    {C c₀ cPath α : ℝ} {P s₀ : ℕ} (hC : 1 ≤ C) (hc : 0 < c₀) (hcP : 0 < cPath)
    (hRules : RuleProperties p C P c₀ cPath) (hSmooth : RuleSmooth p C P)
    (hInc : Incoming p C P α s₀) {V V' : Config g.Y 3}
    {T : Config g.X 3 ≃ Config g.X 3} {P₀ : Finset g.Y}
    (hTid : ∀ (z : Config g.X 3) (x : g.X), g.index x ∉ P₀ → T z x = z x)
    {o : g.Y} {ρ : ℕ} (hρ : ∀ y ∈ P₀, siteDist o y ≤ ρ) {np : ℝ} (hP₀ : (P₀.card : ℝ) ≤ np)
    {q : Config g.X 3} {γ : p.Collection} {j : g.TestLabel} {w : p.Word}
    (hj : γ j = Sum.inr w) (hfar : ρ + s₀ + 1 < setDistance {o} w.sites)
    (hγ : p.active ∅ (q, V') γ) (hact : p.active ∅ (T.symm q, V) γ)
    (hcomm : (Collection.undo γ (q, V')).1 = T (Collection.undo γ (T.symm q, V)).1)
    (hγ' : p.active ∅ (q, V') (Collection.erase γ j))
    (hact' : p.active ∅ (T.symm q, V) (Collection.erase γ j))
    (hcomm' : (Collection.undo (Collection.erase γ j) (q, V')).1 =
      T (Collection.undo (Collection.erase γ j) (T.symm q, V)).1) :
    |DelTransportIncrement D p V V' T (T.symm q, γ) -
        DelTransportIncrement D p V V' T (T.symm q, Collection.erase γ j)| ≤
      C * p.b ^ P * np *
        Real.exp (-α * ((setDistance {o} w.sites : ℝ) - ((ρ + 1 : ℕ) : ℝ))) := by
  have hR : 3 ≤ g.coarse := hg.1
  have hmemc : ∀ (r : State g.X g.Y 3) (δ : p.Collection), p.active ∅ r δ →
      (Collection.undo δ r).1 ∈ chart (R := g.fine) tests.τ := by
    intro r δ h
    have h' := undo_mem_chart (le_refl 3) hC hc hcP hR hRules hSmooth h
    rw [hobs.2.2.2.1] at h'
    exact h'
  set X₀ := (Collection.undo γ (T.symm q, V)).1 with hX₀
  set Y₀ := (Collection.undo (Collection.erase γ j) (T.symm q, V)).1 with hY₀
  have hX : X₀ ∈ chart (R := g.fine) tests.τ := hmemc _ _ hact
  have hY : Y₀ ∈ chart (R := g.fine) tests.τ := hmemc _ _ hact'
  have hTX : T X₀ ∈ chart (R := g.fine) tests.τ := hcomm ▸ hmemc _ _ hγ
  have hTY : T Y₀ ∈ chart (R := g.fine) tests.τ := hcomm' ▸ hmemc _ _ hγ'
  set s : ℕ := setDistance {o} w.sites - (ρ + 1) with hs
  have hnear : ∀ x, g.index x ∈ neighbourhood P₀ s → X₀ x = Y₀ x ∧ T X₀ x = T Y₀ x := by
    intro x hx
    have hblock : p.blockOf (Sum.inl x) ∉ w.sites := by
      intro hmem
      change p.block x ∈ w.sites at hmem
      rw [show p.block x = g.index x from congrFun hobs.1 x] at hmem
      obtain ⟨y, hy, hxy⟩ := (Finset.mem_filter.1 hx).2
      have h1 := setDistance_le (o := o) hmem
      have h2 := hρ y hy
      have h3 := Bg.PathGeometry.dist_triangle o y (g.index x)
      rw [Bg.PathGeometry.dist_comm y (g.index x)] at h3
      omega
    refine ⟨(undo_erase hRules hact hj).2 (Sum.inl x) hblock, ?_⟩
    rw [← hcomm, ← hcomm']
    exact (undo_erase hRules hγ hj).2 (Sum.inl x) hblock
  have hsd := incoming_second_diff hg hobs hInc V P₀ (s := s) (by omega) (by omega) hX hTX hY
    hTY (hTid X₀) (hTid Y₀) hnear
  have hval : ∀ δ : p.Collection,
      (Collection.undo δ (T.symm q, V)).1 ∈ chart (R := g.fine) tests.τ →
      T (Collection.undo δ (T.symm q, V)).1 ∈ chart (R := g.fine) tests.τ →
      DelTransportIncrement D p V V' T (T.symm q, δ) =
        D.incoming.U (T (Collection.undo δ (T.symm q, V)).1) -
          D.incoming.U (Collection.undo δ (T.symm q, V)).1 +
        g.Wzero D.φ (T (T.symm q)) V' - g.Wzero D.φ (T.symm q) V := by
    intro δ h h'
    unfold DelTransportIncrement
    rw [h1]
    exact ite_eq_left ⟨h, h'⟩
  have hcast : (setDistance {o} w.sites : ℝ) - ((ρ + 1 : ℕ) : ℝ) = (s : ℝ) := by
    rw [hs, Nat.cast_sub (by omega)]
  have e : ∀ a b c d x y : ℝ, (a - b + x - y) - (c - d + x - y) = (a - b) - (c - d) := by
    intros
    ring
  rw [hval γ hX hTX, hval (Collection.erase γ j) hY hTY, ← hX₀, ← hY₀, e, hcast]
  refine hsd.trans ?_
  have : 0 ≤ C := by linarith
  have : 1 ≤ p.b := hRules.positive.2.1
  gcongr

end SigmaModel.DelReverseHistoryBias
