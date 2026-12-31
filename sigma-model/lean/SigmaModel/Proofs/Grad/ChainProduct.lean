module

public import SigmaModel.Statements.Grad.Chain
public import SigmaModel.Proofs.Grad.TracePrefixes

/-!
# p.grad.product on the actual chain (P2:L3421–3491)
`GradChainProduct` from the clock statement and the combined product statement. The prefix
sums of the free trace are proved.
-/

@[expose] public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad SigmaModel.Pred
open scoped Matrix Topology

namespace SigmaModel

noncomputable section

theorem clockBounds_mono {n L J : ℕ} {H B B' ρ a : ℝ} {b : ℕ → ℝ} {Rb : ℕ → ℕ} (hH : 1 ≤ H)
    (hB : 1 ≤ B) (hBB : B ≤ B') (hρ : 0 < ρ)
    (h : GradClockBounds n L J H B ρ a b Rb) : GradClockBounds n L J H B' ρ a b Rb := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  have hp : ∀ j ≤ J, 0 < b j := fun j hj => by have := (h1 j hj).1; linarith
  refine ⟨fun j hj => ?_,fun j hj => (h2 j hj).trans hBB,fun j hj => (h3 j hj).trans ?_,h4⟩
  · obtain ⟨a1,a2,a3⟩ := h1 j hj
    have hn : (0:ℝ) ≤ H+(J-j : ℕ) := by positivity
    exact ⟨a1,(div_le_div_of_nonneg_left hn (by linarith) hBB).trans a2,
      a3.trans (mul_le_mul_of_nonneg_right hBB hn)⟩
  · have := hp j hj.le
    gcongr

/-- p.grad.product on the actual chain, from the abstract result, the clock and Paper 1. -/
theorem GradChainProduct.proof_of (clk : GradChainClock.Stmt)
    (pr : GradProductResult.Stmt) : GradChainProduct.Stmt := by
  have tr : GradTracePrefixes.Stmt := GradTracePrefixes.proof
  intro n hn φ hφ F
  obtain ⟨L₀,hL₀,tr⟩ := tr φ hφ F
  refine ⟨L₀,hL₀,?_⟩
  intro L hL C C₁ cρ ρ Ct Ec hC hC₁ hcρ hρ hρ1 hCt hEc
  have hL2 : 2 ≤ L := hL₀.trans hL
  obtain ⟨Bc,hBc,clk⟩ := clk n L hn hL2 C C₁ cρ ρ hC hC₁ hcρ hρ hρ1
  obtain ⟨Bt,hBt,tr⟩ := tr L hL
  have hn2 : (0:ℝ) < (n:ℝ)-2 := by
    have : (3:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let B := max Bc (max Ct (((n:ℝ)-2)*Bt))
  have hB1 : Bc ≤ B := le_max_left _ _
  have hB2 : Ct ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB3 : ((n:ℝ)-2)*Bt ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Cp,Hp,hCp,hHp,pr⟩ := pr n L hn hL2 B ρ cρ Ec (hBc.trans hB1) hρ hρ1 hcρ hEc
  refine ⟨Cp,Hp,hCp,hHp,?_⟩
  intro s hs D hsn hsL hH hclock κ₀ C₀ hκ hform htow htrace
  have hck := clk s hs D hsn hsL hclock
  subst hsn
  subst hsL
  have hH1 : 1 ≤ s.H := hHp.trans hH
  have hck' := clockBounds_mono hH1 hBc hB1 hρ hck
  let _ : NeZero (s.sideAt true 0) := s.levelNeZero hs true 0
  let c : ℕ → ℝ := fun j => if hj : j < s.J then chainTrace D φ ⟨j,hj⟩ else 0
  let c₀ : ℕ → ℝ := fun j => (∑ x : Site (s.sideAt true 0) (s.sideAt true 0),
          torusPredVar (fun _ => ordinaryGrid φ s.L) C₀ 0 j
            (Periods.square (s.sideAt true 0) (s.sideAt true 0)) x) / (s.sideAt true 0 : ℝ)^2
  have hb : ∀ j ≤ s.J, 0 < D.b (j:ℕ) := fun j hj => by have := (hck.1 j hj).1; linarith
  have hc : ∀ j < s.J, 0 ≤ c j ∧ c j ≤ B ∧ |c j-c₀ j| ≤ B/D.b (j:ℕ) := by
    intro j hj
    have h := htrace ⟨j,hj⟩
    have hcj : c j = chainTrace D φ ⟨j,hj⟩ := by simp only [c]; rw [dite_eq_left hj]
    rw [hcj]
    exact ⟨h.1,h.2.1.trans hB2,h.2.2.trans (div_le_div_of_nonneg_right hB2 (hb j hj.le).le)⟩
  have hdvd : s.L^s.J ∣ s.sideAt true 0 := by
    simp only [Schedule.sideAt, ite_true, referenceSide, Nat.sub_zero]
    exact dvd_mul_left _ _
  have hpre : ∀ i ≤ s.J, |∑ j ∈ Finset.range i, (((s.n : ℝ)-2)*c₀ j-stiffGamma s.n s.L)| ≤ B := by
    intro i hi
    have h := tr κ₀ C₀ hform htow s.J (s.sideAt true 0) (Nat.pos_of_ne_zero (NeZero.ne _)) hdvd i hi
    have he : (∑ j ∈ Finset.range i, (((s.n : ℝ)-2)*c₀ j-stiffGamma s.n s.L)) =
        ((s.n:ℝ)-2) * ((∑ j ∈ Finset.range i, c₀ j) - i * Real.log s.L / (2*Real.pi)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, stiffGamma]
      ring
    rw [he, abs_mul, abs_of_pos hn2]
    exact (mul_le_mul_of_nonneg_left h hn2.le).trans hB3
  obtain ⟨hA,hG⟩ := pr s.J s.H (fun j => D.b (j:ℕ)) c c₀ (s.sideAt true) hH hck' hc hpre
  have hmul : ∀ i < s.J, chainMultiplier D φ Ec i =
      multiplier s.n s.L (D.b (i:ℕ)) (c i) Ec := by
    intro i hi
    simp only [chainMultiplier, c]
    rw [dite_eq_left hi, dite_eq_left hi]
  have hprod : ∀ i ≤ s.J, chainProduct D φ Ec i =
      multiplierProduct (fun j => multiplier s.n s.L (D.b (j:ℕ)) (c j) Ec) i := by
    intro i hi
    unfold chainProduct multiplierProduct
    exact Finset.prod_congr rfl fun j hj => hmul j ((Finset.mem_range.1 hj).trans_le hi)
  refine ⟨fun i hi => by rw [hmul i hi]; exact hA i hi,fun l i hli hi => ?_⟩
  rw [hprod i hi, hprod l (hli.trans hi)]
  exact (hG l i hli hi).2

end
end SigmaModel
