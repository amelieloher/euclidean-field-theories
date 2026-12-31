module

public import SigmaModel.Statements.Moves.Count
public import SigmaModel.Statements.Moves.Selection
public import SigmaModel.Statements.Moves.Transport
public import SigmaModel.Statements.Moves.InitialAssembly

/-!
# l.cpt.changes/count, u.cpt.mark-mass (P2:L1241–1253, L1752–1758)

Assembly of the count from the reflected potential and small-period packing,
and the scalar normalization step.
-/

@[expose] public section

open SigmaModel.Compact MeasureTheory
namespace SigmaModel

theorem compactEnergyCountAssembly
    (potential : CompactReflectionPotential.Stmt) (small : CompactSmallPeriodCount.Stmt) :
    CompactEnergyMoveCount.Stmt := by
  intro n hn C c agr τ hC hc ha ht ht1 s₀ k c₀ hdrop
  obtain ⟨m, v, D, hm, hv, hD, hp⟩ := potential n hn C c agr hC hc ha k s₀ c₀ hdrop
  obtain ⟨N₀, hs⟩ := small n hn (100 * m) C c c₀ τ hC hc hdrop ht ht1
  refine ⟨max N₀ ⌈8 * D / c₀⌉₊, ?_⟩
  intro R hR hR3 G hG hmatch h q y hchart hstep x
  by_cases hlarge : 100 * m ≤ R
  · let H := fun q : Config (Site R R) n => ((m : ℝ)^2)⁻¹ *
        ∑ z : Site R R, Real.exp (-v * siteDist z x) * centeredReflection G q z m
    have hpot := hp R hlarge τ ht ht1 G hG hmatch x
    have hbound : ∀ i, |H (q i)| ≤ D := fun i => hpot.1 _ (hchart i)
    have hdecr : ∀ i : Fin h, H (q i.castSucc) - H (q i.succ) ≥
        if y i = x then c₀ / 4 else 0 := by
      intro i
      have hi := hpot.2 (y i) _ _ (hchart i.castSucc) (hchart i.succ)
        (fun z hz => ((hstep i).2 z hz).symm) (hstep i).1
      change H (q i.succ) - H (q i.castSucc) ≤
        -(c₀ / 4) * Real.exp (-v * siteDist (y i) x) at hi
      by_cases he : y i = x
      · simp only [he, ite_true]
        rw [he] at hi
        have hd : siteDist x x = 0 := by simp [siteDist]
        rw [hd] at hi
        simp at hi
        linarith
      · simp only [he, ite_false]
        have hpos : 0 ≤ (c₀ / 4) * Real.exp (-v * siteDist (y i) x) := by positivity
        linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin h))) =>
      hdecr i
    have htel : (∑ i : Fin h, (H (q i.castSucc) - H (q i.succ))) =
        H (q 0) - H (q (Fin.last h)) := by
      rw [Finset.sum_sub_distrib]
      have h₁ := Fin.sum_univ_succ (H ∘ q)
      have h₂ := Fin.sum_univ_castSucc (H ∘ q)
      simp only [Function.comp_apply] at h₁ h₂
      linarith
    rw [htel] at hsum
    have hcount : (∑ i : Fin h, if y i = x then c₀ / 4 else 0) =
        ((Finset.univ.filter fun i => y i = x).card : ℝ) * (c₀ / 4) := by
      classical
      simp [Finset.sum_ite]
    rw [hcount] at hsum
    have hu := (abs_le.mp (hbound 0)).2
    have hl := (abs_le.mp (hbound (Fin.last h))).1
    have hb : ((Finset.univ.filter fun i => y i = x).card : ℝ) ≤ 8 * D / c₀ := by
      apply (le_div_iff₀ hdrop).2
      linarith
    have hceil : (Finset.univ.filter fun i => y i = x).card ≤ ⌈8 * D / c₀⌉₊ := by
      exact_mod_cast hb.trans (Nat.le_ceil (8 * D / c₀))
    exact hceil.trans (le_max_right _ _)
  · have hh := hs R hR3 (by omega) G hG h q hchart fun i => (hstep i).1
    exact (Finset.card_filter_le _ _).trans (by simpa using hh.trans (le_max_left _ _))

theorem compactMarkNormalization : CompactMarkNormalization.Stmt := by
  intro Ω _ ν _ w M hw hwpos a mmin ha ha1 hmmin
  dsimp only
  intro hM hEq
  have hpos : 0 < M (∫ mark, w mark ∂ν) :=
    lt_of_lt_of_le (by positivity) (le_trans (le_max_right _ _) hM)
  have hnon : 0 ≤ ∫ mark, w mark ∂ν := integral_nonneg hwpos
  have hle : (∫ mark, w mark ∂ν) ≤ M (∫ mark, w mark ∂ν) :=
    le_trans (le_max_left _ _) hM
  have hmul : 0 ≤ (1 - a) * (∫ mark, w mark ∂ν) := mul_nonneg (by linarith) hnon
  have hmul' : (1 - a) * (∫ mark, w mark ∂ν) ≤ M (∫ mark, w mark ∂ν) := by
    nlinarith
  refine ⟨fun mark => div_nonneg (mul_nonneg (by linarith) (hwpos mark)) hpos.le,
    (hw.const_mul (1-a)).div_const _, ?_⟩
  rw [integral_div, integral_const_mul]
  refine ⟨sub_nonneg.mpr ((div_le_iff₀ hpos).2 (by simpa using hmul')),
    sub_le_self _ (div_nonneg hmul hpos.le), ?_, ?_⟩
  · rintro (rfl | hm)
    · simp
    · rw [hEq hm, mul_div_cancel_right₀ _ (by linarith)]
      ring
  · intro mark
    have hd : mmin / 2 ≤ M (∫ mark, w mark ∂ν) := (le_max_right _ _).trans hM
    apply (div_le_div_iff₀ hpos hmmin).2
    nlinarith [mul_nonneg ha (hwpos mark), mul_nonneg (hwpos mark) (sub_nonneg.mpr hd),
      mul_nonneg hmmin.le (mul_nonneg ha (hwpos mark))]


/-- Finish the repeated-attempt bound once the move count, moving-set size
and graph degree are available. P2:L1762–1767. -/
theorem compactRetestAssembly (charge : CompactRetestCount.Stmt)
    (X Y B J : Type) [DecidableEq B] [Fintype J] [DecidableEq J]
    (block : X → B) (obs : Y → B) (n : ℕ)
    (rules : J → MoveRule X Y B block obs n) (word : List (Attempt rules))
    (N K Δ : ℕ)
    (hne : ∀ j, (rules j).moving.Nonempty) (hreset : resetCondition word)
    (hcount : ∀ o, (word.filter (touches o)).length ≤ N)
    (hsize : ∀ j, (rules j).moving.card ≤ K)
    (hdegree : ∀ j, (Finset.univ.filter fun k =>
      k = j ∨ (rules k).patch ∩ (rules j).patch ≠ ∅).card ≤ Δ) :
    ∀ j, (word.filter fun a => decide (a.1 = j)).length ≤ 1 + Δ * K * N := by
  intro j
  let neighbours := Finset.univ.filter fun k =>
    k = j ∨ (rules k).patch ∩ (rules j).patch ≠ ∅
  have hcharge := charge X Y B J block obs n rules word hne hreset j
  change (word.filter fun a => decide (a.1 = j)).length ≤
    1 + ∑ k ∈ neighbours, ∑ o ∈ (rules k).moving, (word.filter (touches o)).length at hcharge
  have hinner : ∀ k : J,
      (∑ o ∈ (rules k).moving, (word.filter (touches o)).length) ≤ K * N := by
    intro k
    calc
      _ ≤ ∑ _o ∈ (rules k).moving, N := Finset.sum_le_sum fun o _ => hcount o
      _ = (rules k).moving.card * N := by simp
      _ ≤ K * N := Nat.mul_le_mul_right N (hsize k)
  have houter : (∑ k ∈ neighbours, ∑ o ∈ (rules k).moving,
      (word.filter (touches o)).length) ≤ Δ * K * N := calc
    _ ≤ ∑ _k ∈ neighbours, K * N := Finset.sum_le_sum fun k _ => hinner k
    _ = neighbours.card * (K * N) := by simp
    _ ≤ Δ * (K * N) := Nat.mul_le_mul_right (K * N) (hdegree j)
    _ = Δ * K * N := (Nat.mul_assoc _ _ _).symm
  exact hcharge.trans (Nat.add_le_add_left houter 1)

end SigmaModel

