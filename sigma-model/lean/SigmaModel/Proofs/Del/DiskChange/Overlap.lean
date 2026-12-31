module

public import SigmaModel.Statements.Del.Laws
public import SigmaModel.Proofs.Del.PairedReverse.Tools
public import SigmaModel.Statements.Del.Refinement
public import SigmaModel.Statements.Del.Balls
public import SigmaModel.Statements.Del.InsertionPath

/-!
# Assembly of p.del.disk
Tools for the assembly of p.del.disk.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open MeasureTheory
open scoped ENNReal ContDiff

namespace SigmaModel.DelDiskChange

theorem pairCost_smul {R n : ℕ} [NeZero R] (f : Spins R n → ℂ) (c : ℝ≥0∞)
    (p : Measure (Spins R n × Spins R n)) : pairCost f (c • p) = c * pairCost f p := by
  unfold pairCost
  rw [lintegral_smul_measure]; rfl

/-- A bound for pairs with marginals at most μ gives one for marginals at most Aμ. -/
theorem pairCost_scaled {R n : ℕ} [NeZero R] (f : Spins R n → ℂ) {A : ℝ} (hA : 0 < A)
    {μ : Measure (Spins R n)} {p : Measure (Spins R n × Spins R n)}
    (h1 : p.map Prod.fst ≤ ENNReal.ofReal A • μ) (h2 : p.map Prod.snd ≤ ENNReal.ofReal A • μ)
    {S : Set (Spins R n × Spins R n)} (hS : ∀ᵐ z ∂p, z ∈ S) {B : ℝ≥0∞}
    (h : ∀ q : Measure (Spins R n × Spins R n), q.map Prod.fst ≤ μ → q.map Prod.snd ≤ μ →
      (∀ᵐ z ∂q, z ∈ S) → pairCost f q ≤ B) :
    pairCost f p ≤ ENNReal.ofReal A * B := by
  have hA0 : ENNReal.ofReal A ≠ 0 := (ENNReal.ofReal_pos.2 hA).ne'
  have hAt : ENNReal.ofReal A ≠ ⊤ := ENNReal.ofReal_ne_top
  have key : ∀ g : Spins R n × Spins R n → Spins R n, Measurable g →
      p.map g ≤ ENNReal.ofReal A • μ → ((ENNReal.ofReal A)⁻¹ • p).map g ≤ μ := by
    intro g hg hle
    rw [Measure.map_smul _ hg.aemeasurable]
    calc (ENNReal.ofReal A)⁻¹ • p.map g ≤ (ENNReal.ofReal A)⁻¹ • ENNReal.ofReal A • μ := by
          refine Measure.le_iff.2 fun s hs => ?_
          rw [Measure.smul_apply,Measure.smul_apply _ (ENNReal.ofReal A • μ)]
          exact mul_le_mul_right (hle s) _
      _ = μ := by rw [smul_smul,ENNReal.inv_mul_cancel hA0 hAt,one_smul]
  have h3 := h _ (key _ measurable_fst h1) (key _ measurable_snd h2)
    (Measure.ae_smul_measure hS _)
  rw [pairCost_smul] at h3
  calc pairCost f p = ENNReal.ofReal A * ((ENNReal.ofReal A)⁻¹ * pairCost f p) := by
        rw [← mul_assoc,ENNReal.mul_inv_cancel hA0 hAt,one_mul]
    _ ≤ _ := mul_le_mul_right h3 _

/-- Squares about distinct centres have bounded overlap. -/
theorem overlap {R : ℕ} [NeZero R] {Y : Type*} [Fintype Y] (o : Y → Site R R)
    (ho : Function.Injective o) (r : ℕ) (g : Site R R → ℝ≥0∞) :
    ∑ y, ∑ x ∈ Compact.ball (o y) r, g x ≤ ((2*r+1)^2 : ℕ) * ∑ x, g x := by
  classical
  have hsym : ∀ y x : Site R R, x ∈ Compact.ball y r ↔ y ∈ Compact.ball x r := by
    have h1 : ∀ y x : Site R R, x ∈ Compact.ball y r → y ∈ Compact.ball x r := by
      intro y x h
      rw [DelPairedReverse.mem_ball_iff] at h ⊢
      obtain ⟨⟨i,hi,h1⟩,j,hj,h2⟩ := h
      refine ⟨⟨2*r-i,by omega,?_⟩,2*r-j,by omega,?_⟩
      · rw [h1,Nat.cast_sub (by omega)]; push_cast; ring
      · rw [h2,Nat.cast_sub (by omega)]; push_cast; ring
    exact fun y x => ⟨h1 y x,h1 x y⟩
  calc ∑ y, ∑ x ∈ Compact.ball (o y) r, g x
      = ∑ x, ∑ y, if o y ∈ Compact.ball x r then g x else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext x; simp [hsym (o y) x]
    _ ≤ ∑ x, ((2*r+1)^2 : ℕ) * g x := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
        refine mul_le_mul_left ?_ _
        have h : (Finset.univ.filter fun y => o y ∈ Compact.ball x r).card ≤
            (Compact.ball x r).card :=
          Finset.card_le_card_of_injOn o (fun y hy => by simpa using hy) ho.injOn
        exact_mod_cast h.trans (DelPairedReverse.card_ball x r)
    _ = _ := by rw [Finset.mul_sum]

/-- The sites of a tower with the corner relation are determined by the first one, and
distinct first sites give distinct sites below. -/
theorem corner_injective (hF : DelChildFaces.Stmt) {s : Schedule} (hs : s.Valid)
    (hg : ∀ l : Fin s.J, (s.grid hs false l).Legal) (i : Fin (s.J+1)) (k : ℕ)
    (o : s.LevelSite false i → SiteTower s) (ho : ∀ y, o y i = y)
    (hc : ∀ y, ∀ l : Fin s.J, i.val-k ≤ l.val → l.val < i.val →
      o y l.castSucc = refineCorner (s.grid hs false l) (o y l.succ)) :
    ∀ m : Fin (s.J+1), i.val-k ≤ m.val → m.val ≤ i.val →
      Function.Injective fun y => o y m := by
  intro m hm hmi
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hmi
  induction n generalizing m with
  | zero =>
    obtain rfl : m = i := Fin.ext (by omega)
    intro y y' h
    simpa [ho] using h
  | succ n ih =>
    have hmJ : m.val < s.J := by have := i.isLt; omega
    let l : Fin s.J := ⟨m.val,hmJ⟩
    have hl : l.castSucc = m := Fin.ext rfl
    have h1 := ih l.succ (by simp [l]; omega) (by simp [l]; omega) (by simp [l]; omega)
    intro y y' h
    apply h1
    have h2 : o y l.castSucc = o y' l.castSucc := by rw [hl]; exact h
    rw [hc y l hm (by simp [l]; omega),hc y' l hm (by simp [l]; omega)] at h2
    have h3 := congrArg (s.grid hs false l).index h2
    exact (((hF _ (hg l)).1 (o y l.succ)).2.symm.trans h3).trans
      ((hF _ (hg l)).1 (o y' l.succ)).2

theorem corner_unique {s : Schedule} (hs : s.Valid) (i : Fin (s.J+1)) (k : ℕ)
    (o o' : SiteTower s) (ho : o i = o' i)
    (hc : ∀ l : Fin s.J, i.val-k ≤ l.val → l.val < i.val →
      o l.castSucc = refineCorner (s.grid hs false l) (o l.succ))
    (hc' : ∀ l : Fin s.J, i.val-k ≤ l.val → l.val < i.val →
      o' l.castSucc = refineCorner (s.grid hs false l) (o' l.succ)) :
    ∀ m : Fin (s.J+1), i.val-k ≤ m.val → m.val ≤ i.val → o m = o' m := by
  intro m hm hmi
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hmi
  induction n generalizing m with
  | zero =>
    obtain rfl : m = i := Fin.ext (by omega)
    exact ho
  | succ n ih =>
    have hmJ : m.val < s.J := by have := i.isLt; omega
    let l : Fin s.J := ⟨m.val,hmJ⟩
    have h1 := ih l.succ (by simp [l]; omega) (by simp [l]; omega) (by simp [l]; omega)
    have h2 := hc l hm (by simp [l]; omega)
    have h3 := hc' l hm (by simp [l]; omega)
    rw [h1] at h2
    exact h2.trans h3.symm

end SigmaModel.DelDiskChange
