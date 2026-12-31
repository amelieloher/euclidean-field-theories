module

public import YMFlow.Paper.Defs.AppBGraph2
public import YMFlow.Lib.Taylor.Taylor17
public import YMFlow.Lib.Taylor.Taylor07
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.SUChart.SUChart03

/-!
# The tree rows of `𝒟_U(0)` on the torus

* `gaugeDerivD_zero_T`: `𝒟_U(0)φ(e) = Ad(U_e)φ(e_+) - φ(e_-)` on a torus.
* `eq_zero_of_tree`: a function of the points which vanishes at the coarse points and is constant along the links of
  the tree `𝒯` vanishes (induction along the paths of the tree, `Lib.Misc.pred_point`).
* `tree_tgt_injective`, `tgt_not_coarse`: the end of a link of the tree determines the link and is not coarse; so
  there are at most as many links of the tree as internal points.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open YMFlow
open scoped Classical

variable {N : ℕ} {L : ℕ+}

/-- **`𝒟_U(0)φ(e) = Ad(U_e)φ(e_+) - φ(e_-)`** on a torus. -/
theorem gaugeDerivD_zero_T (U : Field (Torus L) (SU N)) (φ : Pt (Torus L) → Lie N) (e : Link (Torus L)) :
    gaugeDerivD U 0 φ e = adSU (U e) (φ e.tgt) - φ e.1 := by
  unfold gaugeDerivD
  have e1 : (fun s : ℝ => logSU (gaugeAct (fun x => expSU ((-s) • φ x)) (expMul 0 U) e * (U e)⁻¹)) =
      fun s => logSU (expSU ((-s) • φ e.1) * expSU (s • adSU (U e) (φ e.tgt))) := by
    funext s
    congr 1
    simp only [gaugeAct, expMul, Pi.zero_apply, YMFlow.Lib.SUChart.expSU_zero', one_mul]
    rw [← YMFlow.Lib.SUChart.expSU_neg]
    simp only [neg_smul, neg_neg]
    rw [mul_assoc (expSU _), YMFlow.Lib.SUChart.mul_expSU, ← YMFlow.Lib.SUChart.adSU_smul]
    group
  rw [e1]
  exact (YMFlow.Lib.Taylor.hasDerivAt_logSU_curve _ _).deriv

theorem inCoarseT_iff (b : ℕ) (x : Pt (Torus L)) : InCoarseT b x ↔ ∀ α, (x α).val % b = 0 := by
  unfold InCoarseT InCoarseZ liftPt
  refine forall_congr' fun α => ?_
  rw [Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero]

theorem mod_succ_of_lt {a b : ℕ} (h : a % b + 1 < b) : (a + 1) % b = a % b + 1 := by
  conv_lhs => rw [← Nat.mod_add_div a b, add_right_comm, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt h

variable {b : ℕ} {Lc : ℕ+}

/-- **A function constant along the tree and zero at the coarse points vanishes.** -/
theorem eq_zero_of_tree {M : Type} [Zero M] (h : (L : ℕ) = b * Lc) (v : Pt (Torus L) → M)
    (h0 : ∀ x, InCoarseT b x → v x = 0) (ht : ∀ x i, inTreeT b (x, i) → v (x + unit i) = v x) :
    ∀ x, v x = 0 := by
  suffices H : ∀ (n : ℕ) (x : Pt (Torus L)), ∑ α, (x α).val % b = n → v x = 0 from fun x => H _ x rfl
  intro n
  induction n with
  | zero =>
    intro x hx
    exact h0 x ((inCoarseT_iff b x).2 fun α => (Finset.sum_eq_zero_iff.1 hx) α (Finset.mem_univ _))
  | succ n ih =>
    intro x hx
    have hne : (Finset.univ.filter fun α : Dir => (x α).val % b ≠ 0).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hempty
      have : ∑ α, (x α).val % b = 0 := Finset.sum_eq_zero fun α hα => by simpa using hempty hα
      omega
    set i := (Finset.univ.filter fun α : Dir => (x α).val % b ≠ 0).max' hne
    have hi : (x i).val % b ≠ 0 := (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
    have hgt : ∀ l, i < l → (x l).val % b = 0 := fun l hl => by
      by_contra hc
      exact absurd hl (not_lt.2 (Finset.le_max' _ l (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)))
    obtain ⟨hx0, hmod, hother⟩ := YMFlow.Lib.Misc.pred_point h x i hi
    set x₀ := x - (unit i : Pt (Torus L))
    have hlt : (x₀ i).val % b + 1 < b := by
      have := Nat.mod_lt (x i).val (YMFlow.Lib.Misc.b_pos h)
      omega
    have htree : inTreeT b (x₀, i) := (YMFlow.Lib.Taylor.inTreeT_iff (b := b) _ _).2 ⟨hlt, fun l hl => by
      rw [hother l (ne_of_gt hl)]; exact hgt l hl⟩
    have hsum : ∑ α, (x₀ α).val % b = n := by
      have e1 := Finset.add_sum_erase Finset.univ (fun α => (x α).val % b) (Finset.mem_univ i)
      have e2 := Finset.add_sum_erase Finset.univ (fun α => (x₀ α).val % b) (Finset.mem_univ i)
      have e3 : ∑ α ∈ Finset.univ.erase i, (x₀ α).val % b = ∑ α ∈ Finset.univ.erase i, (x α).val % b :=
        Finset.sum_congr rfl fun α hα => by rw [hother α (Finset.ne_of_mem_erase hα)]
      omega
    rw [← hx0, ht x₀ i htree]
    exact ih x₀ hsum

/-- The residue of the end of a link of the tree in its direction. -/
theorem tgt_mod (h : (L : ℕ) = b * Lc) {x : Pt (Torus L)} {i : Dir} (he : inTreeT b (x, i)) :
    ((x + (unit i : Pt (Torus L))) i).val % b = (x i).val % b + 1 ∧
      ∀ l, i < l → ((x + (unit i : Pt (Torus L))) l).val % b = 0 := by
  obtain ⟨h1, h2⟩ := (YMFlow.Lib.Taylor.inTreeT_iff (b := b) x i).1 he
  have hv := YMFlow.Lib.Taylor.succ_val_lt h x i h1
  refine ⟨?_, fun l hl => ?_⟩
  · rw [YMFlow.Lib.Taylor.val_add_unit x i hv i, if_pos rfl]
    exact mod_succ_of_lt h1
  · rw [YMFlow.Lib.Taylor.val_add_unit x i hv l, if_neg (ne_of_gt hl)]
    exact h2 l hl

/-- The end of a link of the tree is not a coarse point. -/
theorem tgt_not_coarse (h : (L : ℕ) = b * Lc) {x : Pt (Torus L)} {i : Dir} (he : inTreeT b (x, i)) :
    ¬ InCoarseT b (x + (unit i : Pt (Torus L))) := by
  rw [inCoarseT_iff]
  intro hc
  have := (tgt_mod h he).1
  rw [hc i] at this
  omega

/-- **The end of a link of the tree determines the link.** -/
theorem tree_tgt_injective (h : (L : ℕ) = b * Lc) {x x' : Pt (Torus L)} {i i' : Dir}
    (he : inTreeT b (x, i)) (he' : inTreeT b (x', i')) (hxx : x + (unit i : Pt (Torus L)) = x' + unit i') : i = i' ∧ x = x' := by
  obtain ⟨a1, a2⟩ := tgt_mod h he
  obtain ⟨b1, b2⟩ := tgt_mod h he'
  have hii : i = i' := by
    rcases lt_trichotomy i i' with hl | hl | hl
    · have := a2 i' hl
      rw [hxx, b1] at this
      omega
    · exact hl
    · have := b2 i hl
      rw [← hxx, a1] at this
      omega
  subst hii
  exact ⟨rfl, add_right_cancel hxx⟩

end YMFlow.M3.Proofs.VacuumGraphs
