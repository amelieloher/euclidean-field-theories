module

public import YMFlow.M456.Statements.Common
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.LatticeSym.LatticeSym03
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc04

/-!
# x.rootcomparisons: the weights of (e.farterms) have a bounded sum

`dist(x, p) ≥ |x - p_0| - 1` for the lower corner `p_0` of `p`, so `Σ_p e^{-c dist(x,p)} ≤ 16 e^c B_1(c/4)⁴`
on every torus.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.RootComparisons

open YMFlow YMFlow.M456

variable {L : ℕ+}

theorem cabs_le_one_of {v : Torus L} (h : v = 0 ∨ v = 1) : CoordAbs.cabs v ≤ 1 := by
  rcases h with rfl | rfl
  · rw [YMFlow.Lib.Misc.cabs_zero]; exact Nat.zero_le 1
  · exact YMFlow.Lib.Misc.cabs_one_le

theorem pdist_add_self_le (a w : Pt (Torus L)) (hw : ∀ m, w m = 0 ∨ w m = 1) : pdist (a + w) a ≤ 1 := by
  unfold pdist
  refine Finset.sup_le fun m _ => ?_
  have : (a + w) m - a m = w m := by simp
  rw [this]
  exact cabs_le_one_of (hw m)

theorem unit_add_apply_01 {i j : Dir} (hij : i < j) (m : Dir) :
    ((unit i : Pt (Torus L)) + (unit j : Pt (Torus L))) m = 0 ∨ ((unit i : Pt (Torus L)) + (unit j : Pt (Torus L))) m = 1 := by
  have hne : i ≠ j := ne_of_lt hij
  by_cases h : m = i
  · subst h; right; simp [unit, hne]
  · by_cases h' : m = j
    · subst h'; right; simp [unit, h]
    · left; simp [unit, h, h']

/-- The vertices of a plaquette are within distance one of its lower corner. -/
theorem pdist_vertex_le (p : Plaq (Torus L)) (k : Fin 4) :
    pdist (p.links k).1 p.1 ≤ 1 ∧ pdist (p.links k).tgt p.1 ≤ 1 := by
  obtain ⟨a, ⟨⟨i, j⟩, hij⟩⟩ := p
  have z0 : pdist a a ≤ 1 := by rw [YMFlow.Lib.LatticeSym.pdist_self]; exact Nat.zero_le 1
  have u1 : ∀ i' : Dir, pdist (a + unit i') a ≤ 1 := fun i' =>
    pdist_add_self_le a _ fun m => by
      rw [YMFlow.Lib.Misc.unit_apply_LinkRP]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
  have u2 : pdist (a + unit i + unit j) a ≤ 1 := by
    rw [add_assoc]; exact pdist_add_self_le a _ (unit_add_apply_01 hij)
  have u3 : pdist (a + unit j + unit i) a ≤ 1 := by
    rw [add_assoc, add_comm (unit j)]; exact pdist_add_self_le a _ (unit_add_apply_01 hij)
  fin_cases k <;> simp only [Plaq.links, Link.tgt] <;> simp [z0, u1, u2, u3]

theorem pdist_le_plaqVertDist (x : Pt (Torus L)) (p : Plaq (Torus L)) :
    pdist x p.1 ≤ plaqVertDist x p + 1 := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty
    (fun k : Fin 4 => min (pdist x (p.links k).1) (pdist x (p.links k).tgt))
  unfold plaqVertDist
  rw [hk]
  obtain ⟨h1, h2⟩ := pdist_vertex_le p k
  rcases min_choice (pdist x (p.links k).1) (pdist x (p.links k).tgt) with h | h
  · rw [h]
    have := YMFlow.Lib.LatticeSym.pdist_triangle_Realise x (p.links k).1 p.1
    omega
  · rw [h]
    have := YMFlow.Lib.LatticeSym.pdist_triangle_Realise x (p.links k).tgt p.1
    omega

/-- The weights of (e.farterms) have a sum bounded independently of the side. -/
theorem sum_exp_plaqVertDist_le {c : ℝ} (hc : 0 < c) (x : Pt (Torus L)) :
    ∑ p : Plaq (Torus L), Real.exp (-(c * (plaqVertDist x p : ℝ))) ≤
      16 * Real.exp c * YMFlow.Lib.Graphs.B1 (c / 4) ^ 4 := by
  have h1 : ∀ p : Plaq (Torus L), Real.exp (-(c * (plaqVertDist x p : ℝ))) ≤
      Real.exp c * Real.exp (-(c * (pdist x p.1 : ℝ))) := by
    intro p
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : (pdist x p.1 : ℝ) ≤ plaqVertDist x p + 1 := by exact_mod_cast pdist_le_plaqVertDist x p
    nlinarith
  refine (Finset.sum_le_sum fun p _ => h1 p).trans ?_
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have hcard : (Fintype.card {ij : Dir × Dir // ij.1 < ij.2} : ℝ) ≤ 16 := by
    have := Fintype.card_subtype_le (fun ij : Dir × Dir => ij.1 < ij.2)
    have h2 : Fintype.card (Dir × Dir) = 16 := by simp
    exact_mod_cast this.trans h2.le
  have hs := YMFlow.Lib.Graphs.sum_pdist_right_le hc x
  have hs0 : 0 ≤ ∑ y : Pt (Torus L), Real.exp (-(c * (pdist x y : ℝ))) :=
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have he := Real.exp_pos c
  calc Real.exp c * ((Fintype.card {ij : Dir × Dir // ij.1 < ij.2} : ℝ) *
        ∑ y : Pt (Torus L), Real.exp (-(c * (pdist x y : ℝ))))
      ≤ Real.exp c * (16 * YMFlow.Lib.Graphs.B1 (c / 4) ^ 4) := by
        gcongr
    _ = _ := by ring

end YMFlow.M456.Proofs.RootComparisons
