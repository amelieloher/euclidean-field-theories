module

public import SigmaModel.Proofs.Compact.MinimumMatch.FineDistance

/-!
# Fine singleton neighbourhoods inside a matched block patch, P2:L973–978,
L1059–1068.
-/

public section

namespace SigmaModel.CompactMinimumComparison

open Compact

/-- A fine graph neighbourhood lies inside a larger block neighbourhood. -/
theorem fine_neighbourhood_in_patch (g : Grid) (hg : g.Legal) (o : g.Y)
    (x y : g.X) (r t s : ℕ) (ht : t ≤ r)
    (hs : s + 4 * (g.L + 1) ≤ g.L * (r - t))
    (hx : siteDist o (g.index x) ≤ t) (hy : siteDist y x ≤ s) :
    g.index y ∈ neighbourhood ({o} : Finset g.Y) r := by
  have h := coarse_dist_le_fine g hg y x
  have hL : 0 < g.L := by have := hg.2.1; omega
  have hc : siteDist (g.index y) (g.index x) ≤ r - t :=
    Nat.le_of_mul_le_mul_left (h.trans ((Nat.add_le_add_right hy _).trans hs)) hL
  have ht' := Bg.PathGeometry.dist_triangle (g.index y) (g.index x) o
  rw [Bg.PathGeometry.dist_comm (g.index x) o] at ht'
  exact (mem_single_neighbourhood _ _ _).2 (by omega)

/-- The cut margin of a coarse coordinate gives a fine margin for every
site in its interval. -/
theorem fine_axis_margin (g : Grid) (hg : g.Legal) (x : g.X) (j : Fin 2)
    (s : ℕ) (Lmargin : ℕ) (hs : s + 2 ≤ g.L * Lmargin)
    (h₀ : Lmargin ≤ axisVal (g.index x) j)
    (h₁ : axisVal (g.index x) j + Lmargin + 1 ≤ g.coarse) :
    s + 1 ≤ axisVal x j ∧ axisVal x j + s + 2 ≤ g.fine := by
  have hp := partition_index g hg x j
  change axisStart g.L g.remainder (axisVal (g.index x) j) ≤ axisVal x j ∧
    axisVal x j < axisStart g.L g.remainder (axisVal (g.index x) j + 1) at hp
  unfold axisStart at hp
  have hlow := Nat.mul_le_mul_left g.L h₀
  have hupp := Nat.mul_le_mul_left g.L h₁
  rw [Nat.mul_add, Nat.mul_succ, Nat.mul_add] at hupp
  have hEnd : g.L * g.coarse + g.remainder = g.fine := by
    unfold Grid.remainder
    have := hg.2.2.1
    omega
  have hmin : min (axisVal (g.index x) j + 1) g.remainder ≤ g.remainder := min_le_right _ _
  rw [Nat.mul_succ] at hp
  omega

/-- The induced fine match on a singleton inside the common block patch. -/
@[expose] noncomputable def liftedSingletonMatch
    {g g' : Grid} (hg : g.Legal) (hg' : g'.Legal)
    {o : g.Y} {o' : g'.Y} {r s : ℕ} (hr : r + g.L ≤ s)
    (m : Match ({o} : Finset g.Y) ({o'} : Finset g'.Y) s)
    (hl : g.L = g'.L) (hf : m.sameGrid = true → g.fine = g'.fine)
    (hf' : m.sameGrid = false → g.fine ≤ g'.fine)
    (hsame : m.sameGrid = false → g'.remainder = 0)
    (hsize : 2 * (g.L * (2 * r + 1)) < g.fine)
    (x : FinePatch g o r) (t u : ℕ) (ht : t ≤ r)
    (hx : siteDist o (g.index x.val) ≤ t)
    (hu : u + 4 * (g.L + 1) ≤ g.L * (r - t)) :
    Match ({x.val} : Finset g.X)
      ({(finePatchEquiv hg hg' hr m hl hf hsame x).val} : Finset g'.X) u := by
  let F := finePatchEquiv hg hg' hr m hl hf hsame
  let x' := F x
  have hd (a b : FinePatch g o r) : siteDist (F a).val (F b).val = siteDist a.val b.val :=
    finePatchEquiv_dist hg hg' hr m hl hf hf' hsame hsize a b
  have hx' : siteDist o' (g'.index x'.val) ≤ t := by
    rw [finePatchEquiv_index hg hg' hr m hl hf hsame x, singleton_match_dist m]
    exact hx
  let incl (y : neighbourhood ({x.val} : Finset g.X) u) : FinePatch g o r :=
    ⟨y.val, fine_neighbourhood_in_patch g hg o x.val y.val r t u ht hu hx
      ((mem_single_neighbourhood _ _ _).1 y.property)⟩
  let incl' (y : neighbourhood ({x'.val} : Finset g'.X) u) : FinePatch g' o' r :=
    ⟨y.val, fine_neighbourhood_in_patch g' hg' o' x'.val y.val r t u ht
      (by simpa only [← hl] using hu) hx' ((mem_single_neighbourhood _ _ _).1 y.property)⟩
  let f (y : neighbourhood ({x.val} : Finset g.X) u) :
      neighbourhood ({x'.val} : Finset g'.X) u :=
    ⟨(F (incl y)).val, (mem_single_neighbourhood _ _ _).2
      (by rw [hd]; exact (mem_single_neighbourhood _ _ _).1 y.property)⟩
  let inv (y : neighbourhood ({x'.val} : Finset g'.X) u) :
      neighbourhood ({x.val} : Finset g.X) u :=
    ⟨(F.symm (incl' y)).val, (mem_single_neighbourhood _ _ _).2
      (by rw [← hd, Equiv.apply_symm_apply]; exact (mem_single_neighbourhood _ _ _).1 y.property)⟩
  let E : neighbourhood ({x.val} : Finset g.X) u ≃
      neighbourhood ({x'.val} : Finset g'.X) u := {
    toFun := f
    invFun := inv
    left_inv := fun y => by
      apply Subtype.ext
      change (F.symm (F (incl y))).val = y.val
      rw [Equiv.symm_apply_apply]
    right_inv := fun y => by
      apply Subtype.ext
      change (F (F.symm (incl' y))).val = y.val
      rw [Equiv.apply_symm_apply]
  }
  let sh (j : Fin 2) : ℤ :=
    if m.sameGrid then
      if m.sign j = 1 then g.L * m.shift j
        else g.L * (m.shift j + 1) + 2 * g.remainder - 1
    else g.L * m.shift j - g.remainder
  refine {
    equiv := E
    changed := ?_
    adjacency := fun a b => by
      change siteDist (F (incl a)).val (F (incl b)).val = 1 ↔ siteDist a.val b.val = 1
      rw [hd]
    sign := m.sign
    shift := sh
    sign_ok := m.sign_ok
    sameGrid := m.sameGrid
    same_side := hf
    cross := fun h => ⟨hf' h, (m.cross h).2⟩
    coordinate := ?_
    margin := ?_
    target_margin := ?_
  }
  · intro y
    simp only [Finset.mem_singleton]
    constructor
    · intro hy
      change (F (incl y)).val = (F x).val
      exact congrArg (fun z : FinePatch g o r => (F z).val) (Subtype.ext hy)
    · intro hy
      have he : F (incl y) = F x := Subtype.ext hy
      exact congrArg Subtype.val (F.injective he)
  · intro y
    dsimp only
    intro j
    have h := finePatchEquiv_coordinate hg hg' hr m hl hf hsame (incl y) j
    dsimp only at h
    have he : ((![((y.val.1.val : ℤ)), ((y.val.2.val : ℤ))] : Fin 2 → ℤ) j) =
        axisVal y.val j := by fin_cases j <;> simp [axisVal]
    have he' : ((![(((E y).val.1.val : ℤ)), (((E y).val.2.val : ℤ))] : Fin 2 → ℤ) j) =
        axisVal (E y).val j := by fin_cases j <;> simp [axisVal]
    rw [he, he']
    change if m.sameGrid then (axisVal (F (incl y)).val j : ℤ) =
      m.sign j * axisVal y.val j + sh j else
      ((axisVal (F (incl y)).val j : ℤ) : ZMod g'.fine) =
        ((m.sign j * axisVal y.val j + sh j : ℤ) : ZMod g'.fine)
    cases hsg : m.sameGrid
    · have hsign := (m.cross hsg).2 j
      simp only [sh, hsg, Bool.false_eq_true, ite_false, hsign, one_mul]
      convert h.2 hsg using 1
      congr 1
      ring
    · rcases m.sign_ok j with hsign | hsign
      · simpa only [sh, hsg, ite_true, hsign, one_mul] using (h.1 hsg).1 hsign
      · simp only [sh, hsg, ite_true, hsign, neg_one_mul, Int.reduceNeg, Int.reduceEq,
          ite_false]
        rw [(h.1 hsg).2 hsign]
        ring
  · intro y hy j htr
    have hy' : y = x.val := Finset.mem_singleton.mp hy
    subst y
    have htrans : m.sameGrid = false ∨ m.sign j ≠ 1 ∨ m.shift j ≠ 0 := by
      by_contra hn
      have hsg : m.sameGrid = true := by cases hsg : m.sameGrid <;> simp_all
      have hs : m.sign j = 1 := by tauto
      have hsh : m.shift j = 0 := by tauto
      simp [sh, hsg, hs, hsh] at htr
    have hm := m.margin o (Finset.mem_singleton_self _) j htrans
    have hm' : s + 1 ≤ axisVal o j ∧ axisVal o j + s + 2 ≤ g.coarse := by
      fin_cases j <;> simpa [axisVal] using hm
    obtain ⟨hcl, hcl'⟩ := coord_close o (g.index x.val) j t hx (by omega) (by omega)
    have hmargin := fine_axis_margin g hg x.val j u (r - t)
      (by linarith [hu]) (by omega) (by omega)
    fin_cases j <;> simpa [axisVal] using hmargin
  · intro y hy j hsg htr
    have hy' : y = x'.val := Finset.mem_singleton.mp hy
    subst y
    have htrans : m.sign j ≠ 1 ∨ m.shift j ≠ 0 := by
      by_contra hn
      have hs : m.sign j = 1 := by tauto
      have hsh : m.shift j = 0 := by tauto
      simp [sh, hsg, hs, hsh] at htr
    have hm := m.target_margin o' (Finset.mem_singleton_self _) j hsg htrans
    have hm' : s + 1 ≤ axisVal o' j ∧ axisVal o' j + s + 2 ≤ g'.coarse := by
      fin_cases j <;> simpa [axisVal] using hm
    obtain ⟨hcl, hcl'⟩ := coord_close o' (g'.index x'.val) j t hx' (by omega) (by omega)
    have hmargin := fine_axis_margin g' hg' x'.val j u (r - t)
      (by rw [← hl]; linarith [hu]) (by omega) (by omega)
    fin_cases j <;> simpa [axisVal] using hmargin

/-- The restricted fine match reads the same fine-patch equivalence. -/
theorem liftedSingletonMatch_apply
    {g g' : Grid} (hg : g.Legal) (hg' : g'.Legal)
    {o : g.Y} {o' : g'.Y} {r s : ℕ} (hr : r + g.L ≤ s)
    (m : Match ({o} : Finset g.Y) ({o'} : Finset g'.Y) s)
    (hl : g.L = g'.L) (hf : m.sameGrid = true → g.fine = g'.fine)
    (hf' : m.sameGrid = false → g.fine ≤ g'.fine)
    (hsame : m.sameGrid = false → g'.remainder = 0)
    (hsize : 2 * (g.L * (2 * r + 1)) < g.fine)
    (x : FinePatch g o r) (t u : ℕ) (ht : t ≤ r)
    (hx : siteDist o (g.index x.val) ≤ t)
    (hu : u + 4 * (g.L + 1) ≤ g.L * (r - t))
    (y : neighbourhood ({x.val} : Finset g.X) u) :
    ((liftedSingletonMatch hg hg' hr m hl hf hf' hsame hsize x t u ht hx hu).equiv y).val =
      (finePatchEquiv hg hg' hr m hl hf hsame
        ⟨y.val, fine_neighbourhood_in_patch g hg o x.val y.val r t u ht hu hx
          ((mem_single_neighbourhood _ _ _).1 y.property)⟩).val := rfl

end SigmaModel.CompactMinimumComparison
