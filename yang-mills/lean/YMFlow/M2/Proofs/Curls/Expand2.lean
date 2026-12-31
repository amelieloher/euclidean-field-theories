module

public import YMFlow.M2.Proofs.Curls.Expand
public import YMFlow.M2.Proofs.Curls.Iter

/-!
# l.curls: the boundaries in all slots at link cubes, as a sum over plaquettes

`∂_last ∂_0 ⋯ ∂_k g` at the cubes of links `e_s` is `Σ_{p_s} Π_s sig(p_s,e_s) g(cubes of p_s)`, the sum
over the plaquettes around the `e_s`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Curls

open YMFlow

/-- The boundaries in the slots of a list, the first one outermost. -/
def bdL {n : ℕ} : List (Fin n) → Ch n → Ch n
  | [], g => g
  | s :: J, g => bdS s (bdL J g)

theorem bdL_append {n : ℕ} (s : Fin n) (g : Ch n) :
    ∀ J : List (Fin n), bdL (J ++ [s]) g = bdL J (bdS s g)
  | [] => rfl
  | t :: J => by simp only [List.cons_append, bdL, bdL_append s g J]

theorem bdUp_eq (k : ℕ) (w : Ch (k + 2)) : ∀ j, bdUp k j w = bdL ((List.range j).map (sl k)) w
  | 0 => rfl
  | j + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton, bdL_append, ← bdUp_eq k _ j]
    rfl

/-- **The expansion of the boundaries in several slots** through one-slot expansions. -/
theorem bdL_expand {n : ℕ} (K : Fin n → Finset Cell) (κ : Fin n → Cell → ℝ) :
    ∀ (J : List (Fin n)) (cs : Fin n → Cell), J.Nodup →
      (∀ s ∈ J, ∀ (h : Ch n) (cs' : Fin n → Cell), cs' s = cs s →
        bdS s h cs' = ∑ c ∈ K s, κ s c * h (Function.update cs' s c)) → ∀ g : Ch n,
      bdL J g cs = ∑ ds ∈ Fintype.piFinset (fun s => if s ∈ J then K s else {cs s}),
        (∏ s ∈ J.toFinset, κ s (ds s)) * g ds
  | [], cs, _, _, g => by
    simp only [List.not_mem_nil, if_false, List.toFinset_nil, Finset.prod_empty, one_mul]
    rw [Fintype.piFinset_singleton, Finset.sum_singleton]
    rfl
  | s :: J, cs, hnd, hK, g => by
    have hsJ : s ∉ J := (List.nodup_cons.1 hnd).1
    rw [bdL, hK s List.mem_cons_self (bdL J g) cs rfl]
    set Q : Fin n → Finset Cell := fun t => if t ∈ s :: J then K t else {cs t} with hQdef
    have hmaps : ∀ ds ∈ Fintype.piFinset Q, ds s ∈ K s := fun ds hds => by
      have := Fintype.mem_piFinset.1 hds s
      simpa [hQdef] using this
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hcQ : c ∈ Q s := by simp [hQdef, hc]
    rw [← Fintype.piFinset_update_singleton_eq_filter_piFinset_eq Q s hcQ]
    have hQc : Function.update Q s {c} =
        fun t => if t ∈ J then K t else {Function.update cs s c t} := by
      funext t
      by_cases hts : t = s
      · subst hts; simp [hsJ]
      · rw [Function.update_of_ne hts, Function.update_of_ne hts]
        simp [hQdef, hts]
    rw [hQc, bdL_expand K κ J (Function.update cs s c) hnd.of_cons (fun t ht h cs' hcs' => hK t
      (List.mem_cons_of_mem s ht) h cs' (by
        rw [hcs', Function.update_of_ne (by rintro rfl; exact hsJ ht)])) g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ds hds => ?_
    have hds_s : ds s = c := by
      have := Fintype.mem_piFinset.1 hds s
      simpa [hsJ] using this
    rw [List.toFinset_cons, Finset.prod_insert (by simpa using hsJ), hds_s, mul_assoc]

/-- The kernel of the boundary at a link, on cubes. -/
def kap (P : Finset (Plaq ℤ)) (e : Link ℤ) (c : Cell) : ℝ := ∑ p ∈ P.filter (fun p => pc p = c), sig p e

theorem kap_pc {P : Finset (Plaq ℤ)} {e : Link ℤ} {p : Plaq ℤ} (hp : p ∈ P) : kap P e (pc p) = sig p e := by
  unfold kap
  rw [Finset.sum_eq_single p]
  · intro b hb hbp
    exact absurd (pc_injective (Finset.mem_filter.1 hb).2) hbp
  · intro h
    exact absurd (Finset.mem_filter.2 ⟨hp, (rfl : pc p = pc p)⟩) h

theorem bdS_link {n : ℕ} (s : Fin n) (h : Ch n) (cs' : Fin n → Cell) (e : Link ℤ) (hs : cs' s = lc e)
    (P : Finset (Plaq ℤ)) (hP : ∀ p, HasLink p e → p ∈ P) :
    bdS s h cs' = ∑ c ∈ P.image pc, kap P e c * h (Function.update cs' s c) := by
  rw [bdS_apply, hs, bd_lc' _ e P hP, Finset.sum_image pc_injective.injOn]
  exact Finset.sum_congr rfl fun p hp => by rw [kap_pc hp]

/-- **The boundaries in all slots at link cubes** as a sum over plaquettes. -/
theorem dall_expand {k : ℕ} (g : Ch (k + 2)) (es : Fin (k + 2) → Link ℤ)
    (P : Fin (k + 2) → Finset (Plaq ℤ)) (hP : ∀ s p, HasLink p (es s) → p ∈ P s) :
    bdS (Fin.last (k + 1)) (bdUp k (k + 1) g) (fun s => lc (es s)) =
      ∑ ps ∈ Fintype.piFinset P, (∏ s, sig (ps s) (es s)) * g (fun s => pc (ps s)) := by
  set J : List (Fin (k + 2)) := Fin.last (k + 1) :: (List.range (k + 1)).map (sl k) with hJdef
  have hJ : bdS (Fin.last (k + 1)) (bdUp k (k + 1) g) = bdL J g := by rw [bdUp_eq]; rfl
  have hmem : ∀ s, s ∈ J := by
    intro s
    by_cases hs : s = Fin.last (k + 1)
    · simp [hJdef, hs]
    · obtain ⟨i, hi, rfl⟩ := exists_sl hs
      exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
  have hnd : J.Nodup := by
    refine List.nodup_cons.2 ⟨?_, List.Nodup.map_on (fun i hi j hj h => ?_) List.nodup_range⟩
    · simp only [List.mem_map, List.mem_range, not_exists, not_and]
      exact fun i _ h => sl_ne_last k i h
    · by_contra hij
      exact sl_ne (List.mem_range.1 hi) (List.mem_range.1 hj) hij h
  have hfin : J.toFinset = Finset.univ := Finset.eq_univ_of_forall fun s => List.mem_toFinset.2 (hmem s)
  rw [hJ, bdL_expand (fun s => (P s).image pc) (fun s => kap (P s) (es s)) J _ hnd
    (fun s _ h cs' hcs' => bdS_link s h cs' (es s) hcs' (P s) (hP s)) g]
  simp only [hmem, if_true, hfin]
  rw [Fintype.piFinset_image, Finset.sum_image fun ps _ ps' _ h => funext fun s =>
    pc_injective (congrFun h s)]
  refine Finset.sum_congr rfl fun ps hps => ?_
  congr 1
  exact Finset.prod_congr rfl fun s _ => kap_pc (Fintype.mem_piFinset.1 hps s)

end YMFlow.M2.Proofs.Curls
