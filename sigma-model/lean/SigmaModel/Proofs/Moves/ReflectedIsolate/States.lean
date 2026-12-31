module

public import SigmaModel.Proofs.Moves.ReflectedIsolate.Copies
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-!
# Intermediate fields for CompactReflectedIsolate (P2:L1201–1207)
-/

@[expose] public section

open SigmaModel.Compact

namespace SigmaModel.ReflectedIsolate

variable {R n : ℕ} [NeZero R] (H : Geometry R)

structure Inputs (H : Geometry R) (n : ℕ) where
  τ : ℝ
  pos : 0 < τ
  q : Config (Site R R) n
  q' : Config (Site R R) n
  chart_q : q ∈ chart τ
  chart_q' : q' ∈ chart τ
  agree : ∀ x ∉ copySet H (false,false) (false,false), q x = q' x

variable (Q : Inputs H n)

/-- The field after changing the copies indexed by T. -/
noncomputable def state (S : Half) (T : Finset Half) : Config (Site R R) n := by
  classical
  exact fun x => if ∃ I ∈ T, x ∈ copySet H S I then Q.q' (folded H S x)
    else Q.q (folded H S x)

theorem state_near (S I : Half) (T : Finset Half) (r : ℕ) (hr : r ≤ H.s+1)
    (x : Site R R) (hx : x ∈ neighbourhood (copySet H S I) r) :
    state H Q S T x = if I ∈ T then Q.q' (folded H S x) else Q.q (folded H S x) := by
  classical
  by_cases he : ∃ J : Half, x ∈ copySet H S J
  · obtain ⟨J,hJ⟩ := he
    have hji := copy_neigh_disjoint H S I J r hr x hx hJ
    subst J
    have h : (∃ J ∈ T, x ∈ copySet H S J) ↔ I ∈ T := by
      constructor
      · rintro ⟨J,hJT,hxJ⟩
        rwa [← copy_neigh_disjoint H S I J r hr x hx hxJ] at hJT
      · exact fun hIT => ⟨I,hIT,hJ⟩
    simp [state,h]
  · have hq := Q.agree _ (fun h => he ((folded_preimage H S x).mp h))
    have ht : ¬ ∃ J ∈ T, x ∈ copySet H S J := by
      rintro ⟨J,_,hJ⟩
      exact he ⟨J,hJ⟩
    simp [state, ht, ← hq]

theorem state_empty (S : Half) : state H Q S ∅ = Q.q ∘ folded H S := by
  funext x
  simp [state, Function.comp_apply]

theorem state_univ (S : Half) : state H Q S Finset.univ = Q.q' ∘ folded H S := by
  funext x
  by_cases h : ∃ I : Half, x ∈ copySet H S I
  · simp [state,h,Function.comp_apply]
  · have hq := Q.agree _ (fun hx => h ((folded_preimage H S x).mp hx))
    simp [state,h,Function.comp_apply,hq]

theorem state_insert_out (S I : Half) (T : Finset Half) (x : Site R R)
    (hx : x ∉ copySet H S I) :
    state H Q S T x = state H Q S (insert I T) x := by
  classical
  have h : (∃ J ∈ insert I T, x ∈ copySet H S J) ↔
      ∃ J ∈ T, x ∈ copySet H S J := by
    simp only [Finset.mem_insert]
    constructor
    · rintro ⟨J,hJ,hxJ⟩
      rcases hJ with rfl | hJ
      · exact (hx hxJ).elim
      · exact ⟨J,hJ,hxJ⟩
    · rintro ⟨J,hJ,hxJ⟩
      exact ⟨J,Or.inr hJ,hxJ⟩
  simp only [state,h]

theorem folded_bond (S : Half) (e : Bond R) :
    folded H S e.tip = folded H S e.1 ∨
    folded H S e.tip = folded H S e.1 + step R R e.2 ∨
    folded H S e.tip + step R R e.2 = folded H S e.1 := by
  have hR : 2*H.m+1 < R := by have := H.large; have := H.side; omega
  obtain ⟨x,i⟩ := e
  fin_cases i
  · rcases reflectedAxis_step H.a.1 H.m hR S.1 x.1 with he | he | he
    · exact Or.inl (Prod.ext he (by simp [folded,Bond.tip,step]))
    · exact Or.inr (Or.inl (Prod.ext he (by simp [folded,Bond.tip,step])))
    · exact Or.inr (Or.inr (Prod.ext he (by simp [folded,Bond.tip,step])))
  · rcases reflectedAxis_step H.a.2 H.m hR S.2 x.2 with he | he | he
    · exact Or.inl (Prod.ext (by simp [folded,Bond.tip,step]) he)
    · exact Or.inr (Or.inl (Prod.ext (by simp [folded,Bond.tip,step]) he))
    · exact Or.inr (Or.inr (Prod.ext (by simp [folded,Bond.tip,step]) he))

theorem folded_chord (S : Half) (e : Bond R) {τ : ℝ} (hτ : 0 < τ)
    {q : Config (Site R R) n} (hq : q ∈ chart τ) :
    ‖(q (folded H S e.1) : Amb n) - (q (folded H S e.tip) : Amb n)‖ < τ := by
  rcases folded_bond H S e with h | h | h
  · simpa [h] using hτ
  · rw [h]
    exact hq (folded H S e.1,e.2)
  · rw [norm_sub_rev, ← h]
    exact hq (folded H S e.tip,e.2)

theorem state_chart (S : Half) (T : Finset Half) : state H Q S T ∈ chart Q.τ := by
  classical
  intro e
  have hd : siteDist e.1 e.tip ≤ 1 := Bg.PathGeometry.dist_step_le e
  have hd' : siteDist e.tip e.1 ≤ 1 := by rwa [Bg.PathGeometry.dist_comm]
  by_cases he : ∃ I : Half, e.1 ∈ copySet H S I ∨ e.tip ∈ copySet H S I
  · obtain ⟨I,hI⟩ := he
    have hn₀ : e.1 ∈ neighbourhood (copySet H S I) 1 :=
      (mem_neighbourhood_iff _ _ _).mpr (hI.elim
        (fun h => ⟨e.1,h,by simp [siteDist]⟩) (fun h => ⟨e.tip,h,hd⟩))
    have hn₁ : e.tip ∈ neighbourhood (copySet H S I) 1 :=
      (mem_neighbourhood_iff _ _ _).mpr (hI.elim
        (fun h => ⟨e.1,h,hd'⟩) (fun h => ⟨e.tip,h,by simp [siteDist]⟩))
    unfold chord
    rw [state_near H Q S I T 1 (by omega) _ hn₀,
      state_near H Q S I T 1 (by omega) _ hn₁]
    by_cases h : I ∈ T
    · simpa [h] using folded_chord H S e Q.pos Q.chart_q'
    · simpa [h] using folded_chord H S e Q.pos Q.chart_q
  · have h₀ : ¬ ∃ I ∈ T, e.1 ∈ copySet H S I := by
      rintro ⟨I,_,hI⟩
      exact he ⟨I,Or.inl hI⟩
    have h₁ : ¬ ∃ I ∈ T, e.tip ∈ copySet H S I := by
      rintro ⟨I,_,hI⟩
      exact he ⟨I,Or.inr hI⟩
    simpa [chord,state,h₀,h₁] using folded_chord H S e Q.pos Q.chart_q

theorem state_match (S I : Half) (T T' : Finset Half)
    (ht : I ∈ T ↔ unionHalf S I ∈ T') :
    (copyMatch H S I).agree (state H Q S T) (state H Q (false,false) T') := by
  intro x
  let z := (copyNeighbourhood H S I H.s).symm x
  have hx : copyEquiv H.a H.m S I z.val = x.val :=
    congrArg Subtype.val ((copyNeighbourhood H S I H.s).apply_symm_apply x)
  let y := (copyNeighbourhood H (false,false) (unionHalf S I) H.s) z
  have hi := offset_near H (r := H.s) (by omega) z.property
  have hf₀ : folded H S x.val = H.a+z.val := by
    have h := fold_copy H S I z.val ⟨hi.2.1.le,hi.2.2.2.le⟩
    rwa [hx] at h
  have hf₁ : folded H (false,false) y.val = H.a+z.val :=
    fold_copy H (false,false) (unionHalf S I) z.val ⟨hi.2.1.le,hi.2.2.2.le⟩
  change state H Q S T x.val = state H Q (false,false) T' y.val
  rw [state_near H Q S I T H.s (by omega) _ x.property,
    state_near H Q (false,false) (unionHalf S I) T' H.s (by omega) _ y.property,
    hf₀,hf₁]
  simp [ht]

end SigmaModel.ReflectedIsolate
