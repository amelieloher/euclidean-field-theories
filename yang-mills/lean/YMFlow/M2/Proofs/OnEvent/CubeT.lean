module

public import YMFlow.M2.Proofs.OnEvent.Clauses

/-!
# OnEvent: the links of the cube `Y` and their lifts (09:322-334)

The links of `Y` on the torus have unique lifts in the cube of the same radius around a lift `o'` of the centre; a
sum over the links of the torus of terms which vanish with the field `B` is a sum over these lifts, and the periodic
field agrees with the lifted one up to the distance of the next copy of `Y`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open YMFlow YMFlow.M2 MeasureTheory

variable {N : ℕ}

open Classical in
/-- The links of the cube. -/
def cubeL (o : Pt ℤ) (R : ℕ) : Finset (Link ℤ) :=
  (cube_links_finite o R).toFinset.filter fun e => InCube o R e.tgt

theorem mem_cubeL {o : Pt ℤ} {R : ℕ} {e : Link ℤ} : e ∈ cubeL o R ↔ InCube o R e.1 ∧ InCube o R e.tgt := by
  simp [cubeL]

theorem proj_dvd {L : ℕ+} {x y : Pt ℤ} (h : proj L x = proj L y) (α : Dir) : ((L : ℕ) : ℤ) ∣ y α - x α := by
  have h1 : ((x α : ℤ) : ZMod L) = ((y α : ℤ) : ZMod L) := congrFun h α
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1

theorem proj_inj_of_lt {L : ℕ+} {x y : Pt ℤ} (h : proj L x = proj L y) (hd : ∀ α, |y α - x α| < ((L : ℕ) : ℤ)) :
    x = y := funext fun α => by
  have := Int.eq_zero_of_abs_lt_dvd (proj_dvd h α) (hd α)
  omega

theorem link_eq_of_near {L : ℕ+} {o : Pt ℤ} {R r : ℕ} (hL : R + r < (L : ℕ)) {e f : Link ℤ} (he : InCube o R e.1)
    (hf : InCube o r f.1) (h : projLink L e = projLink L f) : e = f := by
  refine Prod.ext (proj_inj_of_lt (Prod.ext_iff.1 h).1 fun α => ?_) (Prod.ext_iff.1 h).2
  have h1 := abs_le.1 (he α)
  have h2 := abs_le.1 (hf α)
  rw [abs_lt]
  constructor <;> omega

theorem tgt_apply (e : Link ℤ) : e.tgt = e.1 + unit e.2 := rfl

/-- A link of `Y` has a lift in the cube. -/
theorem exists_lift {L : ℕ+} {o : Pt ℤ} {R : ℕ} (hL : 2 * R + 1 < (L : ℕ)) {g : Link (Torus L)}
    (hg : LinkOfCubeT (proj L o) R g) : ∃ e ∈ cubeL o R, projLink L e = g := by
  obtain ⟨⟨z, hz, h1⟩, ⟨z', hz', h2⟩⟩ := hg
  have hp : proj L (o + z) = g.1 := by
    rw [h1]; funext α; simp [proj]
  have hp' : proj L (o + z + unit g.2) = proj L (o + z') := by
    have h3 : g.tgt = g.1 + unit g.2 := rfl
    rw [h3, ← hp] at h2
    have h4 : proj L (o + z + unit g.2) = proj L (o + z) + unit g.2 := by
      funext α
      simp only [proj, Pi.add_apply, Int.cast_add, unit]
      congr 1
      simp [Pi.single_apply, apply_ite (Int.cast : ℤ → ZMod L)]
    rw [h4, h2]; funext α; simp [proj]
  have hu : ∀ α, |(unit g.2 : Pt ℤ) α| ≤ 1 := fun α => by
    simp only [unit, Pi.single_apply]; split_ifs <;> simp
  have he : o + z + unit g.2 = o + z' := proj_inj_of_lt hp' fun α => by
    have a1 := abs_le.1 (hz α); have a2 := abs_le.1 (hz' α); have a3 := abs_le.1 (hu α)
    simp only [Pi.add_apply]
    rw [abs_lt]; constructor <;> omega
  refine ⟨(o + z, g.2), mem_cubeL.2 ⟨fun α => by simpa using hz α, fun α => ?_⟩, Prod.ext hp rfl⟩
  rw [tgt_apply, he]
  simpa using hz' α

theorem cubeLift_mem {L : ℕ+} {o : Pt ℤ} {R : ℕ} (B : Field (Torus L) (Lie N)) {e : Link ℤ} (he : e ∈ cubeL o R) :
    cubeLift o R B e = B (projLink L e) := if_pos (mem_cubeL.1 he)

theorem cubeLift_notMem {L : ℕ+} {o : Pt ℤ} {R : ℕ} (B : Field (Torus L) (Lie N)) {e : Link ℤ}
    (he : e ∉ cubeL o R) : cubeLift o R B e = 0 := if_neg fun h => he (mem_cubeL.2 h)

theorem cubeLift_le {L : ℕ+} (o : Pt ℤ) (R : ℕ) {B : Field (Torus L) (Lie N)} {P : ℝ} (hP : 0 ≤ P)
    (hB : ∀ f, ‖B f‖ ≤ P) (e : Link ℤ) : ‖cubeLift o R B e‖ ≤ P := by
  unfold cubeLift
  split_ifs
  · exact hB _
  · simpa using hP

/-- The periodic field agrees with the lifted one below the distance of the next copy. -/
theorem periodic_eq_cubeLift {L : ℕ+} {o : Pt ℤ} {R r : ℕ} (hL : 2 * R + 1 < (L : ℕ)) (hr : R + r < (L : ℕ))
    {B : Field (Torus L) (Lie N)} (hB : ∀ g, ¬ LinkOfCubeT (proj L o) R g → B g = 0) {f : Link ℤ}
    (hf : InCube o r f.1) : periodic L B f = cubeLift o R B f := by
  by_cases h : LinkOfCubeT (proj L o) R (projLink L f)
  · obtain ⟨e, he, hp⟩ := exists_lift hL h
    have := link_eq_of_near hr (mem_cubeL.1 he).1 hf hp
    subst this
    rw [cubeLift_mem B he]; rfl
  · have h1 : f ∉ cubeL o R := fun hc => h <| by
      obtain ⟨a, b⟩ := mem_cubeL.1 hc
      refine ⟨⟨f.1 - o, fun α => a α, ?_⟩, ⟨f.tgt - o, fun α => b α, ?_⟩⟩
      · funext α; simp [projLink, proj]
      · funext α
        show ((f.1 α : ℤ) : ZMod L) + (unit f.2 : Pt (Torus L)) α = _
        simp only [tgt_apply, proj, Pi.add_apply, Pi.sub_apply, unit, Pi.single_apply]
        split_ifs <;> push_cast <;> ring
    rw [cubeLift_notMem B h1]
    exact hB _ h

/-- **A sum over the links of the torus as a sum over the links of the cube.** -/
theorem sum_cube {L : ℕ+} {o : Pt ℤ} {R : ℕ} (hL : 2 * R + 1 < (L : ℕ)) {k : ℕ}
    {H : (Fin k → Link (Torus L)) → ℝ}
    (hH : ∀ c, (∃ i, ¬ LinkOfCubeT (proj L o) R (c i)) → H c = 0) :
    ∑ c, H c = ∑ cs ∈ Fintype.piFinset fun _ : Fin k => cubeL o R, H fun i => projLink L (cs i) := by
  classical
  symm
  refine Finset.sum_of_injOn (fun cs i => projLink L (cs i)) ?_ (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    (fun c _ hc => hH c ?_) fun _ _ => rfl
  · intro a ha b hb h
    funext i
    have h1 := Fintype.mem_piFinset.1 (Finset.mem_coe.1 ha) i
    have h2 := Fintype.mem_piFinset.1 (Finset.mem_coe.1 hb) i
    exact link_eq_of_near (by omega) (mem_cubeL.1 h1).1 (mem_cubeL.1 h2).1 (congrFun h i)
  · by_contra hn
    push Not at hn
    choose e he hp using fun i => exists_lift hL (hn i)
    exact hc ⟨e, Finset.mem_coe.2 (Fintype.mem_piFinset.2 he), funext hp⟩

/-- A sum over `ℤ⁴` of terms which vanish with the lifted field. -/
theorem tsum_cube {o : Pt ℤ} {R k : ℕ} {H : (Fin k → Link ℤ) → ℝ} (hH : ∀ c, (∃ i, c i ∉ cubeL o R) → H c = 0) :
    ∑' c, H c = ∑ cs ∈ Fintype.piFinset fun _ : Fin k => cubeL o R, H cs :=
  tsum_eq_sum fun c hc => hH c (by
    by_contra h
    push Not at h
    exact hc (Fintype.mem_piFinset.2 h))

theorem card_cubeL (o : Pt ℤ) (R : ℕ) : (cubeL o R).card ≤ (2 * R + 1) ^ 4 * 4 := by
  classical
  have h1 : cubeL o R ⊆ (Fintype.piFinset fun α => Finset.Icc (o α - R) (o α + R)) ×ˢ (Finset.univ : Finset Dir) :=
    fun e he => by
      refine Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun α => ?_, Finset.mem_univ _⟩
      have := abs_le.1 ((mem_cubeL.1 he).1 α)
      rw [Finset.mem_Icc]; omega
  refine (Finset.card_le_card h1).trans (le_of_eq ?_)
  rw [Finset.card_product, Fintype.card_piFinset, Finset.card_univ]
  have h2 : ∀ α, (Finset.Icc (o α - R) (o α + R)).card = 2 * R + 1 := fun α => by rw [Int.card_Icc]; omega
  simp [h2]

end YMFlow.M2.Proofs.OnEvent
