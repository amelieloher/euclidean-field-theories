module

public import SigmaModel.Proofs.Drift.FiniteSide.SmoothTail

/-!
# Translation of short lifted terms (L6891–L6905, L6913–L6919, L6944)

Bulk agreement makes the small-support part translation covariant on any long torus.
-/

public section

namespace SigmaModel.CountIntrinsicSmooth

open Classical DriftFiniteSide

variable {G : Type} [AddCommGroup G]

private theorem sites_shift (T : Periods G) (c : G) (E : Finset (EdgeOf G)) :
    T.sites (E.image fun e => (e.1 + c, e.2)) = (T.sites E).image (· + c) := by
  simp only [Periods.sites, Finset.image_union, Finset.image_image]
  congr 1
  congr 1
  funext e
  simp [Periods.tip, add_right_comm]

private theorem small_lift_shift (T : Periods G) (w : ℝ) (P : Finset G) (c : G)
    (h : HasSmallLift T w P) : HasSmallLift T w (P.image (· + c)) := by
  obtain ⟨Q, ⟨a, ha⟩, hQ⟩ := h
  let d := T.lift c
  refine ⟨Q.image (· + d), ⟨a + d, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simpa only [add_sub_add_right_eq_sub] using ha y hy
  · rw [← hQ, Finset.image_image, Finset.image_image]
    congr 1
    funext x
    simp [d, T.proj_lift]

private theorem small_lift_shift_iff (T : Periods G) (w : ℝ) (P : Finset G) (c : G) :
    HasSmallLift T w (P.image (· + c)) ↔ HasSmallLift T w P := by
  refine ⟨fun h => ?_, small_lift_shift T w P c⟩
  have hh := small_lift_shift T w (P.image (· + c)) (-c) h
  rw [Finset.image_image] at hh
  have he : ((fun x : G => x + -c) ∘ (· + c)) = id := by
    funext x
    simp
  rwa [he, Finset.image_id] at hh

/-- On supports with a small lift, bulk agreement transfers translations to the torus. -/
theorem small_term_translate {n r M : ℕ} {u s δ ω w : ℝ}
    {sym : Finset (Bool × Bool × Bool)} {T : Periods G} {D : BulkPart ℝ n}
    {F : TermFamily ℝ n G} {K : WeightFamily ℝ n G}
    (hD : D.IsRegular sym r M u s δ ω) (hF : F.IsRegular T r M u s δ)
    (hA : D.Agrees T w F K) (hw : 4 ≤ w) (hT : T.Long w)
    (c o : G) (P : Finset G) (E : Finset (EdgeOf G)) (hP : HasSmallLift T w P)
    (q : Config G n) :
    F (o + c) (P.image (· + c)) (E.image fun e => (e.1 + c, e.2)) q =
      F o P E (fun x => q (x + c)) := by
  by_cases hvalid : o ∈ T.sites E ∧ T.sites E ⊆ P
  · obtain ⟨Q, hQ, hQP⟩ := hP
    obtain ⟨X, hX, hXE⟩ := smallSupport_lift_graph hw hT hQ hQP hvalid.2
    obtain ⟨a, ha, ha'⟩ := Finset.mem_image.mp
      (hQP.symm ▸ hvalid.2 hvalid.1 : o ∈ Q.image T.proj)
    let d := T.lift c
    have hd : T.proj d = c := T.proj_lift c
    let Q' := Q.image (· + d)
    let X' := X.image fun e => (e.1 + d, e.2)
    have hQ' : IsSmallSet w Q' := by
      obtain ⟨b, hb⟩ := hQ
      refine ⟨b + d, ?_⟩
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      simpa only [add_sub_add_right_eq_sub] using hb y hy
    have hX' : Periods.plane.sites X' ⊆ Q' := by
      intro x hx
      simp only [X', Periods.sites, Finset.mem_union, Finset.mem_image] at hx
      obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ | ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hx
      · have hm : z.1 ∈ Periods.plane.sites X := by
          let _ : DecidableEq Lattice := Classical.decEq _
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hz)
        exact Finset.mem_image_of_mem _ (hX hm)
      · have he : Periods.plane.tip (z.1 + d, z.2) = Periods.plane.tip z + d := by
          simp [Periods.tip, add_right_comm]
        rw [he]
        have hm : Periods.plane.tip z ∈ Periods.plane.sites X := by
          let _ : DecidableEq Lattice := Classical.decEq _
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem Periods.plane.tip hz)
        exact Finset.mem_image_of_mem _ (hX hm)
    have hQP' : Q'.image T.proj = P.image (· + c) := by
      rw [← hQP]
      simp only [Q', Finset.image_image]
      congr 1
      funext x
      simp [hd]
    have hXE' : X'.image T.projEdge = E.image (fun e => (e.1 + c, e.2)) := by
      rw [← hXE]
      simp only [X', Finset.image_image]
      congr 1
      funext x
      simp [Periods.projEdge, hd]
    have h1 := (hA Q' X' hQ' hX' q).1 (a + d) (Finset.mem_image_of_mem _ ha)
    rw [map_add, ha', hd, hQP', hXE'] at h1
    have h2 := (hA Q X hQ hX (fun x => q (x + c))).1 a ha
    rw [ha', hQP, hXE] at h2
    rw [h1, h2]
    simpa only [Q', X', map_add, hd] using
      (hD.translate d a Q X (fun x => q (T.proj x))).1
  · have hzero : F o P E = 0 := by
      by_contra hn
      exact hvalid ⟨(hF.supp _ _ _ hn).1, (hF.supp _ _ _ hn).2.1⟩
    have hzero' : F (o + c) (P.image (· + c))
        (E.image fun e => (e.1 + c, e.2)) = 0 := by
      by_contra hn
      obtain ⟨ho, hs, _⟩ := hF.supp _ _ _ hn
      rw [sites_shift] at ho hs
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp ho
      have hxo : x = o := add_right_cancel he
      exact hvalid ⟨hxo ▸ hx, (Finset.image_subset_image_iff
        (Equiv.addRight c).injective).mp hs⟩
    rw [hzero, hzero']
    rfl

variable [Fintype G] {n : ℕ}

/-- The angle sum restricted to supports which have small plane lifts. -/
@[expose] noncomputable def smallAnglesSum (T : Periods G) (w : ℝ)
    (F : TermFamily ℝ n G) {e v : Amb n} (h : IsFrame e v) (θ : G → ℝ) : ℝ :=
  ∑ o, ∑ p : Finset G × Finset (EdgeOf G),
    if HasSmallLift T w p.1 then termAngles (F o p.1 p.2) h θ else 0

/-- The small-support angle sum inherits translation invariance from the bulk. -/
theorem smallAnglesSum_translate {r M : ℕ} {u s δ ω w : ℝ}
    {sym : Finset (Bool × Bool × Bool)} {T : Periods G} {D : BulkPart ℝ n}
    {F : TermFamily ℝ n G} {K : WeightFamily ℝ n G}
    (hD : D.IsRegular sym r M u s δ ω) (hF : F.IsRegular T r M u s δ)
    (hA : D.Agrees T w F K) (hw : 4 ≤ w) (hT : T.Long w)
    {e v : Amb n} (h : IsFrame e v) (c : G) (θ : G → ℝ) :
    smallAnglesSum T w F h (fun x => θ (c + x)) = smallAnglesSum T w F h θ := by
  let I := Finset G × Finset (EdgeOf G)
  let eG := Equiv.addRight c
  let eE := eG.prodCongr (Equiv.refl (Fin 2))
  let eI := eG.finsetCongr.prodCongr eE.finsetCongr
  let g (o : G) (p : I) :=
    if HasSmallLift T w p.1 then termAngles (F o p.1 p.2) h θ else 0
  have hp (p : I) : eI p =
      (p.1.image (· + c), p.2.image fun z => (z.1 + c, z.2)) := by
    apply Prod.ext
    · change eG.finsetCongr p.1 = _
      rw [Equiv.finsetCongr_apply, Finset.map_eq_image, Equiv.coe_toEmbedding]
      simp only [eG, Equiv.coe_addRight]
    · change eE.finsetCongr p.2 = _
      rw [Equiv.finsetCongr_apply, Finset.map_eq_image, Equiv.coe_toEmbedding]
      congr 1
  have he (o : G) (p : I) :
      (if HasSmallLift T w p.1 then termAngles (F o p.1 p.2) h (fun x => θ (c + x))
        else 0) = g (eG o) (eI p) := by
    rw [hp]
    simp only [g, small_lift_shift_iff]
    split
    · rename_i hh
      simpa only [eG, Equiv.coe_addRight, termAngles, add_comm c] using
        (small_term_translate hD hF hA hw hT c o p.1 p.2 hh
          (fun x => tilt h (θ x))).symm
    · rfl
  unfold smallAnglesSum
  simp_rw [he, Equiv.sum_comp eI (g _)]
  exact Equiv.sum_comp eG (fun o => ∑ p, g o p)

end SigmaModel.CountIntrinsicSmooth
