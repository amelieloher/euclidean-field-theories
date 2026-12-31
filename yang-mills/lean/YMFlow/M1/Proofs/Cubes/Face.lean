module

public import YMFlow.M1.Proofs.Cubes.Count2
import YMFlow.Lib.Resolvent.Resolvent01
public import YMFlow.Lib.Resolvent.Resolvent05
import YMFlow.Lib.Resolvent.Resolvent06
import YMFlow.Lib.Resolvent.Resolvent09

/-!
# Cubes: plaquettes which leave a cube

If a link of the plaquette `p` is internal to the cube `k` but `p` is not, then the link is the image
under `Θ_k` of a face link of `Y₀` (a link of `faceSet R`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Cubes

open YMFlow

variable {L : ℕ+} {R : ℕ}

theorem lo_add_le (k : CubeIdx (L : ℕ) R) (γ : Dir) : (k γ : ℕ) * R + R ≤ (L : ℕ) := by
  have := Lib.Resolvent.succ_mul_le (k γ)
  rw [Nat.succ_mul] at this
  exact this

theorem out_hi (hL : 2 ≤ (L : ℕ)) {k : CubeIdx (L : ℕ) R} {u : Pt (Torus L)} (j : Dir)
    (hu : InCubeK R k u) (hv : ¬ InCubeK R k (u + unit j)) : (u j).val = (k j : ℕ) * R + R - 1 := by
  by_contra h
  apply hv
  intro γ
  by_cases hγ : γ = j
  · subst hγ
    rw [add_unit_apply_self, val_add_one' _ hL]
    have := hu γ
    have := lo_add_le k γ
    split_ifs <;> omega
  · rw [add_unit_apply_ne _ hγ]; exact hu γ

theorem out_lo (hL : 2 ≤ (L : ℕ)) {k : CubeIdx (L : ℕ) R} {u : Pt (Torus L)} (j : Dir)
    (hu : ¬ InCubeK R k u) (hv : InCubeK R k (u + unit j)) :
    ((u + unit j : Pt (Torus L)) j).val = (k j : ℕ) * R := by
  by_contra h
  apply hu
  intro γ
  by_cases hγ : γ = j
  · subst hγ
    have h1 := hv γ
    rw [add_unit_apply_self] at h h1
    rw [val_add_one' _ hL] at h h1
    split_ifs at h h1 <;> omega
  · have := hv γ; rwa [add_unit_apply_ne _ hγ] at this

theorem two_out_hi (hL : 2 ≤ (L : ℕ)) {k : CubeIdx (L : ℕ) R} {u : Pt (Torus L)} {a b : Dir}
    (hab : b ≠ a) (hu : InCubeK R k u) (hua : InCubeK R k (u + unit a))
    (hn : ¬ (InCubeK R k (u + unit b) ∧ InCubeK R k (u + unit a + unit b))) :
    (u b).val = (k b : ℕ) * R + R - 1 := by
  by_cases hb : InCubeK R k (u + unit b)
  · have hab' : ¬ InCubeK R k (u + unit a + unit b) := fun h => hn ⟨hb, h⟩
    have := out_hi hL b hua hab'
    rwa [add_unit_apply_ne _ hab] at this
  · exact out_hi hL b hu hb

theorem two_out_lo (hL : 2 ≤ (L : ℕ)) {k : CubeIdx (L : ℕ) R} {u : Pt (Torus L)} {a b : Dir}
    (hab : b ≠ a) (hu : InCubeK R k (u + unit b)) (hua : InCubeK R k (u + unit b + unit a))
    (hn : ¬ (InCubeK R k u ∧ InCubeK R k (u + unit a))) :
    ((u + unit b : Pt (Torus L)) b).val = (k b : ℕ) * R := by
  by_cases h0 : InCubeK R k u
  · have ha : ¬ InCubeK R k (u + unit a) := fun h => hn ⟨h0, h⟩
    have e : u + unit b + unit a = u + unit a + unit b := add_right_comm _ _ _
    rw [e] at hua
    have := out_lo hL b ha hua
    rwa [add_unit_apply_self, add_unit_apply_ne _ hab, ← add_unit_apply_self] at this
  · exact out_lo hL b h0 hu

/-- A link of a plaquette which is internal to the cube `k`, while the plaquette is not, has its
initial point at an end of the interval of `k` in a direction other than its own. -/
theorem plaq_edge (hL : 2 ≤ (L : ℕ)) (p : Plaq (Torus L)) (k : CubeIdx (L : ℕ) R) (l : Fin 4)
    (hl : InternalK R k (p.links l)) (hnot : ¬ ∀ l', InternalK R k (p.links l')) :
    ∃ γ, γ ≠ (p.links l).2 ∧
      (((p.links l).1 γ).val = (k γ : ℕ) * R ∨ ((p.links l).1 γ).val = (k γ : ℕ) * R + R - 1) := by
  obtain ⟨x, ⟨⟨i, j⟩, hij⟩⟩ := p
  have hne : i ≠ j := ne_of_lt hij
  have e : x + unit j + unit i = x + unit i + unit j := add_right_comm _ _ _
  have hall : InCubeK R k x → InCubeK R k (x + unit i) → InCubeK R k (x + unit j) →
      InCubeK R k (x + unit i + unit j) → ∀ l', InternalK R k
        (Plaq.links (x, (⟨(i, j), hij⟩ : {ij : Dir × Dir // ij.1 < ij.2})) l') := by
    intro hA hB hC hD l'
    fin_cases l' <;> simp [Plaq.links, InternalK, Link.tgt, e] <;> tauto
  fin_cases l <;> simp only [Plaq.links, InternalK, Link.tgt] at hl ⊢ <;>
    simp [Fin.isValue, Matrix.cons_val] at hl ⊢
  · refine ⟨j, hne.symm, Or.inr (two_out_hi hL hne.symm hl.1 hl.2 fun h => hnot ?_)⟩
    exact hall hl.1 hl.2 h.1 h.2
  · refine ⟨i, hne, Or.inl (two_out_lo hL hne hl.1 hl.2 fun h => hnot ?_)⟩
    exact hall h.1 hl.1 h.2 hl.2
  · refine ⟨j, hne.symm, Or.inl (two_out_lo hL hne.symm hl.1 hl.2 fun h => hnot ?_)⟩
    exact hall h.1 h.2 hl.1 (e ▸ hl.2)
  · refine ⟨i, hne, Or.inr (two_out_hi hL hne hl.1 hl.2 fun h => hnot ?_)⟩
    exact hall hl.1 h.1 hl.2 (e ▸ h.2)

/-- A link internal to the cube `k` whose initial point is at an end of the interval of `k` in a
direction other than its own is the image of a face link of `Y₀`. -/
theorem face_of (hR : 0 < R) (k : CubeIdx (L : ℕ) R) {l : Link (Torus L)} (hl : InternalK R k l)
    {γ : Dir} (hγ : γ ≠ l.2)
    (hv : (l.1 γ).val = (k γ : ℕ) * R ∨ (l.1 γ).val = (k γ : ℕ) * R + R - 1) :
    ∃ f ∈ faceSet R, Lib.Resolvent.symLink (cubeSym R k) f = l := by
  classical
  obtain ⟨f, rfl⟩ := (Lib.Resolvent.symLink_bijective (Lib.Resolvent.cubeSym_perm R k)).2 l
  have hf : InternalY0 R f := (Lib.Resolvent.internalY0_iff hR k f).2 hl
  refine ⟨f, ?_, rfl⟩
  rw [Lib.Resolvent.symLink_snd (Lib.Resolvent.cubeSym_perm R k)] at hγ
  have htgt : f.tgt γ = f.1 γ := add_unit_apply_ne _ hγ
  have key : ∀ y : Pt (Torus L), (y γ).val < R → y γ = f.1 γ →
      ((cubeSym R k).apply y γ).val = (k γ : ℕ) * R ∨
        ((cubeSym R k).apply y γ).val = (k γ : ℕ) * R + R - 1 →
      (f.1 γ).val = 0 ∨ (f.1 γ).val = R - 1 := by
    intro y hy hyf hval
    rw [val_cubeSym_of_lt R hR k y γ hy] at hval
    rw [← hyf]
    split_ifs at hval <;> omega
  have hmem : (f.1 γ).val = 0 ∨ (f.1 γ).val = R - 1 := by
    rcases Lib.Resolvent.symLink_ends (Lib.Resolvent.cubeSym_perm R k) f with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [h1] at hv
      exact key f.1 (hf.1 γ) rfl hv
    · rw [h1] at hv
      exact key f.tgt (hf.2 γ) htgt hv
  unfold faceSet
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hf, γ, hmem⟩

theorem face_link (hR : 0 < R) (hL : 2 ≤ (L : ℕ)) (p : Plaq (Torus L)) (k : CubeIdx (L : ℕ) R)
    (l : Fin 4) (hl : InternalK R k (p.links l)) (hnot : ¬ ∀ l', InternalK R k (p.links l')) :
    ∃ f ∈ faceSet R, Lib.Resolvent.symLink (cubeSym R k) f = p.links l := by
  obtain ⟨γ, hγ, hv⟩ := plaq_edge hL p k l hl hnot
  exact face_of hR k hl hγ hv

end YMFlow.M1.Cubes
