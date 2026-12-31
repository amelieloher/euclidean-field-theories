module

public import SigmaModel.Proofs.Replace.Mesh.Plane

/-! Integer perimeter parametrization for boundary arcs, P2:L1387–1393. -/

public section

namespace SigmaModel.Replace.MeshProof

def perimeter (N t : ℤ) : Site 0 0 :=
  show ℤ × ℤ from
  if t < N then (t,0)
  else if t < 2*N then (N,t-N)
  else if t < 3*N then (3*N-t,N)
  else (0,4*N-t)

theorem perimeter_boundary {N : ℕ} (hN : 0 < N) {t : ℤ}
    (ht : 0 ≤ t) (ht' : t < 4*(N : ℤ)) :
    perimeter N t ∈ (⟨0,N⟩ : MeshCell).boundary := by
  rw [mem_boundary hN, mem_cell]
  unfold perimeter
  split <;> (try split) <;> (try split) <;> simp [X,Y] <;> omega

theorem perimeter_injective {N : ℕ} {s t : ℤ}
    (_hs : 0 ≤ s) (hs' : s < 4*(N : ℤ))
    (_ht : 0 ≤ t) (ht' : t < 4*(N : ℤ))
    (he : perimeter N s = perimeter N t) : s = t := by
  have hx := congrArg X he
  have hy := congrArg Y he
  unfold perimeter at hx hy
  split_ifs at hx hy <;> simp [X,Y] at hx hy <;> omega

theorem perimeter_surjective {N : ℕ} (hN : 0 < N) {x : Site 0 0}
    (hx : x ∈ (⟨0,N⟩ : MeshCell).boundary) :
    ∃ t : ℤ, 0 ≤ t ∧ t < 4*(N : ℤ) ∧ perimeter N t = x := by
  rw [mem_boundary hN, mem_cell] at hx
  simp only [X, Y, Prod.fst_zero, Prod.snd_zero] at hx
  change (0 ≤ X x ∧ X x ≤ 0+(N : ℤ) ∧ 0 ≤ Y x ∧ Y x ≤ 0+(N : ℤ)) ∧
    (X x = 0 ∨ X x = 0+(N : ℤ) ∨ Y x = 0 ∨ Y x = 0+(N : ℤ)) at hx
  simp only [zero_add] at hx
  by_cases hb : Y x = 0 ∧ X x < (N : ℤ)
  · refine ⟨X x, by omega, by omega, ?_⟩
    simp only [perimeter, ite_eq_left hb.2]
    exact Prod.ext rfl (by exact hb.1.symm)
  by_cases hr : X x = (N : ℤ) ∧ Y x < (N : ℤ)
  · refine ⟨(N : ℤ)+Y x, by omega, by omega, ?_⟩
    have h₁ : ¬ (N : ℤ)+Y x < N := by omega
    have h₂ : (N : ℤ)+Y x < 2*(N : ℤ) := by omega
    simp only [perimeter, ite_eq_right h₁, ite_eq_left h₂]
    apply Prod.ext
    · exact hr.1.symm
    · change (N : ℤ) + Y x - N = Y x
      omega
  by_cases ht : Y x = (N : ℤ) ∧ 0 < X x
  · refine ⟨3*(N : ℤ)-X x, by omega, by omega, ?_⟩
    have h₁ : ¬ 3*(N : ℤ)-X x < N := by omega
    have h₂ : ¬ 3*(N : ℤ)-X x < 2*(N : ℤ) := by omega
    have h₃ : 3*(N : ℤ)-X x < 3*(N : ℤ) := by omega
    simp only [perimeter, ite_eq_right h₁, ite_eq_right h₂, ite_eq_left h₃]
    apply Prod.ext
    · change 3*(N : ℤ)-(3*(N : ℤ)-X x) = X x
      omega
    · exact ht.1.symm
  · refine ⟨4*(N : ℤ)-Y x, by omega, by omega, ?_⟩
    have h₁ : ¬ 4*(N : ℤ)-Y x < N := by omega
    have h₂ : ¬ 4*(N : ℤ)-Y x < 2*(N : ℤ) := by omega
    have h₃ : ¬ 4*(N : ℤ)-Y x < 3*(N : ℤ) := by omega
    simp only [perimeter, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃]
    apply Prod.ext
    · change (0 : ℤ) = X x
      omega
    · change 4*(N : ℤ)-(4*(N : ℤ)-Y x) = Y x
      omega

theorem perimeter_length {N : ℕ} {s t : ℤ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < 4*(N : ℤ)) :
    min (t-s) (4*(N : ℤ)-(t-s)) ≤
      2*(siteDist (perimeter N s) (perimeter N t) : ℤ) := by
  rw [siteDist_plane]
  unfold perimeter
  split_ifs <;> simp only [X,Y,Nat.cast_add] <;> omega

theorem perimeter_direct {N : ℕ} {s t : ℤ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < 4*(N : ℤ)) :
    (siteDist (perimeter N s) (perimeter N t) : ℤ) ≤ t-s := by
  rw [siteDist_plane]
  unfold perimeter
  split_ifs <;> simp only [X,Y,Nat.cast_add] <;> omega

theorem perimeter_wrap {N : ℕ} {s t : ℤ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < 4*(N : ℤ)) :
    (siteDist (perimeter N t) (perimeter N s) : ℤ) ≤ 4*(N : ℤ)-(t-s) := by
  rw [siteDist_plane]
  unfold perimeter
  split_ifs <;> simp only [X,Y,Nat.cast_add] <;> omega

def cycleIndex (N t : ℤ) : ℤ := if t < 4*N then t else t-4*N

theorem cycleIndex_bounds {N t : ℤ} (ht : 0 ≤ t) (ht' : t < 8*N) :
    0 ≤ cycleIndex N t ∧ cycleIndex N t < 4*N := by
  unfold cycleIndex
  split <;> omega

theorem cycle_distance {N : ℕ} {a t : ℤ}
    (ha : 0 ≤ a) (ha' : a < 4*(N : ℤ)) (hat : a ≤ t)
    (ht : t < a+4*(N : ℤ)) :
    (siteDist (perimeter N a) (perimeter N (cycleIndex N t)) : ℤ) ≤ t-a := by
  unfold cycleIndex
  split
  · exact perimeter_direct ha hat (by assumption)
  · have h := perimeter_wrap (N := N) (s := t-4*(N : ℤ)) (t := a)
        (by omega) (by omega) ha'
    convert h using 1; omega

theorem cycle_step {N : ℕ} {t : ℤ} (ht : 0 ≤ t) (_ht' : t+1 < 8*(N : ℤ)) :
    siteDist (perimeter N (cycleIndex N t)) (perimeter N (cycleIndex N (t+1))) = 1 := by
  rw [siteDist_plane]
  unfold cycleIndex perimeter
  split_ifs <;> simp only [X,Y] <;> omega

theorem siteDist_triangle_plane (x y z : Site 0 0) :
    siteDist x z ≤ siteDist x y + siteDist y z := by
  simp only [siteDist_plane]
  omega

theorem siteDist_symm_plane (x y : Site 0 0) :
    siteDist x y = siteDist y x := by
  simp only [siteDist_plane]
  omega

theorem exists_bond_of_dist_one {x y : Site 0 0} (h : siteDist x y = 1) :
    ∃ e : Bond 0, (e.1 = x ∧ e.tip = y) ∨ (e.tip = x ∧ e.1 = y) := by
  rw [siteDist_plane] at h
  have hh : (X y = X x + 1 ∧ Y y = Y x) ∨
      (X x = X y + 1 ∧ Y x = Y y) ∨
      (Y y = Y x + 1 ∧ X y = X x) ∨ (Y x = Y y + 1 ∧ X x = X y) := by omega
  rcases hh with h | h | h | h
  · exact ⟨(x,0), Or.inl ⟨rfl, (tip_zero x).trans (Prod.ext h.1.symm h.2.symm)⟩⟩
  · exact ⟨(y,0), Or.inr ⟨(tip_zero y).trans (Prod.ext h.1.symm h.2.symm), rfl⟩⟩
  · exact ⟨(x,1), Or.inl ⟨rfl, (tip_one x).trans (Prod.ext h.2.symm h.1.symm)⟩⟩
  · exact ⟨(y,1), Or.inr ⟨(tip_one y).trans (Prod.ext h.2.symm h.1.symm), rfl⟩⟩

theorem arcJoins_symm {A : Finset (Bond 0)} {x y : Site 0 0}
    (h : ArcJoins A x y) : ArcJoins A y x := by
  obtain ⟨k,f,hf,hx,hy,he⟩ := h
  refine ⟨k, f ∘ Fin.rev, hf.comp Fin.rev_injective, ?_, ?_, ?_⟩
  · simpa using hy
  · simpa using hx
  · intro i
    obtain ⟨e,he,hh⟩ := he i.rev
    refine ⟨e,he,?_⟩
    simpa only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ, and_comm, or_comm] using hh

theorem cycle_arc {N : ℕ} (hN : 0 < N) (a : ℤ) (k : ℕ)
    (ha : 0 ≤ a) (ha' : a < 4*(N : ℤ)) (hk : (k : ℤ) < 4*(N : ℤ))
    (A : Finset (Bond 0))
    (hA : ∀ e ∈ insideBonds (⟨0,N⟩ : MeshCell).boundary,
      siteDist (perimeter N a) e.1 ≤ k → e ∈ A) :
    ArcJoins A (perimeter N a) (perimeter N (cycleIndex N (a+k))) := by
  let f : Fin (k+1) → Site 0 0 := fun i => perimeter N (cycleIndex N (a+i.val))
  have hb (i : Fin (k+1)) := cycleIndex_bounds (N := (N : ℤ))
    (t := a+i.val) (by omega) (by have := i.isLt; omega)
  have hdist (i : Fin (k+1)) : siteDist (perimeter N a) (f i) ≤ k := by
    have hi := i.isLt
    have h := cycle_distance (N := N) (a := a) (t := a+i.val)
      ha ha' (by omega) (by omega)
    change (siteDist (perimeter N a) (f i) : ℤ) ≤ a+(i.val : ℤ)-a at h
    omega
  refine ⟨k,f,?_,?_,?_,?_⟩
  · intro i j hij
    have hh := perimeter_injective (N := N) (hb i).1 (hb i).2 (hb j).1 (hb j).2 hij
    apply Fin.ext
    unfold cycleIndex at hh
    split_ifs at hh <;> have := i.isLt <;> have := j.isLt <;> omega
  · change perimeter N (cycleIndex N (a+0)) = perimeter N a
    simp [cycleIndex, ha']
  · rfl
  · intro i
    have hd := cycle_step (N := N) (t := a+i.val) (by omega)
      (by have := i.isLt; omega)
    have hed : siteDist (f i.castSucc) (f i.succ) = 1 := by
      change siteDist (perimeter N (cycleIndex N (a+i.val)))
        (perimeter N (cycleIndex N (a+((i.val+1 : ℕ) : ℤ)))) = 1
      push_cast
      rw [← add_assoc]
      exact hd
    obtain ⟨e,he⟩ := exists_bond_of_dist_one hed
    have hleft := perimeter_boundary hN (hb i.castSucc).1 (hb i.castSucc).2
    have hright := perimeter_boundary hN (hb i.succ).1 (hb i.succ).2
    change f i.castSucc ∈ _ at hleft
    change f i.succ ∈ _ at hright
    refine ⟨e,hA e (mem_inside_bonds.mpr ?_) ?_,he⟩
    · rcases he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · rw [h₁,h₂]
        exact ⟨hleft,hright⟩
      · rw [h₁,h₂]
        exact ⟨hright,hleft⟩
    · rcases he with ⟨h₁,_⟩ | ⟨_,h₂⟩
      · rw [h₁]
        exact hdist _
      · rw [h₂]
        exact hdist _

private theorem perimeter_arc_ordered {N : ℕ} (hN : 0 < N)
    {s t : ℤ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < 4*(N : ℤ))
    (A : Finset (Bond 0)) (B : ℕ)
    (hB : 2*siteDist (perimeter N s) (perimeter N t) ≤ B)
    (hA : ∀ e ∈ insideBonds (⟨0,N⟩ : MeshCell).boundary,
      (siteDist (perimeter N s) e.1 ≤ B ∨ siteDist (perimeter N t) e.1 ≤ B) → e ∈ A) :
    ArcJoins A (perimeter N s) (perimeter N t) := by
  have hlen := perimeter_length (N := N) hs hst ht
  by_cases h : t-s ≤ 4*(N : ℤ)-(t-s)
  · let k := (t-s).toNat
    have hk : (k : ℤ) = t-s := Int.toNat_of_nonneg (by omega)
    have hkB : k ≤ B := by rw [min_eq_left h] at hlen; omega
    have hpath := cycle_arc hN s k hs (by omega) (by omega) A
      (fun e he hdist => hA e he (Or.inl (hdist.trans hkB)))
    have heq : s+(k : ℤ) = t := by omega
    rw [heq, cycleIndex, ite_eq_left ht] at hpath
    exact hpath
  · let k := (4*(N : ℤ)-(t-s)).toNat
    have hk : (k : ℤ) = 4*(N : ℤ)-(t-s) := Int.toNat_of_nonneg (by omega)
    have hkB : k ≤ B := by rw [min_eq_right (by omega)] at hlen; omega
    have hpath := cycle_arc hN t k (by omega) ht (by omega) A
      (fun e he hdist => hA e he (Or.inr (hdist.trans hkB)))
    have heq : t+(k : ℤ) = s+4*(N : ℤ) := by omega
    have hn : ¬ s+4*(N : ℤ) < 4*(N : ℤ) := by omega
    rw [heq, cycleIndex, ite_eq_right hn, add_sub_cancel_right] at hpath
    exact arcJoins_symm hpath

/-- A perimeter arc can be taken inside the union of the two endpoint balls
of radius twice their graph distance. -/
theorem boundary_arc {N : ℕ} (hN : 0 < N) {x y : Site 0 0}
    (hx : x ∈ (⟨0,N⟩ : MeshCell).boundary)
    (hy : y ∈ (⟨0,N⟩ : MeshCell).boundary)
    (A : Finset (Bond 0)) (B : ℕ) (hB : 2*siteDist x y ≤ B)
    (hA : ∀ e ∈ insideBonds (⟨0,N⟩ : MeshCell).boundary,
      (siteDist x e.1 ≤ B ∨ siteDist y e.1 ≤ B) → e ∈ A) :
    ArcJoins A x y := by
  obtain ⟨s,hs,hs',rfl⟩ := perimeter_surjective hN hx
  obtain ⟨t,ht,ht',rfl⟩ := perimeter_surjective hN hy
  by_cases h : s ≤ t
  · exact perimeter_arc_ordered hN hs h ht' A B hB hA
  · apply arcJoins_symm
    apply perimeter_arc_ordered hN ht (by omega) hs' A B
    · rwa [siteDist_symm_plane]
    · intro e he hd
      exact hA e he hd.symm

end SigmaModel.Replace.MeshProof





