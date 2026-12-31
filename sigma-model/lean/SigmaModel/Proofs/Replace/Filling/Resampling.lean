module

public import SigmaModel.Proofs.Replace.Filling.GridIndex

/-! Stretching a lattice interval by steps of one or two, P2:L1381–1398.
When the dyadic side exceeds the original side by d, double the first d
steps. This gives the same resampling bounds as floor-based stretching. -/

@[expose] public section

namespace SigmaModel.ReplaceFilling

def stretch (d i : ℕ) : ℕ := i + min i d

def unstretch (d i : ℕ) : ℕ := if i ≤ 2*d then i/2 else i-d

theorem stretch_zero (d : ℕ) : stretch d 0 = 0 := by simp [stretch]

theorem stretch_end {d n : ℕ} (hd : d ≤ n) : stretch d n = n+d := by
  simp [stretch,min_eq_right hd]

theorem stretch_step (d i : ℕ) :
    stretch d i < stretch d (i+1) ∧ stretch d (i+1) ≤ stretch d i+2 := by
  unfold stretch
  omega

theorem stretch_strictMono (d : ℕ) : StrictMono (stretch d) := by
  apply strictMono_nat_of_lt_succ
  intro i
  exact (stretch_step d i).1

theorem unstretch_stretch (d i : ℕ) : unstretch d (stretch d i) = i := by
  unfold stretch unstretch
  split <;> omega

theorem unstretch_zero (d : ℕ) : unstretch d 0 = 0 := by simp [unstretch]

theorem unstretch_end {d n : ℕ} (hd : d ≤ n) : unstretch d (n+d) = n := by
  rw [← stretch_end hd,unstretch_stretch]

theorem unstretch_step (d i : ℕ) :
    unstretch d (i+1) = unstretch d i ∨ unstretch d (i+1) = unstretch d i+1 := by
  unfold unstretch
  split <;> split <;> omega

theorem unstretch_mono (d : ℕ) : Monotone (unstretch d) := by
  apply monotone_nat_of_le_succ
  intro i
  rcases unstretch_step d i with h | h <;> omega

theorem unstretch_active (d i : ℕ) :
    unstretch d (i+1) = unstretch d i+1 ↔ i = stretch d (unstretch d i+1)-1 := by
  unfold unstretch stretch
  split <;> split <;> omega

theorem unstretch_last (d i : ℕ) :
    unstretch d (stretch d (i+1)-1) = i ∧ unstretch d (stretch d (i+1)) = i+1 := by
  refine ⟨?_,unstretch_stretch _ _⟩
  unfold stretch unstretch
  split <;> omega

/-- The injective map of old boundary bonds to the nonconstant stretched
boundary steps. The extra steps carry equal endpoint values. -/
def boundaryIndex (d : ℕ) (e : EdgeIndex) : EdgeIndex :=
  (stretch d (e.1+1)-1, stretch d e.2.1, e.2.2)

theorem boundaryIndex_mem {d n : ℕ} (hd : d ≤ n)
    {e : EdgeIndex} (he : e ∈ edgeBoundary n) :
    boundaryIndex d e ∈ edgeBoundary (n+d) := by
  obtain ⟨he,hb⟩ := Finset.mem_filter.mp he
  obtain ⟨hi,hj⟩ := (mem_edgeSet _ _).mp he
  have h₁ := (stretch_strictMono d).monotone (show e.1+1 ≤ n by omega)
  have h₂ := (stretch_strictMono d).monotone hj
  have h₃ := (stretch_step d e.1).1
  rw [stretch_end hd] at h₁ h₂
  refine Finset.mem_filter.mpr ⟨(mem_edgeSet _ _).mpr ⟨by
    dsimp [boundaryIndex]; omega, h₂⟩,?_⟩
  rcases hb with hb | hb
  · left
    change stretch d e.2.1 = 0
    rw [hb,stretch_zero]
  · right
    change stretch d e.2.1 = n+d
    rw [hb,stretch_end hd]

theorem boundaryIndex_injective (d : ℕ) : Function.Injective (boundaryIndex d) := by
  intro e e' h
  rcases e with ⟨i,j,b⟩
  rcases e' with ⟨i',j',b'⟩
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg (fun e : EdgeIndex => e.2.1) h
  have h₃ := congrArg (fun e : EdgeIndex => e.2.2) h
  change stretch d (i+1)-1 = stretch d (i'+1)-1 at h₁
  change stretch d j = stretch d j' at h₂
  change b=b' at h₃
  have hpos := (stretch_step d i).1
  have hpos' := (stretch_step d i').1
  have h₁' := (stretch_strictMono d).injective (show stretch d (i+1)=stretch d (i'+1) by omega)
  have h₂' := (stretch_strictMono d).injective h₂
  have hi : i=i' := by omega
  subst i' j' b'
  rfl

theorem boundaryIndex_active {d n : ℕ} (hd : d ≤ n)
    {e : EdgeIndex} (he : e ∈ edgeBoundary (n+d))
    (ha : unstretch d (e.1+1) = unstretch d e.1+1) :
    e ∈ (edgeBoundary n).image (boundaryIndex d) := by
  obtain ⟨he,hb⟩ := Finset.mem_filter.mp he
  obtain ⟨hi,hj⟩ := (mem_edgeSet _ _).mp he
  have h₁ := unstretch_mono d (show e.1+1 ≤ n+d by omega)
  have h₂ := unstretch_mono d hj
  rw [unstretch_end hd,ha] at h₁
  rw [unstretch_end hd] at h₂
  have hb' : unstretch d e.2.1 = 0 ∨ unstretch d e.2.1 = n := by
    rcases hb with hb | hb
    · left; rw [hb,unstretch_zero]
    · right; rw [hb,unstretch_end hd]
  refine Finset.mem_image.mpr ⟨(unstretch d e.1,unstretch d e.2.1,e.2.2),
    Finset.mem_filter.mpr ⟨(mem_edgeSet _ _).mpr ⟨by omega,h₂⟩,hb'⟩,?_⟩
  have h₃ := (unstretch_active d e.1).mp ha
  rcases e with ⟨i,j,b⟩
  apply Prod.ext
  · exact h₃.symm
  · apply Prod.ext
    · change stretch d (unstretch d j) = j
      rcases hb with hb | hb
      · change j=0 at hb
        rw [hb,unstretch_zero,stretch_zero]
      · change j=n+d at hb
        rw [hb,unstretch_end hd,stretch_end hd]
    · rfl

/-- The one or two stretched bonds corresponding to one original bond. -/
def pathIndex (d : ℕ) (e : EdgeIndex) : Finset EdgeIndex :=
  (Finset.Ico (stretch d e.1) (stretch d (e.1+1))).image
    fun i => (i,stretch d e.2.1,e.2.2)

theorem pathIndex_card (d : ℕ) (e : EdgeIndex) : (pathIndex d e).card ≤ 2 := by
  refine Finset.card_image_le.trans ?_
  rw [Nat.card_Ico]
  have h := (stretch_step d e.1).2
  omega

theorem pathIndex_subset {d n : ℕ} (hd : d ≤ n) {e : EdgeIndex} (he : e ∈ edgeSet n) :
    pathIndex d e ⊆ edgeSet (n+d) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨ht,hj⟩ := (mem_edgeSet _ _).mp he
  have h₁ := (stretch_strictMono d).monotone (show e.1+1 ≤ n by omega)
  have h₂ := (stretch_strictMono d).monotone hj
  rw [stretch_end hd] at h₁ h₂
  rw [Finset.mem_Ico] at hi
  exact (mem_edgeSet _ _).mpr ⟨by omega,h₂⟩

theorem pathIndex_disjoint (d : ℕ) {e e' : EdgeIndex} (h : e ≠ e') :
    Disjoint (pathIndex d e) (pathIndex d e') := by
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨i',hi',heq⟩ := Finset.mem_image.mp hx'
  rw [Finset.mem_Ico] at hi hi'
  have h₁ := congrArg Prod.fst heq
  have h₂ := congrArg (fun e : EdgeIndex => e.2.1) heq
  have h₃ := congrArg (fun e : EdgeIndex => e.2.2) heq
  change i'=i at h₁
  change stretch d e'.2.1=stretch d e.2.1 at h₂
  change e'.2.2=e.2.2 at h₃
  subst i'
  have hfirst : e.1=e'.1 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · have hm := (stretch_strictMono d).monotone (show e.1+1 ≤ e'.1 by omega)
      omega
    · have hm := (stretch_strictMono d).monotone (show e'.1+1 ≤ e.1 by omega)
      omega
  apply h
  exact Prod.ext hfirst (Prod.ext ((stretch_strictMono d).injective h₂.symm) h₃.symm)

end SigmaModel.ReplaceFilling
