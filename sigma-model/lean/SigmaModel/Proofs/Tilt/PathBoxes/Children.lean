module

public import SigmaModel.Defs.Tilt.BlockPaths

/-!
# The path squares contain the children of their blocks (P2:L5698–5703)

Support for `TiltPathBoxes`: on a reference grid the fine side is `L` times the coarse side, so
a child of a block within distance `ρ m` of the square of radius `d_k` lies in the square of
radius `d_{k+1} = L (d_k + ρ m + 1)` of the next depth.
-/

public section

open SigmaModel.Compact SigmaModel.Tilt

namespace SigmaModel.Tilt.PathBoxes

/-- A point of the fine torus whose quotient by `L` is `t` on the coarse torus is `L t` plus
its remainder. -/
theorem cast_eq_of_div {c f L : ℕ} [NeZero f] (hf : f = L * c) (z : ZMod f) (t : ℤ)
    (h : ((z.val / L : ℕ) : ZMod c) = (t : ZMod c)) :
    z = (((L : ℤ) * t + (z.val % L : ℕ) : ℤ) : ZMod f) := by
  have hd : (c : ℤ) ∣ t - (z.val / L : ℕ) := by
    refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp ?_
    rw [Int.cast_natCast]
    exact h
  have hz : ((z.val : ℤ) : ZMod f) = z := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  conv_lhs => rw [← hz]
  refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr ?_
  have hz' : (z.val : ℤ) = (L : ℤ) * (z.val / L : ℕ) + (z.val % L : ℕ) := by
    exact_mod_cast (Nat.div_add_mod z.val L).symm
  have e : (L : ℤ) * t + (z.val % L : ℕ) - (z.val : ℤ) = (L : ℤ) * (t - (z.val / L : ℕ)) := by
    linear_combination -hz'
  have hf' : (f : ℤ) = (L : ℤ) * c := by exact_mod_cast hf
  rw [e, hf']
  exact mul_dvd_mul_left _ hd

/-- One coordinate of a child: a new offset at the fine depth. -/
theorem coordinate_child {c f L k r d x : ℕ} [NeZero f] (hf : f = L * c) (hL : 0 < L)
    (z : ZMod f) (y : ZMod c) (a : ℤ) (ha : -(d : ℤ) ≤ a ∧ a ≤ d)
    (hy : y = ((L ^ k * x : ℕ) : ZMod c) + (a : ZMod c))
    (hz : (((z.val / L : ℕ) : ZMod c) - y).valMinAbs.natAbs ≤ r) :
    ∃ b : ℤ, (-((L * (d + r + 1) : ℕ) : ℤ) ≤ b ∧ b ≤ (L * (d + r + 1) : ℕ)) ∧
      z = ((L ^ (k + 1) * x : ℕ) : ZMod f) + (b : ZMod f) := by
  obtain ⟨e, he⟩ : ∃ e : ℤ, e = (((z.val / L : ℕ) : ZMod c) - y).valMinAbs := ⟨_, rfl⟩
  have her : -(r : ℤ) ≤ e ∧ e ≤ r := by omega
  have hq : ((z.val / L : ℕ) : ZMod c) = (((L ^ k * x : ℕ) + a + e : ℤ) : ZMod c) := by
    rw [Int.cast_add, Int.cast_add, Int.cast_natCast, ← hy, he, ZMod.coe_valMinAbs]
    ring
  have hm : z.val % L < L := Nat.mod_lt _ hL
  refine ⟨(L : ℤ) * (a + e) + (z.val % L : ℕ), ?_, ?_⟩
  · have hm' : ((z.val % L : ℕ) : ℤ) ≤ L := by exact_mod_cast hm.le
    have h0 : (0 : ℤ) ≤ ((z.val % L : ℕ) : ℤ) := Int.natCast_nonneg _
    have hL0 : (0 : ℤ) ≤ (L : ℤ) := Int.natCast_nonneg _
    have h1 : (L : ℤ) * (-((d : ℤ) + r)) ≤ (L : ℤ) * (a + e) :=
      mul_le_mul_of_nonneg_left (by omega) hL0
    have h2 : (L : ℤ) * (a + e) ≤ (L : ℤ) * ((d : ℤ) + r) :=
      mul_le_mul_of_nonneg_left (by omega) hL0
    push_cast at h0 hm' ⊢
    constructor <;> linarith
  · refine (cast_eq_of_div hf z _ hq).trans ?_
    push_cast
    ring

/-- The side of the reference grid at level `l` is `L` times the side at the next level. -/
theorem sideAt_step (s : Schedule) (l : Fin s.J) :
    s.sideAt true l.val = s.L * s.sideAt true (l.val + 1) := by
  have h : s.J - l.val = (s.J - (l.val + 1)) + 1 := by have := l.isLt; omega
  simp only [Schedule.sideAt, ite_true, referenceSide]
  rw [h, pow_succ]
  ring

/-- On a reference grid the index of a site is its quotient by `L`. -/
theorem index_reference (s : Schedule) (hs : s.Valid) (l : Fin s.J)
    (z : (s.grid hs true l).X) :
    (s.grid hs true l).index z =
      (((z.1.val / s.L : ℕ) : ZMod (s.grid hs true l).coarse),
        ((z.2.val / s.L : ℕ) : ZMod (s.grid hs true l).coarse)) := by
  have hr : (s.grid hs true l).remainder = 0 :=
    Nat.sub_eq_zero_of_le (sideAt_step s l).le
  have ha : ∀ n : ℕ, axisIndex s.L 0 n = n / s.L := fun n => by simp [axisIndex]
  unfold Grid.index
  rw [hr]
  change (((axisIndex s.L 0 z.1.val : ℕ) : ZMod (s.grid hs true l).coarse),
    ((axisIndex s.L 0 z.2.val : ℕ) : ZMod (s.grid hs true l).coarse)) = _
  rw [ha, ha]

theorem pathRadius_succ (L ρ m d₀ : ℕ) {j k : ℕ} (h : j ≤ k) :
    pathRadius L ρ m d₀ j (k + 1) = L * (pathRadius L ρ m d₀ j k + ρ * m + 1) := by
  unfold pathRadius
  rw [Nat.succ_sub h]

theorem mem_offsetBox_iff (N : ℕ) (a b : ℤ) :
    ((a, b) : Site 0 0) ∈ offsetBox N ↔ (-(N : ℤ) ≤ a ∧ a ≤ N) ∧ (-(N : ℤ) ≤ b ∧ b ≤ N) := by
  unfold offsetBox
  exact Finset.mem_product.trans (and_congr Finset.mem_Icc Finset.mem_Icc)

/-- A site below a block of the path square, up to `ρ m` blocks away, is in the path square of
the finer level. -/
theorem child_mem_pathBox (s : Schedule) (hs : s.Valid) (ρ m d₀ j : ℕ)
    (x : s.LevelSite true (Fin.last s.J)) (l : Fin s.J) (hj : j ≤ s.J - (l.val + 1))
    (y : (s.grid hs true l).Y) (hy : y ∈ pathBox s ρ m d₀ j x l.succ)
    (z : (s.grid hs true l).X) (hz : siteDist ((s.grid hs true l).index z) y ≤ ρ * m) :
    z ∈ pathBox s ρ m d₀ j x l.castSucc := by
  obtain ⟨⟨a₁, a₂⟩, ha, hy⟩ := hy
  replace ha := (mem_offsetBox_iff _ _ _).mp ha
  rw [index_reference] at hz
  have hf : (s.grid hs true l).fine = s.L * (s.grid hs true l).coarse := sideAt_step s l
  have hL : 0 < s.L := by have := hs.2.1; omega
  obtain ⟨b₁, hb₁, h₁⟩ := coordinate_child hf hL z.1 y.1 _ ha.1 (congrArg Prod.fst hy)
    ((Nat.le_add_right _ _).trans hz)
  obtain ⟨b₂, hb₂, h₂⟩ := coordinate_child hf hL z.2 y.2 _ ha.2 (congrArg Prod.snd hy)
    ((Nat.le_add_left _ _).trans hz)
  have hk : s.J - l.castSucc.val = s.J - l.succ.val + 1 := by
    have := l.isLt
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  change ∃ b ∈ offsetBox (pathRadius s.L ρ m d₀ j (s.J - l.castSucc.val)),
    z = placed s.L (s.J - l.castSucc.val) x b
  rw [hk, pathRadius_succ _ _ _ _ (by simpa only [Fin.val_succ] using hj)]
  exact ⟨(b₁, b₂), (mem_offsetBox_iff _ _ _).mpr ⟨hb₁, hb₂⟩, Prod.ext h₁ h₂⟩

end SigmaModel.Tilt.PathBoxes
