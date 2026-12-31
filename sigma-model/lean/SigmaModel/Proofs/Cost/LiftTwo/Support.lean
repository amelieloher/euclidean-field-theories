module

public import SigmaModel.Proofs.Cost.LiftTwo.Moments
public import SigmaModel.Proofs.Lift.BandFine.Geometry
public import SigmaModel.Proofs.Cost.Tuples.Geometry
public import SigmaModel.Proofs.Tools.TorusDist.Distance

/-! Support of copied lift differences, L4802, L4142, L4164 and L4915. -/

@[expose] public section

open scoped Matrix

namespace SigmaModel.CostLiftTwo

noncomputable section

variable {n L J : ℕ} [NeZero L] {X : TorusChain}

def microAncestor (g : ℕ → StepGrid) (i : ℕ) (x : X.Grp 0) : X.Grp i :=
  cast (congrArg X.Grp (Nat.zero_add i)) (X.liftAncestor g 0 i x)

theorem microAncestor_succ (g : ℕ → StepGrid) (i : ℕ)
    (hg : (g i).IsLawful) (hc : (X.per i).IsCoarse (g i) (X.per (i+1))) (x : X.Grp 0) :
    microAncestor g (i+1) x = (X.per i).blockOf (g i) (X.per (i+1)) (microAncestor g i x) := by
  have hc' : (X.per (0+i)).IsCoarse (g (0+i)) (X.per (0+i+1)) := by
    rwa [Nat.zero_add]
  unfold microAncestor
  rw [Tools.liftAncestor_succ X g 0 i (by simpa using hg) hc']
  have he (j j' : ℕ) (e : j = j') (z : X.Grp j) :
      cast (congrArg X.Grp (congrArg (fun k => k+1) e))
        ((X.per j).blockOf (g j) (X.per (j+1)) z) =
      (X.per j').blockOf (g j') (X.per (j'+1)) (cast (congrArg X.Grp e) z) := by
    subst j'
    rfl
  exact he (0+i) i (Nat.zero_add i) _

private theorem project_cast (a b : ℕ) (e : a = b) (x : Lattice) :
    cast (congrArg X.Grp e) ((X.per a).proj x) = (X.per b).proj x := by
  subst b
  rfl

omit [NeZero L] in
/-- Shift by a whole block to prescribe the ancestor without changing its residue. -/
theorem move_ancestor (φ : ℝ → ℝ) (hL : 0 < L) {k : ℕ}
    (hX : X.IsCompatible (fun _ => ordinaryGrid φ L) k)
    (i : ℕ) (hi : i ≤ k) (x : X.Grp 0) (y : X.Grp i) :
    ∃ x' : X.Grp 0, microAncestor (fun _ => ordinaryGrid φ L) i x' = y ∧
      (X.per 0).dist x x' ≤ (L : ℝ) ^ i *
        (X.per i).dist (microAncestor (fun _ => ordinaryGrid φ L) i x) y := by
  let g := fun _ : ℕ => ordinaryGrid φ L
  let G := ordinaryGrid φ (L ^ i)
  let z := (X.per 0).lift x
  have hl := ordinaryGrid_isLawful φ (pow_pos hL i)
  have ha (u : Lattice) :
      microAncestor g i ((X.per 0).proj u) = (X.per i).proj (G.index u) := by
    unfold microAncestor
    rw [LiftBandFine.ancestor_project hL hX 0 i (by omega),
      LiftBandFine.ancestor_pow φ hL, project_cast _ _ (Nat.zero_add i)]
  obtain ⟨d, hd, hnorm⟩ := ObsTorus.exists_shortest (X.per i) (microAncestor g i x) y
  refine ⟨(X.per 0).proj (z + G.mat *ᵥ d), ?_, ?_⟩
  · rw [ha, hl.index_add, map_add, hd, ← ha, Periods.proj_lift]
    abel
  · have h := ObsTorus.dist_le (X.per 0) (x := x)
      (y := (X.per 0).proj (z + G.mat *ᵥ d)) (z := G.mat *ᵥ d) (by
        rw [map_add, Periods.proj_lift]
        abel)
    rw [hl.euclNorm_mat, hnorm] at h
    exact_mod_cast h

omit [NeZero L] in
/-- The microscopic shift for one supported lift coefficient. -/
theorem move_parent (φ : ℝ → ℝ) (hL : 0 < L) {k i : ℕ}
    (hX : X.IsCompatible (fun _ => ordinaryGrid φ L) k) (hi : i < k)
    (x : X.Grp 0) (Y : X.Grp (i+1)) (R : ℝ)
    (hR : X.liftParentDist (ordinaryGrid φ L) i
      (microAncestor (fun _ => ordinaryGrid φ L) i x) Y ≤ R) :
    ∃ x' : X.Grp 0, microAncestor (fun _ => ordinaryGrid φ L) (i+1) x' = Y ∧
      (X.per 0).dist x x' ≤ (L : ℝ) ^ i * ((L : ℝ) + R) := by
  let g := fun _ : ℕ => ordinaryGrid φ L
  let a := microAncestor g i x
  have hg := ordinaryGrid_isLawful φ hL
  have hdist := Tools.blockOf_dist_le_parentDist X (g i) i hg (hX i hi) a a Y
  have hzero : (X.per i).dist a a = 0 := le_antisymm
    ((ObsTorus.dist_le (X.per i) (z := 0) (by simp)).trans_eq (by simp [euclNorm]))
    (DriftHighPrediction.dist_nonneg _ _ _)
  rw [hzero, zero_div, add_zero] at hdist
  rw [← microAncestor_succ g i hg (hX i hi) x] at hdist
  obtain ⟨x', hx', hdd⟩ := move_ancestor φ hL hX (i+1) (by omega) x Y
  refine ⟨x', hx', hdd.trans ?_⟩
  have hLL : 0 < (L : ℝ) := by positivity
  have hb : (X.per (i+1)).dist (microAncestor g (i+1) x) Y ≤ 1 + R / (L : ℝ) :=
    hdist.trans (add_le_add_right (div_le_div_of_nonneg_right hR hLL.le) 1)
  calc
    _ ≤ (L : ℝ) ^ (i+1) * (1 + R / L) := by gcongr
    _ = _ := by rw [pow_succ]; field_simp

/-- An inner-square collar absorbs a displacement of at most the difference of its widths. -/
theorem square_collar {R : ℕ} [NeZero R] {a x y : Site R R} {s v w : ℕ}
    (hy : y ∈ square (CostTuples.squareCorner a w w) (s - 2 * w))
    (hv : v ≤ w) (hd : (Periods.square R R).dist x y ≤ ((w - v : ℕ) : ℝ)) :
    x ∈ square (CostTuples.squareCorner a v v) (s - 2 * v) := by
  obtain ⟨i, hi, j, hj, rfl⟩ := CostTuples.mem_square_coords.mp hy
  obtain ⟨z, hz, hlen⟩ := ObsTorus.exists_shortest (Periods.square R R) x
    (CostTuples.squareCorner (CostTuples.squareCorner a w w) i j)
  have hb (c : Fin 2) : |z c| ≤ ((w - v : ℕ) : ℤ) := by
    exact_mod_cast (ObsTorus.coord_abs_le z c).trans (hlen.le.trans hd)
  have h0 := abs_le.mp (hb 0)
  have h1 := abs_le.mp (hb 1)
  let I : ℤ := w + i - v - z 0
  let K : ℤ := w + j - v - z 1
  have hI : 0 ≤ I := by dsimp [I]; omega
  have hK : 0 ≤ K := by dsimp [K]; omega
  refine CostTuples.mem_square_coords.mpr ⟨I.toNat, by dsimp [I]; omega,
    K.toNat, by dsimp [K]; omega, ?_⟩
  have he : x = CostTuples.squareCorner (CostTuples.squareCorner a w w) i j -
      (Periods.square R R).proj z := by
    rw [hz]
    abel
  rw [he]
  apply Prod.ext
  · change a.1 + (w : ZMod R) + (i : ZMod R) - (z 0 : ZMod R) =
      a.1 + (v : ZMod R) + (I.toNat : ZMod R)
    rw [show (I.toNat : ZMod R) = (I : ZMod R) by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ZMod R))
        (Int.toNat_of_nonneg hI)]
    push_cast [I]
    ring
  · change a.2 + (w : ZMod R) + (j : ZMod R) - (z 1 : ZMod R) =
      a.2 + (v : ZMod R) + (K.toNat : ZMod R)
    rw [show (K.toNat : ZMod R) = (K : ZMod R) by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ZMod R))
        (Int.toNat_of_nonneg hK)]
    push_cast [K]
    ring

/-- If the lifted coefficient is nonzero, any microscopic descendant of its first label
is within the sum of the step ranges of some supported top descendant. -/
theorem lifted_near (D : ℕ → LiftStepData n L) (φ : ℝ → ℝ) (hL : 0 < L)
    {k : ℕ} (R : ℕ → ℝ)
    (hX : X.IsCompatible (fun _ => ordinaryGrid φ L) k)
    (hstep : ∀ i < k, ∀ (ω : X.LocHistory J n) a b,
      X.liftHistoryStep D ω i a b ≠ 0 →
        X.liftParentDist (ordinaryGrid φ L) i a.1 b.1 ≤ R i)
    (F : X.LocHistory J n → Matrix (LiftLabel (X.Grp k) n) (LiftLabel (X.Grp k) n) ℝ)
    (ω : X.LocHistory J n) :
    ∀ i ≤ k, ∀ (a b : LiftLabel (X.Grp i) n) (x : X.Grp 0),
    microAncestor (fun _ => ordinaryGrid φ L) i x = a.1 →
    lifted D k i F ω a b ≠ 0 →
    ∃ c d : LiftLabel (X.Grp k) n, ∃ y : X.Grp 0,
      F ω c d ≠ 0 ∧ microAncestor (fun _ => ordinaryGrid φ L) k y = c.1 ∧
      (X.per 0).dist x y ≤ ∑ j ∈ Finset.Ico i k, (L : ℝ)^j * ((L : ℝ)+R j) := by
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self =>
    intro a b x hx h
    refine ⟨a, b, x, ?_, hx, ?_⟩
    · simpa only [lifted_diag] using h
    · simpa [Finset.Ico_self, euclNorm] using
        (ObsTorus.dist_le (X.per 0) (x := x) (y := x) (z := 0) (by simp))
  | of_succ i hi ih =>
    intro a b x hx h
    rw [lifted_step D hi, tensor_entry] at h
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    have ha := hstep i hi ω a c (left_ne_zero_of_mul (left_ne_zero_of_mul hd))
    rw [← hx] at ha
    obtain ⟨x', hx', hdist⟩ := move_parent φ hL hX hi x c.1 (R i) ha
    obtain ⟨u, v, y, huv, hy, hdy⟩ := ih c d x' hx' (right_ne_zero_of_mul hd)
    refine ⟨u,v,y,huv,hy, ?_⟩
    have he : (Finset.Ico i k).erase i = Finset.Ico (i+1) k := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_Ico]
      omega
    rw [← Finset.sum_erase_add _ _ (Finset.mem_Ico.mpr ⟨le_rfl, hi⟩), he, add_comm]
    exact (DriftHighPrediction.dist_triangle _ x x' y).trans (add_le_add hdist hdy)

theorem difference_near (D : ℕ → LiftStepData n L) (φ : ℝ → ℝ) (hL : 0 < L)
    {k : ℕ} (R : ℕ → ℝ) (hR : ∀ i < k, 0 ≤ R i)
    (hX : X.IsCompatible (fun _ => ordinaryGrid φ L) k)
    (hstep : ∀ i < k, ∀ (ω : X.LocHistory J n) a b,
      X.liftHistoryStep D ω i a b ≠ 0 →
        X.liftParentDist (ordinaryGrid φ L) i a.1 b.1 ≤ R i)
    (F : X.LocHistory J n → Matrix (LiftLabel (X.Grp k) n) (LiftLabel (X.Grp k) n) ℝ)
    (ω : X.LocHistory J n) {i : ℕ} (hi : i < k)
    (a b : LiftLabel (X.Grp i) n) (x : X.Grp 0)
    (hx : microAncestor (fun _ => ordinaryGrid φ L) i x = a.1)
    (h : difference D (fun _ => ordinaryGrid φ L) k i F ω a b ≠ 0) :
    ∃ c d : LiftLabel (X.Grp k) n, ∃ y : X.Grp 0,
      F ω c d ≠ 0 ∧ microAncestor (fun _ => ordinaryGrid φ L) k y = c.1 ∧
      (X.per 0).dist x y ≤ ∑ j ∈ Finset.Ico i k, (L : ℝ)^j * ((L : ℝ)+R j) := by
  classical
  let g := fun _ : ℕ => ordinaryGrid φ L
  have h' : lifted D k i F ω a b ≠ 0 ∨
      lifted D k (i+1) F ω (parentLabel g i a) (parentLabel g i b) ≠ 0 := by
    by_contra! hn
    exact h (by simp [difference, readTensor, hn, g])
  rcases h' with h' | h'
  · exact lifted_near D φ hL R hX hstep F ω i hi.le a b x hx h'
  · have hx' : microAncestor g (i+1) x = (parentLabel g i a).1 := by
      rw [microAncestor_succ g i (ordinaryGrid_isLawful φ hL) (hX i hi) x, hx]
      rfl
    obtain ⟨u,v,y,huv,hy,hdy⟩ := lifted_near D φ hL R hX hstep F ω (i+1)
      (by omega) _ _ x hx' h'
    exact ⟨u,v,y,huv,hy,hdy.trans (Finset.sum_le_sum_of_subset_of_nonneg
      (by
        intro j hj
        exact Finset.mem_Ico.mpr
          ⟨by have := (Finset.mem_Ico.mp hj).1; omega, (Finset.mem_Ico.mp hj).2⟩)
      (fun j hj _ => by
        have := hR j (Finset.mem_Ico.mp hj).2
        positivity))⟩

end
end SigmaModel.CostLiftTwo


