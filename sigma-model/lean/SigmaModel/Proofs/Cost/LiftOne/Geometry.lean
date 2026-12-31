module

public import SigmaModel.Proofs.Cost.LiftOne.Algebra
public import SigmaModel.Proofs.Cost.Tuples.Geometry
public import SigmaModel.Proofs.Drift.MapFolding.Winding
public import SigmaModel.Proofs.Obs.Energy.PrecisionKernel

/-! Descendant collars for the one-label lift, L4802 and L4915. -/

@[expose] public section

open scoped Matrix

namespace SigmaModel.CostLiftOne

variable {L J : ℕ} {φ : ℝ → ℝ} {t : ℕ → ℕ} [∀ i, NeZero (t i)]

local notation "X" => rectChain t t
local notation "g" => fun _ : ℕ => ordinaryGrid φ L

/-- Read a microscopic site's ancestor at its absolute level. -/
noncomputable def owner (l : ℕ) (x : (X).Grp 0) : (X).Grp l :=
  cast (congrArg (X).Grp (Nat.zero_add l)) ((X).liftAncestor g 0 l x)

theorem owner_project (hL : 0 < L) (hc : (X).IsCompatible g J) (l : ℕ) (hl : l ≤ J)
    (z : Lattice) :
    owner (φ := φ) (L := L) l ((X).per 0 |>.proj z) =
      ((X).per l).proj ((ordinaryGrid φ (L^l)).index z) := by
  unfold owner
  rw [LiftBandFine.ancestor_project hL hc 0 l (by omega),
    LiftBandFine.ancestor_pow φ hL]
  have hcast (a b : ℕ) (e : a = b) (z : Lattice) :
      cast (congrArg (X).Grp e) (((X).per a).proj z) = ((X).per b).proj z := by
    subst b
    rfl
  exact hcast _ _ (Nat.zero_add l) _

theorem owner_succ (hL : 0 < L) (hc : (X).IsCompatible g J) {l : ℕ} (hl : l < J)
    (x : (X).Grp 0) :
    owner (φ := φ) (L := L) (l+1) x =
      ((X).per l).blockOf (ordinaryGrid φ L) ((X).per (l+1))
        (owner (φ := φ) (L := L) l x) := by
  unfold owner
  have h := Tools.liftAncestor_succ X g 0 l (ordinaryGrid_isLawful φ hL) (hc _ (by omega)) x
  rw [h]
  have he (a b : ℕ) (e : a = b) (y : (X).Grp a) :
      cast (congrArg (X).Grp (congrArg (fun j => j+1) e))
        (((X).per a).blockOf (ordinaryGrid φ L) ((X).per (a+1)) y) =
      ((X).per b).blockOf (ordinaryGrid φ L) ((X).per (b+1)) (cast (congrArg (X).Grp e) y) := by
    subst b
    rfl
  exact he _ _ (Nat.zero_add l) _

theorem owner_zero (x : (X).Grp 0) : owner (φ := φ) (L := L) 0 x = x := by
  simp [owner, TorusChain.liftAncestor, ancestor, Periods.proj_lift]

/-- Translating a descendant by a coarse displacement scaled to microscopic units. -/
theorem owner_shift (hL : 0 < L) (hc : (X).IsCompatible g J) {l : ℕ} (hl : l ≤ J)
    (x : (X).Grp 0) (y : (X).Grp l) :
    ∃ z : (X).Grp 0, owner (φ := φ) (L := L) l z = y ∧
      ((X).per 0).dist x z ≤ (L : ℝ)^l * ((X).per l).dist
        (owner (φ := φ) (L := L) l x) y := by
  let M := ordinaryGrid φ (L^l)
  obtain ⟨v, hv, hd⟩ := ObsTorus.exists_shortest ((X).per l)
    (owner (φ := φ) (L := L) l x) y
  let z := ((X).per 0).proj (((X).per 0).lift x + M.mat *ᵥ v)
  refine ⟨z, ?_, ?_⟩
  · have hx := owner_project hL hc l hl (((X).per 0).lift x)
    rw [((X).per 0).proj_lift] at hx
    rw [owner_project hL hc l hl, (ordinaryGrid_isLawful φ (pow_pos hL l)).index_add,
      map_add, ← hx, hv, add_sub_cancel]
  · apply (ObsTorus.dist_le _ (z := M.mat *ᵥ v) (by
      simp [z, map_add, Periods.proj_lift])).trans
    rw [LiftBandFine.ordinary_mat, ← hd]
    have he : euclNorm ((L^l : ℕ) • v) = (L : ℝ)^l * euclNorm v := by
      unfold euclNorm
      simp only [Pi.smul_apply, nsmul_eq_mul]
      push_cast
      rw [show ((L : ℝ)^l * (v 0 : ℝ))^2 + ((L : ℝ)^l * (v 1 : ℝ))^2 =
        ((L : ℝ)^l)^2 * ((v 0 : ℝ)^2 + (v 1 : ℝ)^2) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [he]

/-- A nonzero lifted coefficient at level i comes from a top coefficient whose cell
is within the sum of the one-step ranges, in microscopic units. -/
theorem lifted_support {n J k : ℕ} [NeZero L] (D : ℕ → LiftStepData n L)
    (hk : k ≤ J) (hL : 0 < L) (hc : (X).IsCompatible g J)
    (F : LiftLabel ((X).Grp k) n → (X).LocHistory J n → ℝ)
    (R : ℕ → ℝ)
    (hker : ∀ i < k, ∀ (q : (X).LocHistory J n) a b, (X).liftHistoryStep D q i a b ≠ 0 →
      (X).liftParentDist (g i) i a.1 b.1 ≤ R i) :
    ∀ i ≤ k, ∀ q a (x : (X).Grp 0), owner (φ := φ) (L := L) i x = a.1 →
      lifted D k F i a q ≠ 0 →
      ∃ (b : LiftLabel ((X).Grp k) n) (y : (X).Grp 0),
        F b q ≠ 0 ∧ owner (φ := φ) (L := L) k y = b.1 ∧
          ((X).per 0).dist x y ≤ ∑ j ∈ Finset.Ico i k, (L : ℝ)^j * (L + R j) := by
  classical
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self =>
    intro q a x hx ha
    have he := congrFun (lifted_top D k F q) a
    rw [he] at ha
    refine ⟨a, x, ha, hx, ?_⟩
    simp only [Finset.Ico_self, Finset.sum_empty]
    exact (ObsTorus.dist_le _ (z := 0) (by simp)).trans_eq (by simp [euclNorm])
  | of_succ i hi ih =>
    intro q a x hx ha
    rw [lifted_step D hi] at ha
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    have hkb := (mul_ne_zero_iff.mp hb).1
    have hFb := (mul_ne_zero_iff.mp hb).2
    have hd := Tools.blockOf_dist_le_parentDist X (g i) i
      (ordinaryGrid_isLawful φ hL) (hc i (by omega)) a.1 a.1 b.1
    have hzero : ((X).per i).dist a.1 a.1 = 0 := le_antisymm
      (ObsTorus.dist_le _ (z := 0) (by simp) |>.trans_eq (by simp [euclNorm]))
      (ObsEnergy.dist_nonneg _ _ _)
    rw [hzero, zero_div, add_zero] at hd
    obtain ⟨y, hy, hxy⟩ := owner_shift hL hc (show i+1 ≤ J by omega) x b.1
    rw [owner_succ hL hc (by omega), hx] at hxy
    obtain ⟨c, z, hF, hz, hyz⟩ := ih q b y hy hFb
    have hLpos : 0 < (L : ℝ) := by exact_mod_cast hL
    have hside : ((g i).side : ℝ) = L := by simp [ordinaryGrid]
    rw [hside] at hd
    have hxy' : ((X).per 0).dist x y ≤ (L : ℝ)^i * (L + R i) := by
      calc
        _ ≤ (L : ℝ)^(i+1) * (1 + (X).liftParentDist (g i) i a.1 b.1 / L) :=
          hxy.trans (mul_le_mul_of_nonneg_left hd (by positivity))
        _ ≤ (L : ℝ)^i * (L + R i) := by
          rw [pow_succ]
          have h := hker i hi q a b hkb
          field_simp
          gcongr
    exact ⟨c, z, hF, hz, (ObsEnergy.dist_triangle ((X).per 0) x y z).trans (by
      rw [Finset.sum_eq_sum_Ico_succ_bot hi]
      linarith)⟩

theorem delta_support {n k : ℕ} [NeZero L] (D : ℕ → LiftStepData n L)
    (hk : k ≤ J) (hL : 0 < L) (hc : (X).IsCompatible g J)
    (F : LiftLabel ((X).Grp k) n → (X).LocHistory J n → ℝ)
    (R : ℕ → ℝ) (hR : ∀ i < k, 0 ≤ R i)
    (hker : ∀ i < k, ∀ (q : (X).LocHistory J n) a b, (X).liftHistoryStep D q i a b ≠ 0 →
      (X).liftParentDist (g i) i a.1 b.1 ≤ R i)
    {i : ℕ} (hi : i < k) (q : (X).LocHistory J n) (a : LiftLabel ((X).Grp i) n)
    (x : (X).Grp 0) (hx : owner (φ := φ) (L := L) i x = a.1)
    (ha : delta D g k F i a q ≠ 0) :
    ∃ (b : LiftLabel ((X).Grp k) n) (y : (X).Grp 0),
      F b q ≠ 0 ∧ owner (φ := φ) (L := L) k y = b.1 ∧
        ((X).per 0).dist x y ≤ ∑ j ∈ Finset.Ico i k, (L : ℝ)^j * (L + R j) := by
  by_cases h : lifted D k F i a q = 0
  · have h' : lifted D k F (i+1)
        (((X).per i).blockOf (g i) ((X).per (i+1)) a.1, a.2) q ≠ 0 := by
      intro hz
      apply ha
      simp [delta, readParent, h, hz]
    have hx' : owner (φ := φ) (L := L) (i+1) x =
        ((X).per i).blockOf (g i) ((X).per (i+1)) a.1 := by
      rw [owner_succ hL hc (by omega), hx]
    obtain ⟨b, y, hb, hy, hd⟩ := lifted_support D hk hL hc F R hker
      (i+1) (by omega) q _ x hx' h'
    refine ⟨b, y, hb, hy, hd.trans ?_⟩
    rw [Finset.sum_eq_sum_Ico_succ_bot hi]
    exact le_add_of_nonneg_left (mul_nonneg (by positivity) (add_nonneg (by positivity) (hR i hi)))
  · exact lifted_support D hk hL hc F R hker i hi.le q a x hx h

/-- A real Euclidean bound gives membership in the square with a smaller collar. -/
theorem square_collar {R : ℕ} [NeZero R] (a x y : Site R R) {S w v : ℕ}
    (hy : y ∈ square (a + ((w : ZMod R), (w : ZMod R))) (S-2*w))
    (hd : (Periods.square R R).dist y x + v ≤ w) :
    x ∈ square (a + ((v : ZMod R), (v : ZMod R))) (S-2*v) := by
  obtain ⟨i, hi, j, hj, rfl⟩ := CostTuples.mem_square_coords.mp hy
  obtain ⟨d, he, hn⟩ := ObsTorus.exists_shortest (Periods.square R R)
    (CostTuples.squareCorner (a + ((w : ZMod R), (w : ZMod R))) i j) x
  have hc (z : Fin 2) : |(d z : ℝ)| + v ≤ w := by
    rw [← hn] at hd
    linarith [ObsTorus.coord_abs_le d z]
  have hvw : v ≤ w := by
    exact_mod_cast (show (v : ℝ) ≤ w by linarith [hc 0, abs_nonneg (d 0 : ℝ)])
  have hs : 2*w < S := by omega
  let I := ((w : ℤ) - v + i + d 0).toNat
  let K := ((w : ℤ) - v + j + d 1).toNat
  have hbound (z : Fin 2) : -((w : ℤ) - v) ≤ d z ∧ d z ≤ (w : ℤ) - v := by
    have h := abs_le.mp (show |(d z : ℝ)| ≤ (w : ℝ) - v by linarith [hc z])
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  have hI : (I : ℤ) = (w : ℤ) - v + i + d 0 :=
    Int.toNat_of_nonneg (by have := (hbound 0).1; omega)
  have hK : (K : ℤ) = (w : ℤ) - v + j + d 1 :=
    Int.toNat_of_nonneg (by have := (hbound 1).1; omega)
  refine CostTuples.mem_square_coords.mpr ⟨I, by have := (hbound 0).2; omega,
    K, by have := (hbound 1).2; omega, ?_⟩
  have hI' := congrArg (fun z : ℤ => (z : ZMod R)) hI
  have hK' := congrArg (fun z : ℤ => (z : ZMod R)) hK
  have hex : x = CostTuples.squareCorner (a + ((w : ZMod R), (w : ZMod R))) i j +
      (Periods.square R R).proj d := by rw [he]; abel
  rw [hex]
  apply Prod.ext
  · change a.1 + (w : ZMod R) + (i : ZMod R) + (d 0 : ZMod R) =
      a.1 + (v : ZMod R) + (I : ZMod R)
    push_cast at hI'
    rw [hI']
    abel
  · change a.2 + (w : ZMod R) + (j : ZMod R) + (d 1 : ZMod R) =
      a.2 + (v : ZMod R) + (K : ZMod R)
    push_cast at hK'
    rw [hK']
    abel

end SigmaModel.CostLiftOne

