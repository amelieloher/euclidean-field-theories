module

public import SigmaModel.Proofs.Cost.PathLength.Indices
public import SigmaModel.Proofs.Cost.PathLength.Geometry
public import SigmaModel.Proofs.Cost.PathLength.Moments
public import SigmaModel.Proofs.Cost.PathLength.Direction
public import SigmaModel.Proofs.Cost.PathLength.Scales

/-!
# Rotation paths on histories, L5041 and L5074–L5089

A history path records the fixed geometry and measure used by the moment estimates.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.L2Operator
open Classical

namespace SigmaModel.CostPathLength

open FormCalc

/-- Data shared by the successive projection estimates. -/
structure HistoryPath (X : TorusChain) (n J : ℕ) where
  φ : ℝ → ℝ
  L : ℕ
  Lpos : 0 < L
  compatible : X.IsCompatible (fun _ => ordinaryGrid φ L) J
  m : ℕ
  m_le : m ≤ J
  B : ℕ → ℝ
  stiffness_pos : ∀ k ≤ m, 0 < B k
  μ : Measure (X.LocHistory J n)
  Q : Finset (X.Grp 0)
  Q_ne : Q.Nonempty
  S : Finset (X.Grp 0)
  subset_Q : S ⊆ Q
  saturated : ∀ k ≤ m, ∀ x y,
    ancestorAt X (fun _ => ordinaryGrid φ L) k x =
      ancestorAt X (fun _ => ordinaryGrid φ L) k y → x ∈ S → y ∈ S

namespace HistoryPath

variable {X : TorusChain} {n J : ℕ} (D : HistoryPath X n J)

abbrev g : ℕ → StepGrid := fun _ => ordinaryGrid D.φ D.L

noncomputable abbrev levels : List ℕ := costLevels D.B D.m
noncomputable abbrev k (i : ℕ) := level D.B D.m i
noncomputable abbrev last : ℕ := D.levels.length - 1

theorem k_le {i : ℕ} (hi : i < D.levels.length) : D.k i ≤ D.m :=
  CostAngleSpeed.mem_levels_le (level_mem hi)

theorem last_lt : D.last < D.levels.length := by
  change (costLevels D.B D.m).length - 1 < (costLevels D.B D.m).length
  have := List.length_pos_iff.mpr (levels_ne_nil D.B D.m)
  omega

/-- Ancestor spin and retained matrices on the microscopic descendants. -/
@[expose] def spin (ω : X.LocHistory J n) (x : X.Grp 0) (k : ℕ) : Sph n :=
  costAncestorSpin D.g ω k x

@[expose] noncomputable def R (A : Matrix (Fin n) (Fin n) ℝ) (i : ℕ)
    (x : X.Grp 0) (ω : X.LocHistory J n) : Matrix (Fin n) (Fin n) ℝ :=
  retainedAt (D.spin ω x) A D.B D.m i

theorem R_skew (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    (i : ℕ) (x : X.Grp 0) (ω : X.LocHistory J n) : (D.R A i x ω).transpose = -D.R A i x ω :=
  retain_skew _ _ hA _

theorem R_horizontal (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    {i : ℕ} (hi : i < D.levels.length) (x : X.Grp 0) (ω : X.LocHistory J n) :
    horizontalPart (D.spin ω x (D.k i)) (D.R A i x ω) = D.R A i x ω :=
  retainedAt_horizontal _ _ hA hi

theorem R_succ (A : Matrix (Fin n) (Fin n) ℝ) {i : ℕ}
    (hi : i + 1 < D.levels.length) (x : X.Grp 0) (ω : X.LocHistory J n) :
    D.R A (i + 1) x ω = horizontalPart (D.spin ω x (D.k (i + 1))) (D.R A i x ω) :=
  retainedAt_succ _ _ hi

theorem spin_const {l k : ℕ} (hl : l ≤ k) (hk : k ≤ J)
    {x y : X.Grp 0} (he : ancestorAt X D.g l x = ancestorAt X D.g l y)
    (ω : X.LocHistory J n) : D.spin ω x k = D.spin ω y k := by
  have he' : ancestorAt X D.g k x = ancestorAt X D.g k y := by
    obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [ancestorAt_add D.Lpos D.compatible l h hk,
      ancestorAt_add D.Lpos D.compatible l h hk, he]
  simp only [spin, ancestorSpin_eq ω hk, he']

private theorem retain_congr (s t : ℕ → Sph n) (A : Matrix (Fin n) (Fin n) ℝ)
    (ks : List ℕ) (h : ∀ k ∈ ks, s k = t k) : retain s A ks = retain t A ks := by
  induction ks generalizing A with
  | nil => simp [retain]
  | cons k ks ih =>
    simp only [retain, List.foldl_cons]
    have he := h k (List.mem_cons_self ..)
    rw [he]
    exact ih _ (fun l hl => h l (List.mem_cons_of_mem _ hl))

theorem R_const (A : Matrix (Fin n) (Fin n) ℝ) {i : ℕ} (hi : i < D.levels.length)
    {x y : X.Grp 0} (he : ancestorAt X D.g (D.k i) x = ancestorAt X D.g (D.k i) y)
    (ω : X.LocHistory J n) : D.R A i x ω = D.R A i y ω := by
  apply retain_congr
  intro k hk
  obtain ⟨j, hj, he'⟩ := List.mem_iff_getElem.mp hk
  have hj' : j < D.levels.length := by
    rw [List.length_take] at hj
    omega
  have hji : j ≤ i := by rw [List.length_take] at hj; omega
  have he'' : k = D.k j := by
    change k = level D.B D.m j
    rw [level_eq hj']
    rw [List.getElem_take] at he'
    exact he'.symm
  rw [he'']
  exact D.spin_const (level_antitone hji hi) ((D.k_le hj').trans D.m_le) he ω

theorem ancestor_surjective {k : ℕ} (hk : k ≤ J) :
    Function.Surjective (ancestorAt X D.g k) := by
  intro y
  by_contra! h
  have he := sum_ancestorAt D.Lpos D.compatible hk (fun z => if z = y then (1 : ℝ) else 0)
  simp [h] at he
  exact (pow_ne_zero _ (by exact_mod_cast D.Lpos.ne')) he.symm

/-- A representative microscopic descendant of each cell. -/
@[expose] noncomputable def representative {k : ℕ} (hk : k ≤ J) (y : X.Grp k) : X.Grp 0 :=
  (D.ancestor_surjective hk y).choose

theorem representative_ancestor {k : ℕ} (hk : k ≤ J) (y : X.Grp k) :
    ancestorAt X D.g k (D.representative hk y) = y :=
  (D.ancestor_surjective hk y).choose_spec

@[expose] noncomputable def coarseR (A : Matrix (Fin n) (Fin n) ℝ) {i : ℕ}
    (hi : i < D.levels.length) (y : X.Grp (D.k i)) (ω : X.LocHistory J n) :=
  D.R A i (D.representative ((D.k_le hi).trans D.m_le) y) ω

theorem coarseR_read (A : Matrix (Fin n) (Fin n) ℝ) {i : ℕ} (hi : i < D.levels.length)
    (x : X.Grp 0) (ω : X.LocHistory J n) :
    D.coarseR A hi (ancestorAt X D.g (D.k i) x) ω = D.R A i x ω :=
  D.R_const A hi (D.representative_ancestor _ _) ω

/-- Scaled size used in the statement's moment bound. -/
@[expose] noncomputable def size (A : Matrix (Fin n) (Fin n) ℝ) (i : ℕ)
    (x : X.Grp 0) (ω : X.LocHistory J n) : ℝ :=
  if x ∈ D.S then Real.sqrt (D.B (D.k i) / D.B D.m) * Real.sqrt (soNormSq (D.R A i x ω))
  else 0

/-- The prefix read agrees with the moment carrier in CostPathMoments. -/
theorem size_path_entry (A : Matrix (Fin n) (Fin n) ℝ) {i : ℕ}
    (hi : i < D.levels.length) (x : X.Grp 0) (ω : X.LocHistory J n) :
    D.size A i x ω =
      if x ∈ D.S then
        let v := ((costPath (D.spin ω x) A D.levels)[i]?).getD (0, 0, 0)
        Real.sqrt (D.B v.1 / D.B D.m) * Real.sqrt (soNormSq v.2.1)
      else 0 := by
  unfold size R
  have h := path_entry_retained (D.spin ω x) A hi
  dsimp only [levels, k]
  rw [h.1, h.2]

/-- Random scaled mean squared length of one retained rotation. -/
@[expose] noncomputable def energy (A : Matrix (Fin n) (Fin n) ℝ) (i : ℕ)
    (ω : X.LocHistory J n) : ℝ :=
  (D.Q.card : ℝ)⁻¹ * ∑ x ∈ D.S, (D.B (D.k i) / D.B D.m) * soNormSq (D.R A i x ω)

theorem size_sq (A : Matrix (Fin n) (Fin n) ℝ) {i : ℕ} (hi : i < D.levels.length)
    {x : X.Grp 0} (hx : x ∈ D.S) (ω : X.LocHistory J n) :
    D.size A i x ω ^ 2 = (D.B (D.k i) / D.B D.m) * soNormSq (D.R A i x ω) := by
  simp only [size, hx, ite_true, mul_pow, Real.sq_sqrt (soNormSq_nonneg _)]
  rw [Real.sq_sqrt (div_nonneg (D.stiffness_pos _ (D.k_le hi)).le
    (D.stiffness_pos _ le_rfl).le)]

end HistoryPath

end SigmaModel.CostPathLength

