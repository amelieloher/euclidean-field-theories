module

public import SigmaModel.Proofs.Step.Symmetry.Relabel

/-!
# Signed vector and kernel relabeling for FormalSymmetry (L1900–L1934)
An oriented row changes sign when its positive direction is reversed.
-/

@[expose] public section

namespace SigmaModel.StepSymmetry

variable {X X' : Type} (e : X ≃ X) (f : X' ≃ X')

/-- Relabel a vector and multiply it by a row sign. -/
def VecMoved (s : ℝ) (U V : FormalVec X X') : Prop :=
  ∀ a, V (legEquiv e f a) = s • renameFormal e f (U a)

theorem vec_leg (a : Leg X X') :
    VecMoved e f 1 (legVec a) (legVec (legEquiv e f a)) := by
  classical
  intro b
  by_cases hb : a = b
  · subst b
    simp [legVec]
  · have h := (legEquiv e f).injective.ne hb
    simp [legVec, Ne.symm hb, Ne.symm h]

theorem VecMoved.add {s : ℝ} {U V U' V' : FormalVec X X'}
    (hU : VecMoved e f s U U') (hV : VecMoved e f s V V') :
    VecMoved e f s (U + V) (U' + V') := by
  intro a
  simp only [Pi.add_apply, hU a, hV a, map_add, smul_add]

theorem VecMoved.sub {s : ℝ} {U V U' V' : FormalVec X X'}
    (hU : VecMoved e f s U U') (hV : VecMoved e f s V V') :
    VecMoved e f s (U - V) (U' - V') := by
  intro a
  simp only [Pi.sub_apply, hU a, hV a, map_sub, smul_sub]

theorem VecMoved.neg {s : ℝ} {U U' : FormalVec X X'}
    (h : VecMoved e f s U U') :
    VecMoved e f s (-U) (-U') := by
  intro a
  simp only [Pi.neg_apply, h a, map_neg, smul_neg]

theorem VecMoved.smul {s t : ℝ} {U U' : FormalVec X X'}
    {F F' : Formal X X'} (hU : VecMoved e f s U U')
    (hF : F' = t • renameFormal e f F) :
    VecMoved e f (t * s) (F • U) (F' • U') := by
  intro a
  simp only [Pi.smul_apply, smul_eq_mul, hU a, hF, map_mul]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]

theorem VecMoved.scalar {s : ℝ} {U U' : FormalVec X X'}
    {F F' : Formal X X'} (hU : VecMoved e f s U U') (hF : F' = renameFormal e f F) :
    VecMoved e f s (F • U) (F' • U') := by
  simpa only [one_smul, one_mul] using hU.smul e f (t := 1) (by simpa only [one_smul] using hF)

theorem dot_moved {s t : ℝ} {U V U' V' : FormalVec X X'}
    (hU : VecMoved e f s U U') (hV : VecMoved e f t V V') :
    formalDot U' V' = (s * t) • renameFormal e f (formalDot U V) := by
  unfold formalDot
  rw [← formalSum_reindex (Equiv.prodCongr (legEquiv e f) (legEquiv e f)), renameFormal_sum,
    ← formalSum_smul]
  congr 1
  funext ab
  obtain ⟨a, b⟩ := ab
  simp only [Equiv.prodCongr_apply, Prod.map, hU a, hV b, map_mul, renameFormal_letter]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc]

theorem tang_moved {s : ℝ} {U T U' T' : FormalVec X X'}
    (hT : VecMoved e f 1 T T') (hU : VecMoved e f s U U') :
    VecMoved e f s (formalTang T U) (formalTang T' U') := by
  unfold formalTang
  apply VecMoved.sub e f hU
  simpa only [one_mul, mul_one] using
    hT.smul e f (t := s) (by simpa only [one_mul] using dot_moved e f hT hU)

theorem sqrt_move (F : Formal X X') :
    formalSqrt (renameFormal e f F) = renameFormal e f (formalSqrt F) := by
  simp only [formalSqrt, map_one, map_sub, map_smul, map_pow]

theorem invSqrt_move (F : Formal X X') :
    formalInvSqrt (renameFormal e f F) = renameFormal e f (formalInvSqrt F) := by
  simp only [formalInvSqrt, map_one, map_add, map_smul, map_pow]

theorem halfLog_move (F : Formal X X') :
    formalHalfLog (renameFormal e f F) = renameFormal e f (formalHalfLog F) := by
  simp only [formalHalfLog, map_add, map_smul, map_pow]

theorem spin_move (Y : X') :
    VecMoved e f 1 (outSpin Y) (outSpin (f Y)) := by
  unfold outSpin
  apply VecMoved.add e f
  · apply VecMoved.scalar e f (vec_leg e f .pole)
    rw [← sqrt_move, map_mul, map_pow, renameFormal_g, renameFormal_letter]
    rfl
  · exact VecMoved.scalar e f (vec_leg e f (.out Y)) (renameFormal_g e f).symm

/-- Kernel covariance with the signs of the source and target rows. -/
def KernelMoved {A B : Type} (p : A ≃ A) (q : B ≃ B) (s : A → ℝ) (t : B → ℝ)
    (K : A → B → ℝ) : Prop :=
  ∀ x y, K (p x) (q y) = s x * t y * K x y

theorem kernel_vec_move {A B : Type} {p : A ≃ A} {q : B ≃ B} {s : A → ℝ} {t : B → ℝ}
    {K : A → B → ℝ} (hk : KernelMoved p q s t K) (ht : ∀ y, t y * t y = 1)
    {U : B → FormalVec X X'} (hu : ∀ y, VecMoved e f (t y) (U y) (U (q y))) (x : A) :
    VecMoved e f (s x) (kerVec K U x) (kerVec K U (p x)) := by
  intro a
  unfold kerVec
  rw [← formalSum_reindex q, renameFormal_sum, ← formalSum_smul]
  congr 1
  funext y
  simp only [hk x y, hu y a, map_smul, smul_smul]
  congr 1
  calc
    s x * t y * K x y * t y = s x * K x y * (t y * t y) := by ring
    _ = s x * K x y := by rw [ht, mul_one]

theorem kernel_transpose_move {A B : Type} {p : A ≃ A} {q : B ≃ B}
    {s : A → ℝ} {t : B → ℝ} {K : A → B → ℝ} (hk : KernelMoved p q s t K) :
    KernelMoved q p t s (kerT K) := by
  intro y x
  rw [kerT, hk, mul_comm (t y) (s x)]
  rfl

theorem kernel_mul_move {A B D : Type} {p : A ≃ A} {q : B ≃ B} {v : D ≃ D}
    {s : A → ℝ} {t : B → ℝ} {u : D → ℝ} {K : A → B → ℝ} {J : B → D → ℝ}
    (hk : KernelMoved p q s t K) (hj : KernelMoved q v t u J)
    (ht : ∀ y, t y * t y = 1) :
    KernelMoved p v s u (kerMul K J) := by
  intro x z
  rw [kerMul, kerMul, ← q.tsum_eq (fun y => K (p x) y * J y (v z)), ← tsum_mul_left]
  apply tsum_congr
  intro y
  rw [hk, hj]
  calc
    s x * t y * K x y * (t y * u z * J y z) =
        (s x * u z) * (K x y * J y z) * (t y * t y) := by ring
    _ = _ := by rw [ht, mul_one]

end SigmaModel.StepSymmetry
