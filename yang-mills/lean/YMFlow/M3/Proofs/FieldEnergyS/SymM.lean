module

public import YMFlow.M3.Proofs.FieldEnergyS.SymO

/-!
# l.fieldenergy, Part B: the lines and the gauge determinant under a symmetry

`LSym`: an orthogonal matrix `O` on the field labels and one, `Q`, on the gauge labels which respect the tree and the coarse points,
and the linear map `σ` of the fields. `GCov`: the fields `U'`, `U` and the kernels are related by the symmetry. Then
`Π_𝔨' = O Π_𝔨 Oᵀ` (`GCov.proj`) and `det R'(A) = det R(σA)` (`GCov.det`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {L : ℕ+} {TT : Type}

/-! ## Inverses of a block -/

section Block

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A matrix on a subset of the labels extended by zero. -/
def extP (P : I → Prop) (M : Matrix {i // P i} {i // P i} ℝ) : Matrix I I ℝ := fun i j =>
  if h : P i ∧ P j then M ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

omit [DecidableEq I] in
theorem sum_block {P : I → Prop} [Fintype {i // P i}] (f : I → ℝ) (hf : ∀ i, ¬ P i → f i = 0) : ∑ i : {i // P i}, f i.1 = ∑ i, f i := by
  rw [← Finset.sum_subtype (Finset.univ.filter P) (by simp) f]
  exact Finset.sum_filter_of_ne fun i _ h => by by_contra h'; exact h (hf i h')

variable {O : Matrix I I ℝ} {P : I → Prop}

/-- The block of an orthogonal matrix. -/
def blk (O : Matrix I I ℝ) (P : I → Prop) : Matrix {i // P i} {i // P i} ℝ := fun i j => O i.1 j.1

theorem blk_orth [Fintype {i // P i}] [DecidableEq {i // P i}] (hO : O.transpose * O = 1) (hP : ∀ i j, O i j ≠ 0 → (P i ↔ P j)) :
    (blk O P).transpose * blk O P = 1 := by
  ext i j
  have h1 := congrFun (congrFun hO i.1) j.1
  rw [Matrix.mul_apply] at h1 ⊢
  refine (sum_block (P := P) (fun k => O k i.1 * O k j.1) fun k hk => ?_).trans (h1.trans ?_)
  · have : O k i.1 = 0 := by by_contra h; exact hk ((hP _ _ h).2 i.2)
    rw [this, zero_mul]
  · rw [Matrix.one_apply, Matrix.one_apply]
    by_cases h : i = j
    · rw [if_pos h, if_pos (congrArg _ h)]
    · rw [if_neg h, if_neg fun h' => h (Subtype.ext h')]

/-- The inverse of a block under an orthogonal change of the labels which respects the block. -/
theorem extP_inv [Fintype {i // P i}] [DecidableEq {i // P i}] (hO : O.transpose * O = 1) (hP : ∀ i j, O i j ≠ 0 → (P i ↔ P j)) {H H' : Matrix I I ℝ}
    (hH : H' = O * H * O.transpose) :
    extP P (blk H' P)⁻¹ = O * extP P (blk H P)⁻¹ * O.transpose := by
  have hb := blk_orth hO hP
  have hb' : blk O P * (blk O P).transpose = 1 := mul_eq_one_comm.1 hb
  have z1 : ∀ i j, P i → ¬ P j → O i j = 0 := fun i j h1 h2 => by by_contra h; exact h2 ((hP _ _ h).1 h1)
  have z2 : ∀ i j, ¬ P i → P j → O i j = 0 := fun i j h1 h2 => by by_contra h; exact h1 ((hP _ _ h).2 h2)
  have h1 : blk H' P = blk O P * blk H P * (blk O P).transpose := by
    ext i j
    have h2 : H' i.1 j.1 = ∑ l, (∑ k, O i.1 k * H k l) * O j.1 l := by
      rw [hH, Matrix.mul_apply]; rfl
    refine h2.trans ?_
    rw [Matrix.mul_apply, ← sum_block (P := P) _ fun l hl => by rw [z1 _ _ j.2 hl, mul_zero]]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_apply, ← sum_block (P := P) _ fun k hk => by rw [z1 _ _ i.2 hk, zero_mul]]
    rfl
  have h3 : (blk H' P)⁻¹ = blk O P * (blk H P)⁻¹ * (blk O P).transpose := by
    rw [h1, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv hb, ← Matrix.mul_assoc]
    congr 2
    exact Matrix.inv_eq_left_inv hb'
  have h4 : ∀ (M : Matrix {i // P i} {i // P i} ℝ) i j, (O * extP P M * O.transpose) i j =
      ∑ l : {l // P l}, (∑ k : {k // P k}, O i k.1 * M k l) * O j l.1 := fun M i j => by
    rw [Matrix.mul_apply, ← sum_block (P := P) _ fun l hl => by
      rw [Matrix.mul_apply, Finset.sum_eq_zero fun k _ => ?_, zero_mul]
      show _ * extP P M k l = 0
      unfold extP
      rw [dif_neg fun h => hl h.2, mul_zero]]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_apply, ← sum_block (P := P) _ fun k hk => by unfold extP; rw [dif_neg fun h => hk h.1, mul_zero]]
    refine congrArg (· * _) (Finset.sum_congr rfl fun k _ => ?_)
    unfold extP
    rw [dif_pos ⟨k.2, l.2⟩]
  ext i j
  rw [h4]
  by_cases hi : P i
  · by_cases hj : P j
    · unfold extP
      rw [dif_pos ⟨hi, hj⟩, h3, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.mul_apply]; rfl
    · unfold extP
      rw [dif_neg fun h => hj h.2]
      exact (Finset.sum_eq_zero fun l _ => by rw [z2 _ _ hj l.2, mul_zero]).symm
  · unfold extP
    rw [dif_neg fun h => hi h.1]
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    rw [Finset.sum_eq_zero fun k _ => by rw [z2 _ _ hi k.2, zero_mul], zero_mul]

end Block

/-! ## The algebra of the gauge matrices -/

section Algebra

variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T] [DecidableEq I] [DecidableEq J] [DecidableEq T] {O : Matrix I I ℝ} {q : Matrix J J ℝ} {P : Matrix T T ℝ}
  {k k' : Matrix T I ℝ} {D D' : Matrix I J ℝ} {n n' : Matrix J T ℝ}

theorem alg_inv (hO : O.transpose * O = 1) (hq : q.transpose * q = 1) (hk : k' = P * k * O.transpose)
    (hD : D' = O * D * q.transpose) (h1 : n' * (k' * D') = 1) (h2 : k * D * n = 1) :
    n' * k' = q * (n * k) * O.transpose := by
  have h3 : n' * P * (k * D) * q.transpose = 1 := by
    rw [← h1, hk, hD]
    have e : n' * (P * k * O.transpose * (O * D * q.transpose)) =
        n' * P * k * (O.transpose * O) * D * q.transpose := by simp only [Matrix.mul_assoc]
    rw [e, hO, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have h4 : n' * P = q * n := by
    calc _ = n' * P * (k * D * n) := by rw [h2, Matrix.mul_one]
      _ = n' * P * (k * D) * (q.transpose * q) * n := by rw [hq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = n' * P * (k * D) * q.transpose * (q * n) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h3, Matrix.one_mul]
  rw [hk, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h4]
  simp only [Matrix.mul_assoc]

theorem alg_proj {m m' : Matrix J I ℝ} (hO : O.transpose * O = 1) (hq : q.transpose * q = 1)
    (hm : m' = q * m * O.transpose) (hD : D' = O * D * q.transpose) :
    1 - D' * m' = O * (1 - D * m) * O.transpose := by
  have e : O * D * q.transpose * (q * m * O.transpose) = O * D * (q.transpose * q) * m * O.transpose := by
    simp only [Matrix.mul_assoc]
  rw [hm, hD, e, hq, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, mul_eq_one_comm.1 hO]
  simp only [Matrix.mul_assoc]

theorem alg_det {m m' : Matrix J I ℝ} (hO : O.transpose * O = 1) (hq : q.transpose * q = 1)
    (hm : m' = q * m * O.transpose) (hD : D' = O * D * q.transpose) : (m' * D').det = (m * D).det := by
  have e : q * m * O.transpose * (O * D * q.transpose) = q * (m * (O.transpose * O) * D) * q.transpose := by
    simp only [Matrix.mul_assoc]
  rw [hm, hD, e, hO, Matrix.mul_one, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    mul_eq_one_comm.1 hq, Matrix.det_one, one_mul]

theorem alg_line {p p' t t' : Matrix I I ℝ} (hO : O.transpose * O = 1) (hp : p' = O * p * O.transpose)
    (ht : t' = O * t * O.transpose) : p' * t' * p'.transpose = O * (p * t * p.transpose) * O.transpose := by
  have e : O * p * O.transpose * (O * t * O.transpose) * (O * p * O.transpose).transpose =
      O * p * (O.transpose * O) * t * (O.transpose * O) * p.transpose * O.transpose := by
    simp only [Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hp, ht, e, hO, Matrix.mul_one, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

end Algebra

/-! ## Symmetries -/

/-- A symmetry of the labels of a torus. -/
structure LSym (b : ℕ) (L : ℕ+) (N : ℕ) where
  /-- The matrix on the field labels. -/
  O : Matrix (FLabT L N) (FLabT L N) ℝ
  /-- The matrix on the gauge labels. -/
  Q : Matrix (GLabT L N) (GLabT L N) ℝ
  /-- The map of the fields. -/
  σ : Field (Torus L) (Lie N) →L[ℝ] Field (Torus L) (Lie N)
  hO : O.transpose * O = 1
  hQ : Q.transpose * Q = 1
  tree : ∀ i j, O i j ≠ 0 → (¬ inTreeT b i.1 ↔ ¬ inTreeT b j.1)
  coarse : ∀ φ ψ, Q φ ψ ≠ 0 → (¬ InCoarseT b φ.1 ↔ ¬ InCoarseT b ψ.1)
  hσ : ∀ i : FLabT L N, σ (atLink i.1 (lieBasis N i.2)) = ∑ j, O i j • atLink j.1 (lieBasis N j.2)

/-- The gauge kernels at `U'` and at `U` are related by the symmetry. -/
structure GCov {b : ℕ} (S : LSym b L N) (tg : GaugeTarget (Torus L) N TT) (G : GaugeKernels (Torus L) N TT)
    (U U' : Field (Torus L) (SU N)) : Prop where
  D : ∀ᶠ A in 𝓝 0, ∀ i φ, gaugeDKer U' A i φ = ∑ ψ, (∑ j, S.O i j * gaugeDKer U (S.σ A) j ψ) * S.Q φ ψ
  k : ∃ P : TT → TT → ℝ, ∀ τ, tg.comp τ → ∀ i, G.k U' τ i = ∑' τ', if tg.comp τ' then
    P τ τ' * ∑ j, S.O i j * G.k U τ' j else 0

theorem LSym.q_orth {b : ℕ} (S : LSym b L N) : (blk S.Q fun φ => ¬ InCoarseT b φ.1).transpose *
    (blk S.Q fun φ => ¬ InCoarseT b φ.1) = (1 : Matrix (Lib.Laplace.IntLab b L N) (Lib.Laplace.IntLab b L N) ℝ) := blk_orth S.hQ S.coarse

section Gauge

variable (tg : GaugeTarget (Torus L) N TT) (G : GaugeKernels (Torus L) N TT) (b : ℕ) (U : Field (Torus L) (SU N))

/-- `𝔨_U` on the components. -/
def mK : Matrix {τ // tg.comp τ} (FLabT L N) ℝ := fun τ i => G.k U τ.1 i

/-- `Π_𝔨` as a matrix. -/
def mPi : Matrix (FLabT L N) (FLabT L N) ℝ := fun i j => gaugeProjT tg G b U i j

theorem mM_mul (A : Field (Torus L) (Lie N)) : mM tg G b U A = mK tg G U * Lib.Laplace.dMat b U A := by
  ext τ φ; rw [Matrix.mul_apply]; rfl

theorem proj_mul [Fintype {τ // tg.comp τ}] :
    mPi tg G b U = 1 - Lib.Laplace.dMat b U 0 * (mI tg G b U * mK tg G U) := by
  ext i j
  refine Eq.trans ?_ (Matrix.sub_apply _ _ i j).symm
  rw [Matrix.one_apply, Matrix.mul_apply]
  unfold mPi gaugeProjT
  congr 1
  rw [← sum_IG (b := b) _ fun φ hφ => if_pos hφ]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [if_neg φ.2]
  refine congrArg (gaugeDKer U 0 i φ.1 * ·) ?_
  unfold gaugeNT
  rw [if_neg φ.2, Matrix.mul_apply]
  exact tsum_comp_sub (P := tg.comp) fun τ => G.inv U φ.1 τ * G.k U τ j

end Gauge

section Cov

variable {b : ℕ} {S : LSym b L N} {tg : GaugeTarget (Torus L) N TT} {G : GaugeKernels (Torus L) N TT}
  {U U' : Field (Torus L) (SU N)}

theorem GCov.mD_eq (h : GCov S tg G U U') : ∀ᶠ A in 𝓝 (0 : Field (Torus L) (Lie N)),
    Lib.Laplace.dMat b U' A = S.O * Lib.Laplace.dMat b U (S.σ A) * (blk S.Q fun φ => ¬ InCoarseT b φ.1).transpose := by
  filter_upwards [h.D] with A hA
  ext i φ
  refine (hA i φ.1).trans ?_
  rw [Matrix.mul_apply, ← sum_IG (b := b) _ fun ψ hψ => by
    have : S.Q φ.1 ψ = 0 := by by_contra h'; exact (S.coarse _ _ h').1 φ.2 hψ
    rw [this, mul_zero]]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [Matrix.mul_apply]; rfl

variable [Fintype {τ // tg.comp τ}] {δ c : ℝ} {C : ℕ → ℝ}

theorem GCov.mK_eq (h : GCov S tg G U U') : ∃ P : Matrix {τ // tg.comp τ} {τ // tg.comp τ} ℝ,
    mK tg G U' = P * mK tg G U * S.O.transpose := by
  obtain ⟨P, hP⟩ := h.k
  refine ⟨fun τ τ' => P τ.1 τ'.1, ?_⟩
  ext τ i
  refine (hP τ.1 τ.2 i).trans ?_
  rw [tsum_comp_sub (P := tg.comp) fun τ' => P τ.1 τ' * ∑ j, S.O i j * G.k U τ' j, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun τ' _ => congrArg (P τ.1 τ'.1 * ·) ?_
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

variable (hG : IsGaugeCondOn (InCoarseT b (L := L)) tg δ c C G) (hU : ∀ p, absSU (hol U p) ≤ δ)
  (hU' : ∀ p, absSU (hol U' p) ≤ δ)
include hG hU hU'

/-- `𝒩' = Q𝒩Oᵀ`. -/
theorem GCov.mN_eq (h : GCov S tg G U U') : mI tg G b U' * mK tg G U' =
    blk S.Q (fun φ => ¬ InCoarseT b φ.1) * (mI tg G b U * mK tg G U) * S.O.transpose := by
  obtain ⟨P, hP⟩ := h.mK_eq
  have hD := h.mD_eq.self_of_nhds
  rw [map_zero] at hD
  have h1 := mI_mM hG hU'
  have h2 := mM_mI hG hU
  rw [mM_mul] at h1 h2
  have hq := S.q_orth
  generalize blk S.Q (fun φ => ¬ InCoarseT b φ.1) = q at hq hD ⊢
  generalize mI tg G b U' = n' at h1 ⊢
  generalize mI tg G b U = n at h2 ⊢
  generalize mK tg G U' = k' at hP h1 ⊢
  generalize mK tg G U = k at hP h2 ⊢
  generalize Lib.Laplace.dMat b U' 0 = D' at hD h1
  generalize Lib.Laplace.dMat b U 0 = D at hD h2
  have hO := S.hO
  generalize S.O = O at hO hP hD ⊢
  exact alg_inv hO hq hP hD h1 h2

/-- **`Π_𝔨' = OΠ_𝔨Oᵀ`.** -/
theorem GCov.proj (h : GCov S tg G U U') : mPi tg G b U' =
    S.O * mPi tg G b U * S.O.transpose := by
  have hD := h.mD_eq.self_of_nhds
  rw [map_zero] at hD
  rw [proj_mul, proj_mul]
  exact alg_proj S.hO S.q_orth (h.mN_eq hG hU hU') hD

/-- **`det R'(A) = det R(σA)`.** -/
theorem GCov.det (h : GCov S tg G U U') : ∀ᶠ A in 𝓝 (0 : Field (Torus L) (Lie N)),
    (mR tg G b U' A).det = (mR tg G b U (S.σ A)).det := by
  filter_upwards [h.mD_eq] with A hA
  have e : ∀ W B, mR tg G b W B = mI tg G b W * mK tg G W * Lib.Laplace.dMat b W B := fun W B => by
    rw [mR_eq, mM_mul, Matrix.mul_assoc]
  rw [e, e]
  exact alg_det S.hO S.q_orth (h.mN_eq hG hU hU') hA

end Cov

end YMFlow.M3.Proofs.FieldEnergyS
