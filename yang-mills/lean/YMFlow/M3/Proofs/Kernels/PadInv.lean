module

public import YMFlow.M3.Proofs.Kernels.PadSite
public import YMFlow.M3.Proofs.Kernels.QPer
public import YMFlow.M3.Proofs.Kernels.ExtD

/-!
# l.kernels, helper: the inverse symbols and their invariances

`gF` is the right inverse of `q = symF p` for the star product (helper Star). Quasi-periodicity, evenness and the
commutation with constant matrices pass from `q` to `gF` through the formulas; the symmetry `ĝᵀ = ĝ` follows since
the transposition reverses the star product and the right inverse is a left inverse.
-/

@[expose] public section

noncomputable section

open Set Complex

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

section Gen

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The inverse symbols of the orders `0, 1, 2`. -/
def gF (Am : Matrix ι ι ℂ) (q : ℕ → (Dir → ℝ) → Matrix ι ι ℂ) : ℕ → (Dir → ℝ) → Matrix ι ι ℂ
  | 0 => g0 (q 0)
  | 1 => g1 Am (q 0) (q 1)
  | 2 => g2 Am (q 0) (q 1) (q 2)
  | _ => fun _ => 0

variable {Am : Matrix ι ι ℂ} {q : ℕ → (Dir → ℝ) → Matrix ι ι ℂ}

lemma isSy_gF (h : SymData (q 0) (q 1) (q 2)) {n : ℕ} (hn : n ≤ 2) : IsSy (-2 - 2 * n) (gF Am q n) := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
  · exact h.2.2.2.2.cast (by norm_num)
  · exact h.isSy_g1.cast (by norm_num)
  · exact h.isSy_g2.cast (by norm_num)

lemma sm_gF (h : SymData (q 0) (q 1) (q 2)) (n : ℕ) : Sm (gF Am q n) := by
  rcases (by omega : n ≤ 2 ∨ 3 ≤ n) with hn | hn
  · exact (isSy_gF h hn).1
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact sm_const 0

/-- `q ⋆ ĝ = 1`. -/
lemma stp_gF (h : SymData (q 0) (q 1) (q 2)) (n : ℕ) : EqOn (stp Am q (gF Am q) n) (one3 n) Om := by
  intro k hk
  have hu := h.2.2.2.1 k hk
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | rfl | hn
  · have e : stp Am q (gF Am q) 0 k = q 0 k * Ring.inverse (q 0 k) := rfl
    rw [e, Ring.mul_inverse_cancel _ hu]
    simp [one3]
  · have e : stp Am q (gF Am q) 1 k = q 0 k * g1 Am (q 0) (q 1) k + q 1 k * g0 (q 0) k + M1 Am (q 0) (g0 (q 0)) k := rfl
    rw [e, star_one hu]
    simp [one3]
  · have e : stp Am q (gF Am q) 2 k = q 0 k * g2 Am (q 0) (q 1) (q 2) k + q 1 k * g1 Am (q 0) (q 1) k +
      q 2 k * g0 (q 0) k + M1 Am (q 0) (g1 Am (q 0) (q 1)) k + M1 Am (q 1) (g0 (q 0)) k +
      M2 Am (q 0) (g0 (q 0)) k := rfl
    rw [e, add_right_comm _ (M1 Am (q 0) (g1 Am (q 0) (q 1)) k), star_two hu]
    simp [one3]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [stp, one3]

/-! ## Evenness -/

lemma fderiv_neg_arg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : (Dir → ℝ) → F) (k v : Dir → ℝ) :
    fderiv ℝ (fun k => f (-k)) k v = -fderiv ℝ f (-k) v := by
  have : (fun k => f (-k)) = f ∘ (ContinuousLinearEquiv.neg ℝ : (Dir → ℝ) ≃L[ℝ] (Dir → ℝ)) := rfl
  rw [this, ContinuousLinearEquiv.comp_right_fderiv]
  simp

/-- Even matrix functions. -/
def EvM (σ : (Dir → ℝ) → Matrix ι ι ℂ) : Prop := ∀ k, σ (-k) = σ k

lemma pdM_neg_arg (σ : (Dir → ℝ) → Matrix ι ι ℂ) (b : Dir) (k : Dir → ℝ) :
    pdM b (fun k => σ (-k)) k = -pdM b σ (-k) := fderiv_neg_arg σ k _

lemma EvM.pdM {σ : (Dir → ℝ) → Matrix ι ι ℂ} (h : EvM σ) (b : Dir) (k : Dir → ℝ) : pdM b σ (-k) = -pdM b σ k := by
  have := pdM_neg_arg σ b k
  rw [show (fun k => σ (-k)) = σ from funext h] at this
  rw [this, neg_neg]

lemma EvM.pdM2 {σ : (Dir → ℝ) → Matrix ι ι ℂ} (h : EvM σ) (b c : Dir) : EvM (Kernels.pdM c (Kernels.pdM b σ)) := by
  intro k
  have h1 := pdM_neg_arg (Kernels.pdM b σ) c k
  rw [show (fun k => Kernels.pdM b σ (-k)) = fun k => (-1 : Matrix ι ι ℂ) * Kernels.pdM b σ k from
    funext fun k => by rw [h.pdM b k]; simp] at h1
  have h2 : Kernels.pdM c (fun k => (-1 : Matrix ι ι ℂ) * Kernels.pdM b σ k) k = -Kernels.pdM c (Kernels.pdM b σ) k := by
    have e : (fun k => (-1 : Matrix ι ι ℂ) * Kernels.pdM b σ k) = fun k => -Kernels.pdM b σ k := by
      funext k; rw [neg_mul, one_mul]
    rw [e]
    exact congrArg (fun L => L (Pi.single c 1)) (fderiv_fun_neg (𝕜 := ℝ) (f := Kernels.pdM b σ) (x := k))
  rw [h2] at h1
  exact (neg_injective h1).symm

lemma EvM.M1 {σ τ : (Dir → ℝ) → Matrix ι ι ℂ} (hσ : EvM σ) (hτ : EvM τ) : EvM (M1 Am σ τ) := fun k => by
  simp only [Kernels.M1, hσ.pdM, hτ.pdM, neg_mul_neg]

lemma EvM.M2 {σ τ : (Dir → ℝ) → Matrix ι ι ℂ} (hσ : EvM σ) (hτ : EvM τ) : EvM (M2 Am σ τ) := fun k => by
  simp only [Kernels.M2, hσ.pdM2 _ _ k, hτ.pdM2 _ _ k]

lemma evM_gF (h : ∀ n, EvM (q n)) (n : ℕ) : EvM (gF Am q n) := by
  have e0 : EvM (g0 (q 0)) := fun k => by simp only [g0, h 0 k]
  have e1 : EvM (g1 Am (q 0) (q 1)) := fun k => by simp only [g1, e0 k, h 1 k, ((h 0).M1 e0) k]
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | rfl | hn
  · exact e0
  · exact e1
  · exact fun k => by
      simp only [gF, g2, e0 k, e1 k, h 1 k, h 2 k, ((h 1).M1 e0) k, ((h 0).M1 e1) k, ((h 0).M2 e0) k]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact fun _ => rfl

/-! ## Commutation with constant matrices -/

variable {M : Matrix ι ι ℂ}

lemma comM_congr_on {σ : (Dir → ℝ) → Matrix ι ι ℂ} (h : ∀ k ∈ Om, Commute M (σ k)) (sσ : Sm σ) {k : Dir → ℝ}
    (hk : k ∈ Om) (b : Dir) : Commute M (pdM b σ k) := by
  have hd := sσ.dAt hk
  have h1 := pdM_cmul_at hd M b
  have h2 : pdM b (fun k => σ k * M) k = pdM b σ k * M := by
    have := pdM_mul_at (J := fun _ => M) hd (differentiableAt_const M) b
    rw [this, pdM_const, mul_zero, add_zero]
  have h3 : EqOn (fun k => M * σ k) (fun k => σ k * M) Om := fun k hk => h k hk
  rw [pdM_congr h3 b hk, h2] at h1
  exact h1.symm

/-- On `Om`: closure of the commutation. -/
def ComO (M : Matrix ι ι ℂ) (σ : (Dir → ℝ) → Matrix ι ι ℂ) : Prop := ∀ k ∈ Om, Commute M (σ k)

lemma ComO.pdM {σ : (Dir → ℝ) → Matrix ι ι ℂ} (h : ComO M σ) (sσ : Sm σ) (b : Dir) : ComO M (pdM b σ) :=
  fun _ hk => comM_congr_on h sσ hk b

lemma ComO.M1 (hA : Commute M Am) {σ τ : (Dir → ℝ) → Matrix ι ι ℂ} (hσ : ComO M σ) (hτ : ComO M τ) (sσ : Sm σ)
    (sτ : Sm τ) : ComO M (M1 Am σ τ) := fun k hk =>
  (hA.smul_right _).mul_right (((hσ.pdM sσ 0 k hk).mul_right (hτ.pdM sτ 1 k hk)).sub_right
    ((hσ.pdM sσ 1 k hk).mul_right (hτ.pdM sτ 0 k hk)))

lemma ComO.M2 (hA : Commute M Am) {σ τ : (Dir → ℝ) → Matrix ι ι ℂ} (hσ : ComO M σ) (hτ : ComO M τ) (sσ : Sm σ)
    (sτ : Sm τ) : ComO M (M2 Am σ τ) := fun k hk => by
  have a := fun b c => (hσ.pdM sσ b).pdM (sσ.pdM b) c k hk
  have e := fun b c => (hτ.pdM sτ b).pdM (sτ.pdM b) c k hk
  exact ((hA.mul_right hA).smul_right _).mul_right ((((a 0 0).mul_right (e 1 1)).add_right
    ((a 1 1).mul_right (e 0 0))).sub_right (((a 1 0).mul_right (e 1 0)).smul_right _))

lemma commute_inverse {x : Matrix ι ι ℂ} (h : Commute M x) (hu : IsUnit x) : Commute M (Ring.inverse x) := by
  obtain ⟨u, rfl⟩ := hu
  rw [Ring.inverse_unit]
  exact h.units_inv_right

lemma comO_gF (hA : Commute M Am) (hd : SymData (q 0) (q 1) (q 2)) (h : ∀ n, ComO M (q n)) (n : ℕ) :
    ComO M (gF Am q n) := by
  have e0 : ComO M (g0 (q 0)) := fun k hk => commute_inverse (h 0 k hk) (hd.2.2.2.1 k hk)
  have s0 : Sm (g0 (q 0)) := sm_gF (Am := Am) hd 0
  have s1 : Sm (g1 Am (q 0) (q 1)) := sm_gF (Am := Am) hd 1
  have q0 : Sm (q 0) := hd.1.1
  have q1 : Sm (q 1) := hd.2.1.1
  have e1 : ComO M (g1 Am (q 0) (q 1)) := fun k hk =>
    ((e0 k hk).mul_right (((h 1 k hk).mul_right (e0 k hk)).add_right ((h 0).M1 hA e0 q0 s0 k hk))).neg_right
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | rfl | hn
  · exact e0
  · exact e1
  · exact fun k hk => ((e0 k hk).mul_right (((((((h 2 k hk).mul_right (e0 k hk)).add_right
      ((h 1 k hk).mul_right (e1 k hk))).add_right ((h 1).M1 hA e0 q1 s0 k hk)).add_right
        ((h 0).M1 hA e1 q0 s1 k hk)).add_right ((h 0).M2 hA e0 q0 s0 k hk)))).neg_right
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact fun _ _ => Commute.zero_right _

/-! ## Transposition -/

lemma pdM_transpose {σ : (Dir → ℝ) → Matrix ι ι ℂ} (hσ : Sm σ) (b : Dir) {k : Dir → ℝ} (hk : k ∈ Om) :
    pdM b (fun k => (σ k).transpose) k = (pdM b σ k).transpose := by
  refine Matrix.ext fun i j => ?_
  have hs : Sm fun k => (σ k).transpose := by
    have : (fun k => (σ k).transpose) = (LinearMap.toContinuousLinearMap
      ((Matrix.transposeLinearEquiv ι ι ℝ ℂ).toLinearMap) : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ) ∘ σ := rfl
    unfold Sm
    rw [this]
    exact (ContinuousLinearMap.contDiff _).comp_contDiffOn hσ
  rw [pdM_apply (hs.dAt hk), Matrix.transpose_apply, pdM_apply (hσ.dAt hk)]
  rfl

lemma pdM2_transpose {σ : (Dir → ℝ) → Matrix ι ι ℂ} (hσ : Sm σ) (b c : Dir) {k : Dir → ℝ} (hk : k ∈ Om) :
    pdM c (pdM b fun k => (σ k).transpose) k = (pdM c (pdM b σ) k).transpose := by
  have h : EqOn (pdM b fun k => (σ k).transpose) (fun k => (pdM b σ k).transpose) Om :=
    fun k hk => pdM_transpose hσ b hk
  rw [pdM_congr h c hk, pdM_transpose (hσ.pdM b) c hk]

/-- The transposition reverses the star product. -/
lemma stp_transpose (hAt : Am.transpose = -Am) {F J : ℕ → (Dir → ℝ) → Matrix ι ι ℂ} (hF : ∀ n, Sm (F n))
    (hJ : ∀ n, Sm (J n)) (cF : ∀ n, ComO Am (F n)) (cJ : ∀ n, ComO Am (J n)) (n : ℕ) :
    EqOn (fun k => (stp Am F J n k).transpose)
      (stp Am (fun n k => (J n k).transpose) (fun n k => (F n k).transpose) n) Om := by
  intro k hk
  have tc : ∀ {x : Matrix ι ι ℂ}, Commute Am x → Commute Am x.transpose := fun {x} h => by
    have := congrArg Matrix.transpose h.eq
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hAt] at this
    exact (neg_injective (by simpa using this.symm) : Am * x.transpose = x.transpose * Am)
  have m1 : ∀ a b, (M1 Am (F a) (J b) k).transpose =
      M1 Am (fun k => (J b k).transpose) (fun k => (F a k).transpose) k := fun a b => by
    simp only [M1, pdM_transpose (hF a) _ hk, pdM_transpose (hJ b) _ hk]
    rw [smul_mul_assoc, smul_mul_assoc, Matrix.transpose_smul, Matrix.transpose_mul, hAt, Matrix.transpose_sub,
      Matrix.transpose_mul, Matrix.transpose_mul]
    have c1 := fun b' c' => (tc ((cJ b).pdM (hJ b) b' k hk)).mul_right (tc ((cF a).pdM (hF a) c' k hk))
    rw [mul_neg, ← ((c1 1 0).sub_right (c1 0 1)).eq, ← mul_neg, neg_sub]
  have m2 : ∀ a b, (M2 Am (F a) (J b) k).transpose =
      M2 Am (fun k => (J b k).transpose) (fun k => (F a k).transpose) k := fun a b => by
    simp only [M2, pdM2_transpose (hF a) _ _ hk, pdM2_transpose (hJ b) _ _ hk]
    rw [smul_mul_assoc, smul_mul_assoc, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul, hAt,
      neg_mul_neg, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_mul]
    have c1 := fun b' c' b'' c'' => (tc (((cJ b).pdM (hJ b) b').pdM ((hJ b).pdM b') c' k hk)).mul_right
      (tc (((cF a).pdM (hF a) b'').pdM ((hF a).pdM b'') c'' k hk))
    have c2 := ((c1 1 1 0 0).add_right (c1 0 0 1 1)).sub_right ((c1 1 0 1 0).smul_right (2 : ℝ))
    rw [← (c2.mul_left c2).eq, add_comm ((pdM 1 (pdM 1 (J b)) k).transpose * _)]
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | rfl | hn
  · simp only [stp, Matrix.transpose_mul]
  · simp only [stp, Matrix.transpose_mul, Matrix.transpose_add, m1]
    abel
  · simp only [stp, Matrix.transpose_mul, Matrix.transpose_add, m1, m2]
    abel
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [stp]

/-- **`ĝ` is symmetric** if `q` is. -/
lemma gF_transpose (hAt : Am.transpose = -Am) (hd : SymData (q 0) (q 1) (q 2)) (hq : ∀ n, Sm (q n))
    (hc : ∀ n, ComO Am (q n)) (hs : ∀ n, EqOn (fun k => (q n k).transpose) (q n) Om) {n : ℕ} (hn : n ≤ 2)
    {k : Dir → ℝ} (hk : k ∈ Om) : (gF Am q n k).transpose = gF Am q n k := by
  have hg := fun n => sm_gF (Am := Am) hd n
  have cg := comO_gF (Commute.refl Am) hd hc
  have hl := stp_left_inv hq hg (fun a k hk => hc a k hk) hd.2.2.2.1 (stp_gF hd)
  have h2 : ∀ n ≤ 2, EqOn (stp Am q (fun n k => (gF Am q n k).transpose) n) (stp Am q (gF Am q) n) Om := by
    intro n hn k hk
    have e1 := stp_transpose hAt hg hq cg hc n hk
    have e2 := stp_congr (Am := Am) (F := fun n k => (q n k).transpose) (F' := q)
      (J := fun n k => (gF Am q n k).transpose) (J' := fun n k => (gF Am q n k).transpose) hs (fun _ _ _ => rfl) n hk
    rw [← e2, ← e1]
    simp only
    rw [hl n hn hk, stp_gF hd n hk]
    unfold one3
    split_ifs <;> simp
  exact stp_inj hd.2.2.2.1 h2 n hn hk

end Gen

end YMFlow.M3.Proofs.Kernels
