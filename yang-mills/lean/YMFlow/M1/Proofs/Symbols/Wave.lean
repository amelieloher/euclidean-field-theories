module

public import YMFlow.M1.Proofs.Symbols.Dirichlet
public import YMFlow.M1.Statements.Kernels
import YMFlow.Lib.Haar.Haar01
import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.Torus.Torus01

/-!
# (e.tj): `T^j` on plane waves
-/

public section

namespace YMFlow.M1.Symbols

open YMFlow Matrix

theorem ewave_finset_sum {ι : Type} (k : Dir → ℝ) (s : Finset ι) (c : ι → Pt ℤ) :
    ewave k (∑ l ∈ s, c l) = ∏ l ∈ s, ewave k (c l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Lib.OneStep.ewave_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ewave_add, ih]

theorem ewave_coarseZ (b : ℕ) (k : Dir → ℝ) (y : Pt ℤ) :
    ewave k (coarseZ b y) = ewave ((b : ℝ) • k) y := by
  have h : kdot k (coarseZ b y) = kdot ((b : ℝ) • k) y := by
    unfold kdot coarseZ
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  unfold ewave
  rw [h]

theorem ewave_nsmul_unit (k : Dir → ℝ) (n : ℕ) (i : Dir) :
    ewave k ((n : ℤ) • unit i) = Complex.exp (Complex.I * (n : ℂ) * (k i : ℂ)) := by
  rw [Lib.Haar.ewave_eq_prod, Finset.prod_eq_single i]
  · simp [unit]
  · intro a _ ha
    simp [unit, ha]
  · simp

theorem ewave_cube (b : ℕ) (k : Dir → ℝ) :
    ∑ c ∈ centredCube b, ewave k c = ∏ α : Dir,
      ∑ m ∈ Finset.Icc (-(((b : ℤ) - 1) / 2)) (((b : ℤ) - 1) / 2),
        Complex.exp (Complex.I * (m : ℂ) * (k α : ℂ)) := by
  rw [Finset.prod_univ_sum (fun _ : Dir => Finset.Icc (-(((b : ℤ) - 1) / 2)) (((b : ℤ) - 1) / 2))
    (fun α (m : ℤ) => Complex.exp (Complex.I * (m : ℂ) * (k α : ℂ)))]
  unfold centredCube
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Lib.Haar.ewave_eq_prod]

theorem hasSum_ite_eq' {ι : Type} [DecidableEq ι] (g : ι) (a : ι → ℂ) :
    HasSum (fun e => if g = e then a e else 0) (a g) := by
  have := hasSum_single (f := fun e => if g = e then a e else 0) g
    (fun e he => by simp [Ne.symm he])
  simpa using this

theorem Tker_hasSum {b : ℕ} (hb : Odd b) (r : ℕ) (k : Dir → ℝ) (v : Dir → ℂ) (f : Link ℤ) :
    HasSum (fun e : Link ℤ => (Tker b r f e : ℂ) * (ewave k e.1 * v e.2))
      (ewave ((b : ℝ) • k) f.1 *
        ((∏ α, dirichletAvg b (k α : ℂ) ^ r) * Lib.Torus.pathSum b (k f.2 : ℂ) * v f.2)) := by
  have hbpos : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hb.pos.ne'
  set W : Link ℤ → ℂ := fun e => ewave k e.1 * v e.2 with hW
  have h := hasSum_sum (s := Fintype.piFinset (fun _ : Fin r => centredCube b)) fun c _ =>
    hasSum_sum (s := Finset.range b) fun n _ => hasSum_ite_eq' (Lib.OneStep.tpt b r f c n) W
  have h' := h.mul_left ((((centredCube b).card : ℝ)⁻¹ ^ r : ℝ) : ℂ)
  have h1 : HasSum (fun e : Link ℤ => (Tker b r f e : ℂ) * W e)
      (((((centredCube b).card : ℝ)⁻¹ ^ r : ℝ) : ℂ) *
        ∑ c ∈ Fintype.piFinset (fun _ : Fin r => centredCube b), ∑ n ∈ Finset.range b,
          W (Lib.OneStep.tpt b r f c n)) := by
    refine h'.congr_fun fun e => ?_
    rw [Lib.Misc.Tker_apply]
    push_cast
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  convert h1 using 1
  -- the value
  have hterm : ∀ (c : Fin r → Pt ℤ) (n : ℕ), W (Lib.OneStep.tpt b r f c n) =
      ewave ((b : ℝ) • k) f.1 * v f.2 * (∏ l, ewave k (c l)) *
        Complex.exp (Complex.I * (n : ℂ) * (k f.2 : ℂ)) := by
    intro c n
    simp only [hW, Lib.OneStep.tpt]
    rw [ewave_add, ewave_add, ewave_finset_sum, ewave_coarseZ, ewave_nsmul_unit]
    ring
  have hprod : ∑ c ∈ Fintype.piFinset (fun _ : Fin r => centredCube b), ∏ l, ewave k (c l) =
      (∑ c ∈ centredCube b, ewave k c) ^ r := by
    rw [← Finset.prod_univ_sum (fun _ : Fin r => centredCube b) (fun _ c => ewave k c)]
    simp
  have hS : ∑ c ∈ Fintype.piFinset (fun _ : Fin r => centredCube b), ∑ n ∈ Finset.range b,
      W (Lib.OneStep.tpt b r f c n) = ewave ((b : ℝ) • k) f.1 * v f.2 * (∑ c ∈ centredCube b, ewave k c) ^ r *
        Lib.Torus.pathSum b (k f.2 : ℂ) := by
    simp only [hterm]
    calc _ = ∑ c ∈ Fintype.piFinset (fun _ : Fin r => centredCube b),
          (ewave ((b : ℝ) • k) f.1 * v f.2 * ∏ l, ewave k (c l)) *
            ∑ n ∈ Finset.range b, Complex.exp (Complex.I * (n : ℂ) * (k f.2 : ℂ)) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]
      _ = (∑ c ∈ Fintype.piFinset (fun _ : Fin r => centredCube b),
          ewave ((b : ℝ) • k) f.1 * v f.2 * ∏ l, ewave k (c l)) *
            ∑ n ∈ Finset.range b, Complex.exp (Complex.I * (n : ℂ) * (k f.2 : ℂ)) := by
          rw [Finset.sum_mul]
      _ = _ := by
          rw [← Finset.mul_sum, hprod]
          rfl
  rw [hS, ewave_cube]
  have hD : ∀ α : Dir, ∑ m ∈ Finset.Icc (-(((b : ℤ) - 1) / 2)) (((b : ℤ) - 1) / 2),
      Complex.exp (Complex.I * (m : ℂ) * (k α : ℂ)) = (b : ℂ) * dirichletAvg b (k α : ℂ) := by
    intro α
    unfold dirichletAvg
    rw [← mul_assoc, mul_inv_cancel₀ hbpos, one_mul]
  simp only [hD]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Lib.OneStep.card_centredCube hb]
  have e1 : ((((b ^ 4 : ℕ) : ℝ)⁻¹ ^ r : ℝ) : ℂ) = (((b : ℂ) ^ 4)⁻¹) ^ r := by
    push_cast; rfl
  have hc4 : Fintype.card Dir = 4 := by simp
  rw [e1, hc4]
  have hu : (((b : ℂ) ^ 4)⁻¹) ^ r * ((b : ℂ) ^ 4) ^ r = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (pow_ne_zero _ hbpos), one_pow]
  rw [mul_pow, Finset.prod_pow]
  linear_combination (-(ewave ((b : ℝ) • k) f.1 * v f.2 * (∏ x, dirichletAvg b (k x : ℂ)) ^ r *
    Lib.Torus.pathSum b (k f.2 : ℂ))) * hu

/-- The support of the row of `T` at `f`. -/
noncomputable def tsupp (b r : ℕ) (f : Link ℤ) : Finset (Link ℤ) :=
  ((Fintype.piFinset (fun _ : Fin r => centredCube b)) ×ˢ Finset.range b).image
    fun p => Lib.OneStep.tpt b r f p.1 p.2

theorem Tker_eq_zero (b r : ℕ) (f g : Link ℤ) (hg : g ∉ tsupp b r f) : Tker b r f g = 0 := by
  rw [Lib.Misc.Tker_apply]
  have : ∀ c ∈ Fintype.piFinset (fun _ : Fin r => centredCube b),
      ∑ n ∈ Finset.range b, (if Lib.OneStep.tpt b r f c n = g then (1 : ℝ) else 0) = 0 := by
    intro c hc
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [if_neg]
    intro h
    exact hg (Finset.mem_image.2 ⟨(c, n), Finset.mem_product.2 ⟨hc, hn⟩, h⟩)
  rw [Finset.sum_eq_zero this, mul_zero]

theorem That_diag (b r j : ℕ) (k : Dir → ℂ) (i : Dir) :
    That b r j k i i = whatJ b r j k * Lib.Torus.pathSum (b ^ j) (k i) := by
  simp [That, Lib.Torus.pathSum]

theorem That_mulVec (b r j : ℕ) (k : Dir → ℂ) (v : Dir → ℂ) (i : Dir) :
    (That b r j k *ᵥ v) i = whatJ b r j k * Lib.Torus.pathSum (b ^ j) (k i) * v i := by
  unfold That
  rw [Matrix.mulVec_diagonal]
  rfl

theorem planeWave_aux {b : ℕ} (hb : Odd b) (r : ℕ) :
    ∀ (j : ℕ) (k : Dir → ℝ) (v : Dir → ℂ) (f : Link ℤ),
    HasSum (fun e : Link ℤ => (Tpow b r j f e : ℂ) * (ewave k e.1 * v e.2))
      (ewave (((b : ℝ) ^ j) • k) f.1 * (That b r j (realK k) *ᵥ v) f.2) := by
  intro j
  induction j with
  | zero =>
    intro k v f
    have h := hasSum_ite_eq' f (fun e : Link ℤ => ewave k e.1 * v e.2)
    simp only [Tpow, pow_zero, one_smul]
    rw [That_mulVec]
    have h1 : whatJ b r 0 (realK k) = 1 := by simp [whatJ, dirichletAvg_one]
    have h2 : Lib.Torus.pathSum (b ^ 0) (realK k f.2) = 1 := by simp [Lib.Torus.pathSum]
    rw [h1, h2, one_mul, one_mul]
    refine h.congr_fun fun e => ?_
    simp only [Kern.idK]
    split_ifs <;> simp_all
  | succ j ih =>
    intro k v f
    set L : ℝ := (b : ℝ) ^ j with hL
    set u : Dir → ℂ := That b r j (realK k) *ᵥ v with hu
    have hrow : ∀ e, (Tpow b r (j + 1) f e : ℂ) =
        ∑ g ∈ tsupp b r f, (Tker b r f g : ℂ) * (Tpow b r j g e : ℂ) := by
      intro e
      have : Tpow b r (j + 1) f e = ∑ g ∈ tsupp b r f, Tker b r f g * Tpow b r j g e := by
        show ∑' g, Tker b r f g * Tpow b r j g e = _
        exact tsum_eq_sum fun g hg => by rw [Tker_eq_zero b r f g hg, zero_mul]
      rw [this]
      push_cast
      rfl
    have h1 : HasSum (fun e : Link ℤ => (Tpow b r (j + 1) f e : ℂ) * (ewave k e.1 * v e.2))
        (∑ g ∈ tsupp b r f, (Tker b r f g : ℂ) * (ewave (L • k) g.1 * u g.2)) := by
      have := hasSum_sum (s := tsupp b r f) fun g _ => (ih k v g).mul_left (Tker b r f g : ℂ)
      refine this.congr_fun fun e => ?_
      rw [hrow e, Finset.sum_mul]
      exact Finset.sum_congr rfl fun g _ => by ring
    have h2 := Tker_hasSum hb r (L • k) u f
    have h3 : HasSum (fun g : Link ℤ => (Tker b r f g : ℂ) * (ewave (L • k) g.1 * u g.2))
        (∑ g ∈ tsupp b r f, (Tker b r f g : ℂ) * (ewave (L • k) g.1 * u g.2)) :=
      hasSum_sum_of_ne_finset_zero fun g hg => by rw [Tker_eq_zero b r f g hg]; simp
    rw [← h2.unique h3] at h1
    convert h1 using 1
    have hbL : Odd (b ^ j) := hb.pow
    have hsm : (b : ℝ) • (L • k) = ((b : ℝ) ^ (j + 1)) • k := by
      rw [smul_smul, hL, pow_succ']
    rw [hsm, That_mulVec]
    congr 1
    have hw : whatJ b r (j + 1) (realK k) =
        (∏ α, dirichletAvg b ((L • k) α : ℂ) ^ r) * whatJ b r j (realK k) := by
      unfold whatJ
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun α _ => ?_
      rw [← mul_pow, pow_succ', Lib.Torus.dirichletAvg_mul_Symbols hb hbL]
      congr 2
      simp [realK, hL]
    have hp : Lib.Torus.pathSum (b ^ (j + 1)) (realK k f.2) =
        Lib.Torus.pathSum b ((L • k) f.2 : ℂ) * Lib.Torus.pathSum (b ^ j) (realK k f.2) := by
      rw [pow_succ', Lib.Torus.pathSum_mul]
      congr 2
      simp [realK, hL]
    rw [hw, hp, hu, That_mulVec]
    ring

end YMFlow.M1.Symbols
