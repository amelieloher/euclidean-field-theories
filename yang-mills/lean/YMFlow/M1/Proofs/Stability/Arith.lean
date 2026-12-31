module

public import YMFlow.M1.Defs.Aliases
import YMFlow.Lib.OneStep.OneStep01
import YMFlow.Lib.Torus.Torus02

/-!
# Stability: the composition of the block averages at the level of symbols (arithmetic part)

`T̂_{j+1}(u) = T̂_1(b^j u) T̂_j(u)` and the bijection of the centred aliases `(z,z') ↦ z + b z'`.
-/

public section

namespace YMFlow.M1.Stability

open YMFlow Matrix

/-- The centred sum over `ℓ = 2s+1` points, as a sum over `Fin ℓ`. -/
theorem sum_Icc_eq_fin (s : ℕ) (g : ℤ → ℂ) :
    ∑ n ∈ Finset.Icc (-(s : ℤ)) s, g n = ∑ y : Fin (2 * s + 1), g ((y : ℕ) - (s : ℤ)) := by
  rw [← Finset.sum_range (fun y : ℕ => g ((y : ℤ) - s))]
  rw [Finset.range_eq_Ico]
  refine Finset.sum_nbij' (fun n => (n + s).toNat) (fun y => (y : ℤ) - s) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    simp only [Finset.mem_Ico]
    omega
  · intro y hy
    simp only [Finset.mem_Ico] at hy
    simp only [Finset.mem_Icc]
    omega
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    omega
  · intro y hy
    simp only [Finset.mem_Ico] at hy
    omega
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    congr 1
    omega

theorem dirichletAvg_odd (s : ℕ) (u : ℂ) :
    dirichletAvg (2 * s + 1) u = ((2 * s + 1 : ℕ) : ℂ)⁻¹ *
      ∑ y : Fin (2 * s + 1), Complex.exp (Complex.I * (((y : ℕ) - (s : ℤ) : ℤ) : ℂ) * u) := by
  unfold dirichletAvg
  have h1 : ((((2 * s + 1 : ℕ) : ℤ) - 1) / 2) = (s : ℤ) := by push_cast; omega
  rw [h1, sum_Icc_eq_fin s (fun n => Complex.exp (Complex.I * (n : ℂ) * u))]

theorem dirichletAvg_mul (ℓ ℓ' : ℕ) (hℓ : Odd ℓ) (hℓ' : Odd ℓ') (u : ℂ) :
    dirichletAvg (ℓ * ℓ') u = dirichletAvg ℓ' ((ℓ : ℂ) * u) * dirichletAvg ℓ u := by
  obtain ⟨s, rfl⟩ := hℓ
  obtain ⟨s', rfl⟩ := hℓ'
  have hS : (2 * s + 1) * (2 * s' + 1) = 2 * (s + (2 * s + 1) * s') + 1 := by ring
  rw [hS, dirichletAvg_odd, dirichletAvg_odd, dirichletAvg_odd, ← hS]
  have hsum : ∑ y : Fin ((2 * s + 1) * (2 * s' + 1)),
      Complex.exp (Complex.I * (((y : ℕ) - ((s + (2 * s + 1) * s' : ℕ) : ℤ) : ℤ) : ℂ) * u) =
      (∑ x : Fin (2 * s' + 1), Complex.exp (Complex.I * (((x : ℕ) - (s' : ℤ) : ℤ) : ℂ) *
          (((2 * s + 1 : ℕ) : ℂ) * u))) *
        ∑ y : Fin (2 * s + 1), Complex.exp (Complex.I * (((y : ℕ) - (s : ℤ) : ℤ) : ℂ) * u) := by
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    let e : Fin (2 * s' + 1) × Fin (2 * s + 1) ≃ Fin ((2 * s + 1) * (2 * s' + 1)) :=
      finProdFinEquiv.trans (finCongr (mul_comm _ _))
    refine (Fintype.sum_equiv e _ _ ?_).symm
    intro p
    have hp : ((e p : Fin _) : ℕ) = p.2 + (2 * s + 1) * p.1 := by
      simp [e, finProdFinEquiv]
    rw [← Complex.exp_add]
    congr 1
    rw [hp]
    push_cast
    ring
  rw [hsum, Nat.cast_mul, mul_inv]
  ring

theorem dirichletAvg_period (ℓ : ℕ) (m : ℤ) (u : ℂ) :
    dirichletAvg ℓ (u + 2 * Real.pi * m) = dirichletAvg ℓ u := by
  unfold dirichletAvg
  congr 1
  exact Finset.sum_congr rfl fun n _ => Lib.Torus.exp_int_period n m u

theorem That_period (b r j : ℕ) (u v : Dir → ℂ) (h : ∀ i, ∃ m : ℤ, v i = u i + 2 * Real.pi * m) :
    That b r j v = That b r j u := by
  have hw : whatJ b r j v = whatJ b r j u := by
    unfold whatJ
    refine Finset.prod_congr rfl fun α _ => ?_
    obtain ⟨m, hm⟩ := h α
    rw [hm, dirichletAvg_period]
  have hs : ∀ i, ∑ n ∈ Finset.range (b ^ j), Complex.exp (Complex.I * (n : ℂ) * v i) =
      ∑ n ∈ Finset.range (b ^ j), Complex.exp (Complex.I * (n : ℂ) * u i) := by
    intro i
    obtain ⟨m, hm⟩ := h i
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hm]
    exact_mod_cast Lib.Torus.exp_int_period (n : ℤ) m (u i)
  unfold That
  rw [hw]
  congr 1
  funext i
  rw [hs i]

theorem geom_mul (b j : ℕ) (w : ℂ) :
    ∑ n ∈ Finset.range (b ^ (j + 1)), Complex.exp (Complex.I * (n : ℂ) * w) =
      (∑ n ∈ Finset.range b, Complex.exp (Complex.I * (n : ℂ) * (((b ^ j : ℕ) : ℂ) * w))) *
        ∑ n ∈ Finset.range (b ^ j), Complex.exp (Complex.I * (n : ℂ) * w) := by
  rw [pow_succ', Finset.sum_range, Finset.sum_range, Finset.sum_range, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv finProdFinEquiv _ _ ?_).symm
  intro p
  have hp : ((finProdFinEquiv p : Fin _) : ℕ) = p.2 + b ^ j * p.1 := by
    simp [finProdFinEquiv]
  rw [← Complex.exp_add, hp]
  congr 1
  push_cast
  ring

theorem whatJ_succ (b r j : ℕ) (hb : Odd b) (u : Dir → ℂ) :
    whatJ b r (j + 1) u = whatJ b r 1 (fun i => ((b ^ j : ℕ) : ℂ) * u i) * whatJ b r j u := by
  unfold whatJ
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α _ => ?_
  rw [← mul_pow, pow_succ, dirichletAvg_mul _ _ (hb.pow) hb, pow_one]

theorem That_succ (b r j : ℕ) (hb : Odd b) (u : Dir → ℂ) :
    That b r (j + 1) u =
      That b r 1 (fun i => ((b ^ j : ℕ) : ℂ) * u i) * That b r j u := by
  unfold That
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  rw [whatJ_succ b r j hb, geom_mul, pow_one]
  ring

theorem mem_centredCube_iff (m : ℕ) (_hm : Odd m) (w : Pt ℤ) :
    w ∈ centredCube m ↔ ∀ i, -(((m : ℤ) - 1) / 2) ≤ w i ∧ w i ≤ ((m : ℤ) - 1) / 2 := by
  unfold centredCube
  simp [Fintype.mem_piFinset]

theorem sum_centredCube_succ {M : Type} [AddCommMonoid M] (b j : ℕ) (hb : Odd b) (F : Pt ℤ → M) :
    ∑ w ∈ centredCube (b ^ (j + 1)), F w =
      ∑ z ∈ centredCube b, ∑ z' ∈ centredCube (b ^ j), F (z + (b : ℤ) • z') := by
  rw [← Finset.sum_product']
  have hq : Odd (b ^ j) := hb.pow
  have hq' : Odd (b ^ (j + 1)) := hb.pow
  obtain ⟨s, hs⟩ := hb
  obtain ⟨S, hS⟩ := hq
  have hbS : b ^ (j + 1) = b * b ^ j := pow_succ' b j
  have hinj : Set.InjOn (fun p : Pt ℤ × Pt ℤ => p.1 + (b : ℤ) • p.2)
      ((centredCube b ×ˢ centredCube (b ^ j) : Finset (Pt ℤ × Pt ℤ)) : Set (Pt ℤ × Pt ℤ)) := by
    rintro ⟨z, z'⟩ hz ⟨w, w'⟩ hw hzw
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hz hw
    rw [mem_centredCube_iff _ ⟨s, hs⟩] at hz hw
    simp only [] at hzw
    have key : ∀ i, z i = w i ∧ z' i = w' i := by
      intro i
      have h1 := congrFun hzw i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
      have hz1 := hz.1 i
      have hw1 := hw.1 i
      have hb' : (b : ℤ) = 2 * s + 1 := by rw [hs]; push_cast; ring
      rw [hb'] at h1
      have hh : ((2 * s + 1 : ℕ) : ℤ) = 2 * s + 1 := by push_cast; ring
      have e1 : (((b : ℤ) - 1) / 2) = s := by omega
      rw [e1] at hz1 hw1
      have : z' i = w' i := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · nlinarith [hz1.1, hz1.2, hw1.1, hw1.2]
        · nlinarith [hz1.1, hz1.2, hw1.1, hw1.2]
      refine ⟨?_, this⟩
      rw [this] at h1
      linarith
    exact Prod.ext (funext fun i => (key i).1) (funext fun i => (key i).2)
  rw [← Finset.sum_image hinj]
  congr 1
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro w hw
    obtain ⟨⟨z, z'⟩, hz, rfl⟩ := Finset.mem_image.1 hw
    rw [Finset.mem_product, mem_centredCube_iff _ ⟨s, hs⟩, mem_centredCube_iff _ ⟨S, hS⟩] at hz
    rw [mem_centredCube_iff _ hq']
    intro i
    have h1 := hz.1 i
    have h2 := hz.2 i
    have e1 : (((b : ℤ) - 1) / 2) = s := by omega
    have e2 : ((((b ^ j : ℕ) : ℤ) - 1) / 2) = S := by omega
    have hbz : (b : ℤ) = 2 * s + 1 := by rw [hs]; push_cast; ring
    have hQz : ((b ^ j : ℕ) : ℤ) = 2 * S + 1 := by rw [hS]; push_cast; ring
    have e3' : ((b ^ (j + 1) : ℕ) : ℤ) = 2 * ((s : ℤ) + b * S) + 1 := by
      rw [hbS, Nat.cast_mul, hQz, hbz]
      ring
    have e3 : ((((b ^ (j + 1) : ℕ) : ℤ) - 1) / 2) = s + b * S := by omega
    rw [e1] at h1
    rw [e2] at h2
    rw [e3]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hb0 : (0 : ℤ) ≤ b := by positivity
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  · rw [Finset.card_image_of_injOn hinj, Finset.card_product, (@Lib.OneStep.card_centredCube _ ⟨s, hs⟩),
      (@Lib.OneStep.card_centredCube _ ⟨S, hS⟩), (@Lib.OneStep.card_centredCube _ hq'), pow_succ' b j, mul_pow]

end YMFlow.M1.Stability
