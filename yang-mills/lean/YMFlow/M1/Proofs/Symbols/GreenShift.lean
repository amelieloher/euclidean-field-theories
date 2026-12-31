module

public import YMFlow.M1.Proofs.Symbols.ConjBound
import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Taylor.Taylor36
public import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.Torus08
import YMFlow.Lib.Torus.Torus11

/-!
# `Green`: the sum over the centred aliases does not depend on the representative of `k`
-/

@[expose] public section

namespace YMFlow.M1.Symbols

open YMFlow Matrix

theorem cenInt_mem (m : ℕ) (n : ℤ) : -(m : ℤ) ≤ Lib.Misc.cenInt m n ∧ Lib.Misc.cenInt m n ≤ m := by
  have h0 := Int.emod_nonneg (n + m) (show (2 * (m : ℤ) + 1) ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos (n + m) (show 0 < 2 * (m : ℤ) + 1 by omega)
  unfold Lib.Misc.cenInt
  omega

theorem cenInt_eq (m : ℕ) (n : ℤ) :
    Lib.Misc.cenInt m n = n + (2 * m + 1) * (-((n + m) / (2 * m + 1))) := by
  have h := Int.mul_ediv_add_emod (n + m) (2 * (m : ℤ) + 1)
  unfold Lib.Misc.cenInt
  linarith

theorem cenInt_inj (m : ℕ) {a b : ℤ} (hab : |a - b| ≤ 2 * m) (h : Lib.Misc.cenInt m a = Lib.Misc.cenInt m b) :
    a = b := by
  have h1 : (a + m) % (2 * m + 1) = (b + m) % (2 * m + 1) := by
    unfold Lib.Misc.cenInt at h
    omega
  have h2 : (2 * (m : ℤ) + 1) ∣ (b + m) - (a + m) := (Int.ModEq.dvd h1)
  have h3 := Int.eq_zero_of_abs_lt_dvd (m := 2 * (m : ℤ) + 1) (x := b - a)
    (by simpa using h2) (by rw [abs_sub_comm]; omega)
  omega

theorem sum_centred_shift {ℓ : ℕ} (hℓ : Odd ℓ) {M : Type} [AddCommMonoid M] (F : Pt ℤ → M)
    (hF : ∀ z n : Pt ℤ, F (z + fun α => (ℓ : ℤ) * n α) = F z) (m : Pt ℤ) :
    ∑ z ∈ centredCube ℓ, F (z + m) = ∑ z ∈ centredCube ℓ, F z := by
  obtain ⟨m0, rfl⟩ := hℓ
  have hm : (((2 * m0 + 1 : ℕ) : ℤ) - 1) / 2 = (m0 : ℤ) := by push_cast; omega
  have hmem : ∀ z : Pt ℤ, z ∈ centredCube (2 * m0 + 1) ↔ ∀ α, -(m0 : ℤ) ≤ z α ∧ z α ≤ m0 := by
    intro z
    rw [Lib.Haar.mem_centredCube_iff, hm]
  let σ : Pt ℤ → Pt ℤ := fun z α => Lib.Misc.cenInt m0 (z α + m α)
  have hσ : ∀ z, F (σ z) = F (z + m) := by
    intro z
    have : σ z = (z + m) + fun α => ((2 * m0 + 1 : ℕ) : ℤ) * (-((z α + m α + m0) / (2 * m0 + 1))) := by
      funext α
      simp only [σ, Pi.add_apply]
      rw [cenInt_eq]
      push_cast
      ring
    rw [this, hF]
  have hmap : ∀ z, σ z ∈ centredCube (2 * m0 + 1) := fun z => (hmem _).2 fun α => cenInt_mem m0 _
  have hinj : Set.InjOn σ (centredCube (2 * m0 + 1) : Set (Pt ℤ)) := by
    intro z hz z' hz' h
    have hz1 := (hmem z).1 hz
    have hz2 := (hmem z').1 hz'
    funext α
    have := cenInt_inj m0 (a := z α + m α) (b := z' α + m α)
      (by rw [abs_le]; constructor <;> linarith [(hz1 α).1, (hz1 α).2, (hz2 α).1, (hz2 α).2])
      (congrFun h α)
    linarith
  have himg : (centredCube (2 * m0 + 1)).image σ = centredCube (2 * m0 + 1) :=
    Finset.eq_of_subset_of_card_le (fun w hw => by
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.1 hw
      exact hmap z) (by rw [Finset.card_image_of_injOn hinj])
  calc ∑ z ∈ centredCube (2 * m0 + 1), F (z + m) = ∑ z ∈ centredCube (2 * m0 + 1), F (σ z) :=
        Finset.sum_congr rfl fun z _ => (hσ z).symm
    _ = ∑ w ∈ (centredCube (2 * m0 + 1)).image σ, F w := (Finset.sum_image hinj).symm
    _ = _ := by rw [himg]

/-- The diagonal entry of the symbol of `T^j G_0 (T^*)^j`: `ℓ⁻⁴ Σ_z |T̂_{ii}(k_z)|² / |h(k_z)|²`. -/
noncomputable def gsum (b r j : ℕ) (i : Dir) (k : Dir → ℝ) : ℝ :=
  (((b : ℝ) ^ j)⁻¹) ^ 4 * ∑ z ∈ centredCube (b ^ j),
    ‖tdiag b r j i (fineMom b j k z)‖ ^ 2 / hsq (fineMom b j k z)

theorem conjSymbol_green (b r j : ℕ) (k : Dir → ℝ) :
    conjSymbol b r j (fun u => ((hsq u : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) k =
      diagonal (fun i => (gsum b r j i k : ℂ)) := by
  ext i i'
  rw [conjSymbol_apply]
  by_cases h : i = i'
  · subst h
    simp only [conjEntry_eq, diagonal_apply_eq, gsum]
    have hell : ellC b j = (((b : ℝ) ^ j : ℝ) : ℂ) := by unfold ellC; push_cast; rfl
    rw [hell]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have h1 : star (tdiag b r j i (fineMom b j k z)) * tdiag b r j i (fineMom b j k z) =
        ((‖tdiag b r j i (fineMom b j k z)‖ : ℝ) : ℂ) ^ 2 := by
      simpa using Complex.conj_mul' (tdiag b r j i (fineMom b j k z))
    rw [show ∀ t h : ℂ, t * h⁻¹ * star t = (star t * t) * h⁻¹ from fun t h => by ring, h1,
      div_eq_mul_inv, mul_comm]
  · simp [conjEntry_eq, h]

theorem pathSum_period (ℓ : ℕ) (u : ℂ) (n : ℤ) :
    Lib.Torus.pathSum ℓ (u + 2 * Real.pi * (n : ℂ)) = Lib.Torus.pathSum ℓ u := by
  unfold Lib.Torus.pathSum
  refine Finset.sum_congr rfl fun m _ => ?_
  simpa using Lib.Torus.exp_int_period_Symbols (m : ℤ) u n

theorem tdiag_eq_pathSum (b r j : ℕ) (i : Dir) (κ : Dir → ℝ) :
    tdiag b r j i κ = whatJ b r j (realK κ) * Lib.Torus.pathSum (b ^ j) (κ i : ℂ) := by
  unfold tdiag
  rw [That_diag]
  rfl

theorem tdiag_add_int (b r j : ℕ) (i : Dir) (κ : Dir → ℝ) (n : Pt ℤ) :
    tdiag b r j i (κ + fun α => 2 * Real.pi * (n α : ℝ)) = tdiag b r j i κ := by
  have h : ∀ α, (((κ + fun α => 2 * Real.pi * (n α : ℝ)) α : ℝ) : ℂ) =
      (κ α : ℂ) + 2 * Real.pi * ((n α : ℤ) : ℂ) := fun α => by simp
  rw [tdiag_eq_pathSum, tdiag_eq_pathSum]
  simp only [whatJ, realK, h, Lib.Torus.dirichletAvg_period, pathSum_period]

theorem fineMom_shift (b j : ℕ) (k : Dir → ℝ) (m z : Pt ℤ) :
    fineMom b j (k + fun α => 2 * Real.pi * (m α : ℝ)) z = fineMom b j k (z + m) := by
  funext α
  simp only [fineMom, Pi.add_apply]
  push_cast
  ring

theorem gsum_add_int {b : ℕ} (hb : Odd b) (r j : ℕ) (i : Dir) (k : Dir → ℝ) (m : Pt ℤ) :
    gsum b r j i (k + fun α => 2 * Real.pi * (m α : ℝ)) = gsum b r j i k := by
  have hbj : Odd (b ^ j) := hb.pow
  have hL : (b : ℝ) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast hb.pos.ne')
  unfold gsum
  congr 1
  simp_rw [fineMom_shift]
  refine sum_centred_shift hbj (fun z => ‖tdiag b r j i (fineMom b j k z)‖ ^ 2 /
    hsq (fineMom b j k z)) (fun z n => ?_) m
  have : fineMom b j k (z + fun α => ((b ^ j : ℕ) : ℤ) * n α) =
      fineMom b j k z + fun α => 2 * Real.pi * (n α : ℝ) := by
    funext α
    simp only [fineMom, Pi.add_apply]
    push_cast
    field_simp
    ring
  rw [this, tdiag_add_int, Lib.Taylor.hsq_add_int]

theorem exists_reduce (k : Dir → ℝ) :
    ∃ (k' : Dir → ℝ) (m : Pt ℤ), k' ∈ kbox ∧ k = k' + fun α => 2 * Real.pi * (m α : ℝ) := by
  have hπ := Real.pi_pos
  refine ⟨fun α => k α - 2 * Real.pi * (⌊(k α + Real.pi) / (2 * Real.pi)⌋ : ℝ),
    fun α => ⌊(k α + Real.pi) / (2 * Real.pi)⌋, ⟨fun α => ?_, fun α => ?_⟩, ?_⟩
  · have h1 := Int.floor_le ((k α + Real.pi) / (2 * Real.pi))
    have h2 := Int.lt_floor_add_one ((k α + Real.pi) / (2 * Real.pi))
    rw [le_div_iff₀ (by positivity)] at h1
    rw [div_lt_iff₀ (by positivity)] at h2
    show -Real.pi ≤ k α - 2 * Real.pi * _
    nlinarith
  · have h1 := Int.floor_le ((k α + Real.pi) / (2 * Real.pi))
    have h2 := Int.lt_floor_add_one ((k α + Real.pi) / (2 * Real.pi))
    rw [le_div_iff₀ (by positivity)] at h1
    rw [div_lt_iff₀ (by positivity)] at h2
    show k α - 2 * Real.pi * _ ≤ Real.pi
    nlinarith
  · funext α
    simp

end YMFlow.M1.Symbols
