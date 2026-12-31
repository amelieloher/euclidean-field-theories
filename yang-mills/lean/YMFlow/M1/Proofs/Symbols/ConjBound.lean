module

public import YMFlow.M1.Proofs.Symbols.ConjId
public import Mathlib.Analysis.PSeries
public import YMFlow.Lib.Haar.Haar01
import YMFlow.Lib.Haar.Haar03
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Torus.Torus06

/-!
# (e.conj): integrability of the conjugated symbol and its bound
-/

@[expose] public section

namespace YMFlow.M1.Symbols

open YMFlow Matrix MeasureTheory

/-- The diagonal entry `T̂_j(k)_{ii}`. -/
noncomputable def tdiag (b r j : ℕ) (i : Dir) (k : Dir → ℝ) : ℂ := That b r j (realK k) i i

theorem That_eq (b r j : ℕ) (k : Dir → ℝ) :
    That b r j (realK k) = diagonal (fun i => tdiag b r j i k) := by
  unfold tdiag That
  ext i i'
  simp only [Matrix.diagonal_apply]
  split_ifs with h <;> simp [h]

theorem conjEntry_eq (b r j : ℕ) (Y : (Dir → ℝ) → Matrix Dir Dir ℂ) (i i' : Dir) (k : Dir → ℝ) :
    conjEntry b r j Y i i' k = tdiag b r j i k * Y k i i' * star (tdiag b r j i' k) := by
  unfold conjEntry
  rw [That_eq, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp

theorem continuous_tdiag (b r j : ℕ) (i : Dir) : Continuous (tdiag b r j i) := by
  unfold tdiag That whatJ dirichletAvg realK
  simp only [Matrix.diagonal_apply_eq]
  fun_prop

theorem norm_tdiag_le {b : ℕ} (hb : Odd b) (r j : ℕ) (i : Dir) (k : Dir → ℝ) :
    ‖tdiag b r j i k‖ ≤ (b : ℝ) ^ j := by
  unfold tdiag
  rw [norm_That_diag b r j hb]
  have hbj : Odd (b ^ j) := hb.pow
  have h1 := norm_dirichletAvg_le_one hbj (k i)
  have h2 : ∏ α, ‖dirichletAvg (b ^ j) (k α : ℂ)‖ ^ r ≤ 1 :=
    Finset.prod_le_one (fun α _ => by positivity) fun α _ =>
      pow_le_one₀ (norm_nonneg _) (norm_dirichletAvg_le_one hbj (k α))
  have : 0 ≤ (b : ℝ) ^ j := by positivity
  calc _ ≤ (b : ℝ) ^ j * 1 * 1 := by gcongr
    _ = _ := by ring

theorem integrableOn_conjEntry_fm {b : ℕ} (hb : Odd b) (r j : ℕ) (Y : (Dir → ℝ) → Matrix Dir Dir ℂ)
    (hY : ∀ i i', IntegrableOn (fun k => Y k i i') kbox) (i i' : Dir) {z : Pt ℤ}
    (hz : z ∈ centredCube (b ^ j)) :
    IntegrableOn (fun k => conjEntry b r j Y i i' (fineMom b j k z)) kbox := by
  have h1 : IntegrableOn (fun k => Y (fineMom b j k z) i i') kbox :=
    Lib.Haar.integrableOn_fm_kbox hb.pow (fun κ => Y κ i i') (hY i i') hz
  have hc : Continuous fun k : Dir → ℝ => tdiag b r j i (fineMom b j k z) *
      star (tdiag b r j i' (fineMom b j k z)) := by
    have : Continuous fun k : Dir → ℝ => fineMom b j k z := by
      unfold fineMom
      fun_prop
    exact ((continuous_tdiag b r j i).comp this).mul ((continuous_tdiag b r j i').comp this).star
  have h2 := h1.bdd_mul (c := ((b : ℝ) ^ j) * ((b : ℝ) ^ j)) hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun k => by
      rw [norm_mul, norm_star]
      exact mul_le_mul (norm_tdiag_le hb r j i _) (norm_tdiag_le hb r j i' _) (norm_nonneg _)
        (by positivity))
  refine Integrable.congr h2 (Filter.Eventually.of_forall fun k => ?_)
  simp only [conjEntry_eq]
  ring

theorem integrableOn_conjSymbol {b : ℕ} (hb : Odd b) (r j : ℕ) (Y : (Dir → ℝ) → Matrix Dir Dir ℂ)
    (hY : ∀ i i', IntegrableOn (fun k => Y k i i') kbox) (i i' : Dir) :
    IntegrableOn (fun k => conjSymbol b r j Y k i i') kbox := by
  simp_rw [conjSymbol_apply]
  exact (integrable_finsetSum _ fun z hz => integrableOn_conjEntry_fm hb r j Y hY i i' hz).const_mul _

/-- The constant of (e.conj). -/
noncomputable def conjConst (r : ℕ) : ℝ := 2 ^ (8 * r) * Lib.Haar.sumConst ^ 4

theorem conj_bound {b : ℕ} (hb : Odd b) (r j : ℕ) (hr : 1 ≤ r)
    (Y : (Dir → ℝ) → Matrix Dir Dir ℂ) (M : ℝ) (hM : ∀ k ∈ kbox, mnorm (Y k) ≤ M)
    (k : Dir → ℝ) (hk : k ∈ kbox) :
    mnorm (conjSymbol b r j Y k) ≤ conjConst r * (((b : ℝ) ^ j)⁻¹) ^ 2 * M := by
  have hbj : Odd (b ^ j) := hb.pow
  have hLpos : (0 : ℝ) < (b : ℝ) ^ j := by exact_mod_cast hbj.pos
  have hk0 : (0 : Dir → ℝ) ∈ kbox := ⟨fun α => by simp [Real.pi_pos.le], fun α => by simp [Real.pi_pos.le]⟩
  have hM0 : 0 ≤ M := (Lib.Torus.mnorm_nonneg _).trans (hM 0 hk0)
  have hc0 : 0 ≤ conjConst r := by
    unfold conjConst; have := Lib.Haar.sumConst_nonneg; positivity
  refine Lib.Misc.mnorm_le (by positivity) fun i i' => ?_
  rw [conjSymbol_apply, norm_mul, norm_pow, norm_inv]
  have hell : ‖ellC b j‖ = (b : ℝ) ^ j := by
    unfold ellC; rw [Complex.norm_natCast]; push_cast; rfl
  rw [hell]
  set A : Pt ℤ → ℝ := fun z => 2 ^ (4 * r) * (b : ℝ) ^ j * ∏ α, ((1 + |((z α : ℤ) : ℝ)|)⁻¹) ^ r with hA
  have hterm : ∀ z ∈ centredCube (b ^ j), ‖conjEntry b r j Y i i' (fineMom b j k z)‖ ≤
      A z * A z * M := by
    intro z hz
    have hzk : fineMom b j k z ∈ kbox := Lib.Haar.fineMom_mem_kbox hbj hz hk
    rw [conjEntry_eq, norm_mul, norm_mul, norm_star]
    have h1 := alias_entry_le b r j hb k hk z hzk i
    have h2 := alias_entry_le b r j hb k hk z hzk i'
    have h3 : ‖Y (fineMom b j k z) i i'‖ ≤ M := (Lib.Misc.norm_entry_le_mnorm _ i i').trans (hM _ hzk)
    unfold tdiag
    calc _ ≤ A z * M * A z := by gcongr
      _ = _ := by ring
  have hsum : ‖∑ z ∈ centredCube (b ^ j), conjEntry b r j Y i i' (fineMom b j k z)‖ ≤
      ∑ z ∈ centredCube (b ^ j), A z * A z * M :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
  have hAA : ∑ z ∈ centredCube (b ^ j), A z * A z * M ≤
      (2 ^ (4 * r) * (b : ℝ) ^ j) ^ 2 * Lib.Haar.sumConst ^ 4 * M := by
    have : ∀ z : Pt ℤ, A z * A z * M = (2 ^ (4 * r) * (b : ℝ) ^ j) ^ 2 * M *
        ∏ α : Dir, ((1 + |((z α : ℤ) : ℝ)|)⁻¹) ^ (2 * r) := by
      intro z
      simp only [hA]
      have : ∀ α : Dir, ((1 + |((z α : ℤ) : ℝ)|)⁻¹) ^ (2 * r) =
          ((1 + |((z α : ℤ) : ℝ)|)⁻¹) ^ r * ((1 + |((z α : ℤ) : ℝ)|)⁻¹) ^ r := fun α => by
        rw [two_mul, pow_add]
      simp_rw [this, Finset.prod_mul_distrib]
      ring
    simp_rw [this]
    rw [← Finset.mul_sum]
    calc _ ≤ (2 ^ (4 * r) * (b : ℝ) ^ j) ^ 2 * M * Lib.Haar.sumConst ^ 4 := by
          gcongr
          exact Lib.Haar.sum_alias_le hbj r hr
      _ = _ := by ring
  calc ((b : ℝ) ^ j)⁻¹ ^ 4 * ‖∑ z ∈ centredCube (b ^ j), conjEntry b r j Y i i' (fineMom b j k z)‖
      ≤ ((b : ℝ) ^ j)⁻¹ ^ 4 * ((2 ^ (4 * r) * (b : ℝ) ^ j) ^ 2 * Lib.Haar.sumConst ^ 4 * M) := by
        gcongr; exact hsum.trans hAA
    _ = conjConst r * (((b : ℝ) ^ j)⁻¹) ^ 2 * M := by
        unfold conjConst
        field_simp
        ring

end YMFlow.M1.Symbols
