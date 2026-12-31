module

public import YMFlow.M1.Proofs.Symbols.Rows
public import YMFlow.M1.Defs.Aliases
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Constructions.Pi
import YMFlow.Lib.Haar.Haar01

/-!
# (e.conj): the finite-sum identity for `T^j Y (T^*)^j` on plane waves
-/

@[expose] public section

namespace YMFlow.M1.Symbols

open YMFlow Matrix MeasureTheory

theorem sum_split_dir (S : Finset (Link ℤ)) (w : Link ℤ → ℂ) (Z : Dir → ℂ) :
    ∑ h ∈ S, w h * Z h.2 = ∑ i, (∑ h ∈ S, w h * (Pi.single i 1 : Dir → ℂ) h.2) * Z i := by
  simp only [Pi.single_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_eq_single h.2]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

theorem double_sum_split (S S' : Finset (Link ℤ)) (a b : Link ℤ → ℂ) (Y : Matrix Dir Dir ℂ) :
    ∑ g ∈ S', ∑ h ∈ S, (a h * b g) * Y h.2 g.2 =
      ∑ i, ∑ i', (∑ h ∈ S, a h * (Pi.single i 1 : Dir → ℂ) h.2) *
        (∑ g ∈ S', b g * (Pi.single i' 1 : Dir → ℂ) g.2) * Y i i' := by
  have h1 : ∀ g : Link ℤ, ∑ h ∈ S, (a h * b g) * Y h.2 g.2 =
      ∑ i, (∑ h ∈ S, a h * (Pi.single i 1 : Dir → ℂ) h.2) * (b g * Y i g.2) := by
    intro g
    have := sum_split_dir S a (fun i => b g * Y i g.2)
    rw [← Finset.sum_congr rfl (fun h _ => show a h * (b g * Y h.2 g.2) = (a h * b g) * Y h.2 g.2 by ring)]
    exact this
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 := sum_split_dir S' (fun g => b g) (fun i' => Y i i')
  rw [← Finset.mul_sum]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1

/-- The row of `T^j` at `f`, as a finite set. -/
noncomputable def rowS (b r j : ℕ) (f : Link ℤ) : Finset (Link ℤ) :=
  (Tpow_support_finite b r j f).toFinset

theorem Tpow_eq_zero_of_not_mem (b r j : ℕ) (f e : Link ℤ) (h : e ∉ rowS b r j f) :
    Tpow b r j f e = 0 := by
  simpa [rowS] using h

theorem row_wave_sum {b : ℕ} (hb : Odd b) (r j : ℕ) (k : Dir → ℝ) (v : Dir → ℂ) (f : Link ℤ) :
    ∑ e ∈ rowS b r j f, (Tpow b r j f e : ℂ) * (ewave k e.1 * v e.2) =
      ewave (((b : ℝ) ^ j) • k) f.1 * (That b r j (realK k) *ᵥ v) f.2 := by
  have h1 := planeWave_aux hb r j k v f
  have h2 : HasSum (fun e : Link ℤ => (Tpow b r j f e : ℂ) * (ewave k e.1 * v e.2))
      (∑ e ∈ rowS b r j f, (Tpow b r j f e : ℂ) * (ewave k e.1 * v e.2)) :=
    hasSum_sum_of_ne_finset_zero fun e he => by
      rw [Tpow_eq_zero_of_not_mem b r j f e he]; simp
  exact h2.unique h1

theorem row_wave_single {b : ℕ} (hb : Odd b) (r j : ℕ) (k : Dir → ℝ) (i : Dir) (f : Link ℤ) :
    ∑ e ∈ rowS b r j f, (Tpow b r j f e : ℂ) * (ewave k e.1 * (Pi.single i 1 : Dir → ℂ) e.2) =
      ewave (((b : ℝ) ^ j) • k) f.1 * That b r j (realK k) f.2 i := by
  rw [row_wave_sum hb]
  congr 1
  simp

theorem row_wave_single_star {b : ℕ} (hb : Odd b) (r j : ℕ) (k : Dir → ℝ) (i : Dir) (f : Link ℤ) :
    ∑ e ∈ rowS b r j f, (Tpow b r j f e : ℂ) * (star (ewave k e.1) * (Pi.single i 1 : Dir → ℂ) e.2) =
      star (ewave (((b : ℝ) ^ j) • k) f.1) * star (That b r j (realK k) f.2 i) := by
  have h := congrArg star (row_wave_single hb r j k i f)
  rw [star_sum, star_mul'] at h
  rw [← h]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [star_mul', star_mul']
  simp only [Complex.star_def, Complex.conj_ofReal]
  have : (starRingEnd ℂ) ((Pi.single i 1 : Dir → ℂ) e.2) = (Pi.single i 1 : Dir → ℂ) e.2 := by
    simp only [Pi.single_apply]; split_ifs <;> simp
  rw [this]

theorem kernel_integrand {b : ℕ} (hb : Odd b) (r j : ℕ) (f f' : Link ℤ) (k : Dir → ℝ)
    (Y : (Dir → ℝ) → Matrix Dir Dir ℂ) :
    ∑ g ∈ rowS b r j f', ∑ h ∈ rowS b r j f,
      ((Tpow b r j f h : ℂ) * (Tpow b r j f' g : ℂ)) *
        (ewave k h.1 * star (ewave k g.1) * Y k h.2 g.2) =
    ewave (((b : ℝ) ^ j) • k) f.1 * star (ewave (((b : ℝ) ^ j) • k) f'.1) *
      (That b r j (realK k) * Y k * (That b r j (realK k))ᴴ) f.2 f'.2 := by
  have h := double_sum_split (rowS b r j f) (rowS b r j f')
    (fun h => (Tpow b r j f h : ℂ) * ewave k h.1)
    (fun g => (Tpow b r j f' g : ℂ) * star (ewave k g.1)) (Y k)
  have e1 : ∀ g h : Link ℤ, ((Tpow b r j f h : ℂ) * (Tpow b r j f' g : ℂ)) *
        (ewave k h.1 * star (ewave k g.1) * Y k h.2 g.2) =
      (((Tpow b r j f h : ℂ) * ewave k h.1) * ((Tpow b r j f' g : ℂ) * star (ewave k g.1))) *
        Y k h.2 g.2 := by intros; ring
  simp_rw [e1]
  rw [h]
  have hA : ∀ i, ∑ h ∈ rowS b r j f, ((Tpow b r j f h : ℂ) * ewave k h.1) *
      (Pi.single i 1 : Dir → ℂ) h.2 = ewave (((b : ℝ) ^ j) • k) f.1 * That b r j (realK k) f.2 i := by
    intro i
    rw [← row_wave_single hb r j k i f]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hB : ∀ i, ∑ g ∈ rowS b r j f', ((Tpow b r j f' g : ℂ) * star (ewave k g.1)) *
      (Pi.single i 1 : Dir → ℂ) g.2 =
      star (ewave (((b : ℝ) ^ j) • k) f'.1) * star (That b r j (realK k) f'.2 i) := by
    intro i
    rw [← row_wave_single_star hb r j k i f']
    exact Finset.sum_congr rfl fun e _ => by ring
  simp only [hA, hB]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  ring

theorem integrable_wave_entry (Y : (Dir → ℝ) → Matrix Dir Dir ℂ)
    (hY : ∀ i i', IntegrableOn (fun k => Y k i i') kbox) (x x' : Pt ℤ) (i i' : Dir) :
    IntegrableOn (fun k => ewave k x * star (ewave k x') * Y k i i') kbox := by
  refine (hY i i').bdd_mul (c := 1) ?_ ?_
  · exact ((continuous_ewave x).mul (continuous_ewave x').star).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun k => ?_
    rw [norm_mul, norm_star, norm_ewave, norm_ewave, one_mul]

theorem smul_fineMom {b : ℕ} (hb : Odd b) (j : ℕ) (z : Pt ℤ) (k : Dir → ℝ) :
    ((b : ℝ) ^ j) • fineMom b j k z = k + fun α => 2 * Real.pi * (z α : ℝ) := by
  have : ((b : ℝ) ^ j) = ((b ^ j : ℕ) : ℝ) := by push_cast; rfl
  rw [this, Lib.Haar.fineMom_eq]
  exact Lib.Haar.smul_fm _ (by exact_mod_cast hb.pow.pos.ne') z k

/-- The entry `(T̂ Y T̂*)(k)_{ii'}`. -/
noncomputable def conjEntry (b r j : ℕ) (Y : (Dir → ℝ) → Matrix Dir Dir ℂ) (i i' : Dir)
    (k : Dir → ℝ) : ℂ :=
  (That b r j (realK k) * Y k * (That b r j (realK k))ᴴ) i i'

theorem conjSymbol_apply (b r j : ℕ) (Y : (Dir → ℝ) → Matrix Dir Dir ℂ) (k : Dir → ℝ) (i i' : Dir) :
    conjSymbol b r j Y k i i' = (ellC b j)⁻¹ ^ 4 *
      ∑ z ∈ centredCube (b ^ j), conjEntry b r j Y i i' (fineMom b j k z) := by
  unfold conjSymbol conjEntry
  simp [Matrix.smul_apply, Matrix.sum_apply]

end YMFlow.M1.Symbols
