module

public import YMFlow.M2.Proofs.ScalingAll.One.Curl2
public import YMFlow.Lib.Haar.Haar01
import YMFlow.Lib.Haar.Haar03
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.SUChart.SUChart01
import YMFlow.Lib.Torus.Torus02
import YMFlow.Lib.Torus.Torus06
import YMFlow.Lib.Torus.XU1

/-!
# Part (i) of l.scaling: `|curl J P_{k,e_d}| ≤ C ℓ⁻²`

The coefficients `y ↦ curl(J1_{(y,d)})(p)` are those of the alias sum `φ(u) = ℓ⁻⁴ Σ_z g(k_z)`
(`integral_kbox_decomp`), and `|φ| ≤ 1024 D E 2^{4r} S⁴ ℓ⁻²` a.e. (Alias bounds of Symbols), so the Fourier
series `Σ_y curl(J1_{(y,d)})(p) e^{ik·y}` is at most that everywhere (`tser_bound`).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow MeasureTheory Matrix

/-- The alias sum `φ(u) = ℓ⁻⁴ Σ_z g(k_z)`. -/
@[expose] def phiC (p : BlockParams) (Km Kmj : Kern) (j : ℕ) (pl : Plaq ℤ) (d : Dir) (u : Dir → ℝ) : ℂ :=
  ((((p.b ^ j : ℕ) : ℝ) ^ 4)⁻¹ : ℝ) •
    ∑ z ∈ centredCube (p.b ^ j), gcurl p Km Kmj j pl d (Lib.Haar.fm ((p.b ^ j : ℕ) : ℝ) z u)

theorem integrableOn_phiC {p : BlockParams} (hb : Odd p.b) {Km Kmj : Kern} {j : ℕ} {pl : Plaq ℤ}
    {d : Dir} (hg : IntegrableOn (gcurl p Km Kmj j pl d) kbox) :
    IntegrableOn (phiC p Km Kmj j pl d) kbox := by
  unfold phiC
  have : Integrable (fun u => ∑ z ∈ centredCube (p.b ^ j),
      gcurl p Km Kmj j pl d (Lib.Haar.fm ((p.b ^ j : ℕ) : ℝ) z u)) (volume.restrict kbox) :=
    integrable_finsetSum _ fun z hz => Lib.Haar.integrableOn_fm_kbox hb.pow _ hg hz
  exact this.smul ((((p.b ^ j : ℕ) : ℝ) ^ 4)⁻¹ : ℝ)

theorem alias_curl {p : BlockParams} (hb : Odd p.b) {Km Kmj : Kern} {j : ℕ} {pl : Plaq ℤ} {d : Dir}
    (hg : IntegrableOn (gcurl p Km Kmj j pl d) kbox) (y : Pt ℤ) :
    ∫ q in kbox, star (ewave (((p.b : ℝ) ^ j) • q) y) * gcurl p Km Kmj j pl d q =
      ∫ u in kbox, ewave u (-y) * phiC p Km Kmj j pl d u := by
  have hℓ : Odd (p.b ^ j) := hb.pow
  have hc : Continuous fun q : Dir → ℝ => star (ewave (((p.b : ℝ) ^ j) • q) y) :=
    ((continuous_ewave y).comp (continuous_const_smul _)).star
  have hΦ : IntegrableOn (fun q => star (ewave (((p.b : ℝ) ^ j) • q) y) * gcurl p Km Kmj j pl d q)
      kbox := hg.bdd_mul (c := 1) hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun q => by rw [norm_star, norm_ewave])
  rw [Lib.Haar.integral_kbox_decomp hℓ _ hΦ]
  have e1 : ∀ z u, star (ewave (((p.b : ℝ) ^ j) • Lib.Haar.fm ((p.b ^ j : ℕ) : ℝ) z u) y) =
      ewave u (-y) := fun z u => by
    rw [← Lib.Haar.fineMom_eq, smul_fineMom hb, Lib.Torus.ewave_shift, Lib.SUChart.star_ewave]
  simp_rw [e1]
  have hi : ∀ z ∈ centredCube (p.b ^ j), Integrable (fun u => ewave u (-y) *
      gcurl p Km Kmj j pl d (Lib.Haar.fm ((p.b ^ j : ℕ) : ℝ) z u)) (volume.restrict kbox) := fun z hz =>
    Lib.Torus.integrable_ewave_mul (Lib.Haar.integrableOn_fm_kbox hℓ _ hg hz) (-y)
  unfold phiC
  simp_rw [mul_smul_comm, Finset.mul_sum]
  rw [integral_smul, integral_finsetSum _ hi]

/-- `|g(k_z)| ≤ 1024 D E ℓ |T̂(k_z)|`. -/
theorem gcurl_alias_le {p : BlockParams} (hb : Odd p.b) {Km Kmj : Kern} {j : ℕ} {c ν C : ℝ}
    {G G' : (Dir → ℝ) → Matrix Dir Dir ℂ} (hB0 : M2.KmAll.Body c ν C Km G)
    (hBj : M2.KmAll.Body c ν C Kmj G') (hC : 0 ≤ C) (pl : Plaq ℤ) (d : Dir) {u : Dir → ℝ}
    (hu : u ∈ kbox) (hu0 : u ≠ 0) {z : Pt ℤ} (hz : z ∈ centredCube (p.b ^ j)) :
    ‖gcurl p Km Kmj j pl d (Lib.Haar.fm ((p.b ^ j : ℕ) : ℝ) z u)‖ ≤ 1024 * symD C * symE C *
      ((p.b ^ j : ℕ) : ℝ) * mnorm (That p.b p.r j (realK (Lib.Haar.fm ((p.b ^ j : ℕ) : ℝ) z u))) := by
  have hℓ : Odd (p.b ^ j) := hb.pow
  set q := Lib.Haar.fm ((p.b ^ j : ℕ) : ℝ) z u
  have hq := hsq_fm_pos hℓ hu hu0 hz
  have h1 := gcurl_sq_le (p := p) (j := j) (Kmj := Kmj) hB0 hC pl d hq.ne'
  have hK : Kmj.symbolK (((p.b : ℝ) ^ j) • q) = Kmj.symbolK u := by
    rw [show q = fineMom p.b j u z from rfl, smul_fineMom hb, Lib.Torus.symbolK_shift]
  rw [hK] at h1
  have h2 := body_symbol_le hBj hC hu
  have h3 := hsq_sq_le_fm hℓ hu hz
  have hD := symD_nonneg hC
  have hE := symE_nonneg hC
  have hT := Lib.Torus.mnorm_nonneg (That p.b p.r j (realK q))
  have hK0 := Lib.Torus.mnorm_nonneg (Kmj.symbolK u)
  have hu2 := Lib.Misc.hsq_nonneg u
  have hℓ0 : (0 : ℝ) ≤ ((p.b ^ j : ℕ) : ℝ) := Nat.cast_nonneg _
  have h4 : mnorm (Kmj.symbolK u) ^ 2 ≤ symE C ^ 2 * (64 * ((p.b ^ j : ℕ) : ℝ) ^ 2 * hsq q) := by
    calc mnorm (Kmj.symbolK u) ^ 2 ≤ (symE C * hsq u) ^ 2 := by gcongr
      _ = symE C ^ 2 * hsq u ^ 2 := by ring
      _ ≤ _ := by gcongr
  have h5 : ‖gcurl p Km Kmj j pl d q‖ ^ 2 * hsq q ≤
      (1024 * symD C * symE C * ((p.b ^ j : ℕ) : ℝ) * mnorm (That p.b p.r j (realK q))) ^ 2 * hsq q := by
    refine h1.trans ?_
    calc (128 * symD C * mnorm (That p.b p.r j (realK q)) * mnorm (Kmj.symbolK u)) ^ 2
        = (128 * symD C * mnorm (That p.b p.r j (realK q))) ^ 2 * mnorm (Kmj.symbolK u) ^ 2 := by ring
      _ ≤ (128 * symD C * mnorm (That p.b p.r j (realK q))) ^ 2 *
          (symE C ^ 2 * (64 * ((p.b ^ j : ℕ) : ℝ) ^ 2 * hsq q)) := by gcongr
      _ = _ := by ring
  have h6 := le_of_mul_le_mul_right h5 hq
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h6

end YMFlow.M2.Proofs.ScalingAll
