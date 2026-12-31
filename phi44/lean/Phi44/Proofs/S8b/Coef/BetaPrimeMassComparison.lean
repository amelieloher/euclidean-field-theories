module

public import Phi44.Proofs.S8b.Coef.ScheduledCubicProjection
import Phi44.Proofs.S8b.Coef.LiftedCovariance
import Phi44.Proofs.S8b.Coef.ScaledMoments
import Phi44.Proofs.S7.Ref.RealSymbol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing the normalized stiffness coefficient

The second moment of the stiffness derivative is close to −2. For small
scheduled masses its negative is uniformly bounded below. Dividing the
cubic comparison by this denominator gives paper lines 2162 and 2168.
-/

open Filter Finset Real
open scoped Topology

namespace Phi44.Proofs

private theorem coef_inverse_side_le_sqrt {N : ℕ} [NeZero N] {t : ℝ} (ht : 0 ≤ t)
    (hN : 1 ≤ t * (N : ℝ) ^ 2) : (N : ℝ)⁻¹ ≤ √t := by
  apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mp
  rw [sq_sqrt ht, inv_pow, ← one_div]
  exact (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) 2)).mpr hN

private theorem coef_lattice_cubic_moment_bounded (hk : StepKernels.onZ4.Stmt)
    (b : ℕ) [NeZero b] (hb : 3 ≤ b) (ho : Odd b) :
    ∃ C > (0 : ℝ), ∀ (m : ℕ) (ν : ℝ), ν ∈ Set.Icc (1 / 2 : ℝ) 2 →
      |coef_stepMoment b m ν 1| ≤ C := by
  obtain ⟨C, hC, h⟩ := coef_uniform_lattice_drop_moment hk b hb ho
  refine ⟨C, hC, ?_⟩
  intro m ν hν
  let L := b ^ (m + 1)
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  let x (u : Fin 4 → Fin L) : Site := fun i => (u i : ℕ)
  let f (u : Fin 4 → Fin L) (z : Site) :=
    (z 0 : ℝ) ^ 2 * stepDecreaseZ4 b m ν 0 3 (x u) (x u + z)
  have hbnd (u : Fin 4 → Fin L) : |∑' z, f u z| ≤ C := by
    have H := h m ν 0 hν ⟨le_rfl, by positivity⟩ (x u) 3 (Or.inr rfl)
    norm_num only [Nat.reduceSub, Nat.reduceMul] at H
    have H' := norm_tsum_le_tsum_norm (f := f u) H.1.norm
    simp only [Real.norm_eq_abs] at H'
    exact H'.trans H.2
  change |(L : ℝ)⁻¹ ^ 4 * (∑ x, ∑' z, f x z)| ≤ C
  rw [abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => hbnd x))
    (by positivity)).trans_eq ?_
  simp only [sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    prod_const, Nat.cast_pow]
  field_simp

private theorem coef_stiffness_denominator_mass (hr : ReferenceTotals.partRef.Stmt) :
    ∃ C > (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
      ∀ (N m : ℕ) [NeZero N], Even N →
      ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) 1, 1 ≤ t * (N : ℝ) ^ 2 →
      |-secondMoment (refInvDerivNu b m N ν t) - 2| ≤ C * (t + (N : ℝ)⁻¹) := by
  obtain ⟨a, ha, B, hB, h⟩ := hr
  refine ⟨8 + B + B / a, by positivity, ?_⟩
  intro b _ hb ho N m _ hN ν hν t ht hsize
  have ht₀ := ht.1.le
  let d := (1 + t * tau b m)⁻¹
  have hτ := tau_mem_Icc hb m
  have hdpos : 0 < 1 + t * tau b m :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht₀ hτ.1)
  have hd₀ : 0 ≤ d := (inv_pos.mpr hdpos).le
  have hd₁ : d ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (mul_nonneg ht₀ hτ.1))
  have hd₂ : 1 - d = t * tau b m * d := by dsimp only [d]; field_simp; ring
  have hd₃ : 1 - d ≤ 2 * t := by
    rw [hd₂]
    exact (mul_le_of_le_one_right (mul_nonneg ht₀ hτ.1) hd₁).trans
      ((mul_le_mul_of_nonneg_left hτ.2 ht₀).trans_eq (mul_comm _ _))
  have hdu : |2 * d ^ 2 - 2| ≤ 8 * t := by
    have hd' : d ^ 2 ≤ 1 := pow_le_one₀ hd₀ hd₁
    rw [abs_of_nonpos (by linarith only [hd'])]
    have hh := mul_le_mul hd₃ (show 1 + d ≤ 2 by linarith only [hd₁])
      (add_nonneg zero_le_one hd₀) (by positivity : 0 ≤ 2 * t)
    nlinarith only [hh]
  have hE := (h b hb ho N hN m ν hν t ht hsize).2.2.2.2.2.2.2.2.1
  let x := -secondMoment (refInvDerivNu b m N ν t)
  have hE' : |x - 2 * d ^ 2| ≤ B * (t ^ 2 + exp (-a * N)) := by
    rw [show x - 2 * d ^ 2 = -(secondMoment (refInvDerivNu b m N ν t) + 2 * d ^ 2) by
      dsimp only [x]; ring, abs_neg]
    exact hE
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have he : exp (-a * N) ≤ (1 / a) * (N : ℝ)⁻¹ := by
    rw [show -a * (N : ℝ) = -(a * N) by ring, exp_neg]
    have HH : a * (N : ℝ) ≤ exp (a * N) :=
      (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
    exact (inv_anti₀ (mul_pos ha hN₀) HH).trans_eq (by rw [mul_inv, one_div])
  have ht₂ : t ^ 2 ≤ t := by nlinarith only [mul_nonneg ht₀ (sub_nonneg.mpr ht.2)]
  have H := (abs_sub_le x (2 * d ^ 2) 2).trans (add_le_add hE' hdu)
  refine H.trans ((add_le_add (mul_le_mul_of_nonneg_left (add_le_add ht₂ he) hB.le) le_rfl).trans ?_)
  simp only [div_eq_mul_inv, one_mul]
  nlinarith only [show 0 ≤ (8 + B) * (N : ℝ)⁻¹ by positivity, show 0 ≤ (B * a⁻¹) * t by positivity]

/-- At small scheduled mass the normalized stiffness coefficient is close
to three times the cube of the stiffness times the massless cubic moment. -/
public theorem coef_scheduled_betaPrime_mass
    (hs : ReferenceSymbols.Stmt) (hv : ReferenceZ4.limit.Stmt)
    (hg : GaussianReference.onZ4.Stmt) (hgt : GaussianReference.Stmt) (hpart : ReferenceTotals.partRef.Stmt)
    (htotal : ReferenceTotals.onZ4.Stmt) (hfourier : ReferenceKernels.fourierSeries.Stmt)
    (hd : ReferenceKernels.massDerivative.Stmt)
    (hr : ReferenceChain.Stmt) (hl : ReferenceChain.onZ4.Stmt) (hc : ReferenceChain.compose.Stmt)
    (hk : StepKernels.Stmt) (hkl : StepKernels.onZ4.Stmt) :
    ∀ᶠ _ρ in 𝓝[>] (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
      ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∃ C > (0 : ℝ), ∀ (Q M : ℕ) [NeZero Q], IsDepthRatio b θ Q →
        ∀ (s : Stop b θ M) (m : ℕ), m < s.n → ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2,
      |betaPrimeCoef b m (levelSide Q b M (m + 1)) ν (s.sched m) / ν -
        3 * ν ^ 3 * coef_stepMoment b m ν 1| ≤ C * ((b : ℝ) ^ m / (b : ℝ) ^ s.n) := by
  obtain ⟨B, hB, hD⟩ := coef_stiffness_denominator_mass hpart
  filter_upwards [coef_scheduled_cubic_projection hs hv hg hgt hpart htotal hfourier hd hr hl hc hk hkl]
    with ρ hproj
  intro b _ hb ho
  obtain ⟨A, hA, hproj⟩ := hproj b hb ho
  obtain ⟨U, hU, hM⟩ := coef_lattice_cubic_moment_bounded hkl b hb ho
  have hcont : Tendsto (fun θ : ℝ => B * (θ + √θ)) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous fun θ : ℝ => B * (θ + √θ) := by fun_prop
    simpa only [sqrt_zero, add_zero, mul_zero] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [hcont.eventually_lt_const one_pos, Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)]
    with θ hθ hθ₁
  refine ⟨24 * (2 * A + U * (2 * b * B)), by positivity, ?_⟩
  intro Q M _ hQ s m hm ν hν
  let N := levelSide Q b M (m + 1)
  let t := s.sched (m + 1)
  let r := (b : ℝ) ^ m / (b : ℝ) ^ s.n
  let P := shapeDefect b (m + 1) N ν t (stepS b m N ν (s.sched m))
  let G := coef_stepMoment b m ν 1
  let Z := -secondMoment (refInvDerivNu b (m + 1) N ν t)
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have htθ : t ≤ θ := (mul_le_of_le_one_right s.θ'_pos.le
    (zpow_le_one_of_nonpos₀ hb₁ (by omega))).trans s.upper
  have ht : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨s.sched_pos _, htθ.trans hθ₁.2⟩
  have hN : Even N := hQ.2.2.1.mul_right _
  have hsize : 1 ≤ t * (N : ℝ) ^ 2 := s.one_le_sched_mul_sq hQ (hm.trans_le s.n_le)
  have hErr : |Z - 2| ≤ B * (t + (N : ℝ)⁻¹) := hD b hb ho N (m + 1) hN ν hν t ht hsize
  have hinv := coef_inverse_side_le_sqrt ht.1.le hsize
  have hZ : 1 ≤ Z := by
    have hh := hErr.trans (mul_le_mul_of_nonneg_left (add_le_add htθ (hinv.trans (sqrt_le_sqrt htθ))) hB.le)
    linarith only [(abs_le.mp (hh.trans hθ.le)).1]
  have hroot : √t ≤ (b : ℝ) * r := by
    have H := coef_stop_sqrt_sched s hθ₁.2 (m + 1)
    rw [pow_succ, mul_comm ((b : ℝ) ^ m), mul_div_assoc] at H
    exact H
  have htr : t ≤ √t := by
    have h : √t ≤ 1 := sqrt_le_one.mpr ht.2
    nlinarith only [sq_sqrt ht.1.le, mul_nonneg (sqrt_nonneg t) (sub_nonneg.mpr h)]
  have hErr' : |Z - 2| ≤ 2 * b * B * r :=
    hErr.trans ((mul_le_mul_of_nonneg_left (show t + (N : ℝ)⁻¹ ≤ 2 * b * r by
      linarith only [htr, hinv, hroot]) hB.le).trans_eq (by ring))
  have hP : |P - G| ≤ A * r := hproj Q M hQ hθ₁.2 s m hm ν hν
  have hG : |G| ≤ U := hM m ν hν
  have hνpos : 0 < ν := by linarith [hν.1]
  have hν₃ : ν ^ 3 ≤ 8 := (pow_le_pow_left₀ hνpos.le hν.2 3).trans_eq (by norm_num)
  have hZ₀ : 0 < Z := zero_lt_one.trans_le hZ
  change |betaPrimeCoef b m N ν (s.sched m) / ν - 3 * ν ^ 3 * G| ≤ _
  rw [betaPrimeCoef, ← s.sched_succ (NeZero.ne b)]
  change |(6 * ν ^ 4 * P / Z) / ν - 3 * ν ^ 3 * G| ≤ _
  rw [show (6 * ν ^ 4 * P / Z) / ν - 3 * ν ^ 3 * G =
    (3 * ν ^ 3 / Z) * (2 * (P - G) - G * (Z - 2)) by field_simp [hνpos.ne', hZ₀.ne']; ring]
  rw [abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hsmall : 3 * ν ^ 3 / Z ≤ 24 := (div_le_self (by positivity) hZ).trans (by linarith only [hν₃])
  refine (mul_le_mul hsmall (add_le_add (mul_le_mul_of_nonneg_left hP (by norm_num))
    (mul_le_mul hG hErr' (abs_nonneg _) hU.le)) (by positivity) (by norm_num)).trans_eq (by ring)

end Phi44.Proofs
