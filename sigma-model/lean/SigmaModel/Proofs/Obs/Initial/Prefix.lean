module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import SigmaModel.Proofs.Bg.Polymer.Count.Tour
public import SigmaModel.Proofs.Obs.Initial.SquareIdentity
public import SigmaModel.Proofs.Obs.Initial.SquareCounting

/-!
# InitialPrefix (paper L1096–L1103)

Scale estimates and the length-zero prefix.
Adapted from an earlier version in this project.
-/

@[expose] public section

open MeasureTheory
open scoped Classical

namespace SigmaModel.InitialSquare

variable {n l : ℕ}

/-! ### Scales -/

theorem scales {R P : ℝ} (hR : 0 < R) (hP : 1 ≤ P) : ∃ X₀ : ℝ, 1 < X₀ ∧ ∀ X, X₀ ≤ X →
    0 < Real.log X ^ P / √X ∧ 13 ≤ ⌈Real.log X ^ 2⌉₊ ∧
    R * Real.log (2 / (Real.log X ^ P / √X)) + 2 ≤ (⌈Real.log X ^ 2⌉₊ : ℝ) ∧
    2 * ((deg ⌈Real.log X ^ 2⌉₊ : ℝ) ^ 2 * Real.exp (11520 - 7 / 16 * (Real.log X ^ P) ^ 2)) ≤
      Real.exp (-(Real.log X ^ P) ^ (1 / 4 : ℝ)) := by
  refine ⟨Real.exp (max 400 (R + 2)), by simp, fun X hX => ?_⟩
  have hX0 : 0 < X := (Real.exp_pos _).trans_le hX
  set t := Real.log X with ht
  have ht1 : max 400 (R + 2) ≤ t := by rwa [ht, Real.le_log_iff_exp_le hX0]
  have ht40 : 400 ≤ t := (le_max_left _ _).trans ht1
  have htR : R + 2 ≤ t := (le_max_right _ _).trans ht1
  set p := t ^ P with hp
  have hpt : t ≤ p := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ t) hP
    rwa [Real.rpow_one] at this
  have hp0 : 0 < p := by linarith
  have hM1 : t ^ 2 ≤ (⌈t ^ 2⌉₊ : ℝ) := Nat.le_ceil _
  have hM2 : (⌈t ^ 2⌉₊ : ℝ) < t ^ 2 + 1 := Nat.ceil_lt_add_one (sq_nonneg _)
  refine ⟨div_pos hp0 (Real.sqrt_pos.mpr hX0), ?_, ?_, ?_⟩
  · have : (13 : ℝ) ≤ (⌈t ^ 2⌉₊ : ℝ) := by nlinarith
    exact_mod_cast this
  · have h1 : Real.log (2 / (p / √X)) ≤ 1 + t / 2 := by
      rw [Real.log_div (by norm_num) (by positivity), Real.log_div hp0.ne' (by positivity),
        Real.log_sqrt hX0.le]
      have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have h3 : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hR.le
    nlinarith
  · have h1 : p ^ (1 / 4 : ℝ) ≤ p := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ p) (by norm_num : (1 / 4 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
    have h2 : 4 * t ^ 2 + 9 ≤ 17 * Real.exp t := by
      have := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ t)
      nlinarith
    have h3 : (deg ⌈t ^ 2⌉₊ : ℝ) ≤ 2 * (17 * Real.exp t) ^ 2 := by
      unfold deg; push_cast
      have : 4 * (⌈t ^ 2⌉₊ : ℝ) + 5 ≤ 17 * Real.exp t := by linarith
      gcongr
    have h4 : (668168 : ℝ) ≤ Real.exp 20 := by
      have h5 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (668168 : ℝ) ≤ 2 ^ 20 := by norm_num
        _ ≤ Real.exp 1 ^ 20 := by gcongr
        _ = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
    calc 2 * ((deg ⌈t ^ 2⌉₊ : ℝ) ^ 2 * Real.exp (11520 - 7 / 16 * p ^ 2))
        ≤ 2 * ((2 * (17 * Real.exp t) ^ 2) ^ 2 * Real.exp (11520 - 7 / 16 * p ^ 2)) := by gcongr
      _ = 668168 * (Real.exp t ^ 4 * Real.exp (11520 - 7 / 16 * p ^ 2)) := by ring
      _ ≤ Real.exp 20 * (Real.exp t ^ 4 * Real.exp (11520 - 7 / 16 * p ^ 2)) := by gcongr
      _ = Real.exp (20 + (4 * t + (11520 - 7 / 16 * p ^ 2))) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; norm_num
      _ ≤ Real.exp (-p ^ (1 / 4 : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          nlinarith

theorem stepH_le {L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) {H β : ℝ} (hH : 1 ≤ H) (hβ : H ≤ β) :
    stepH n L H (gridTop n L H β) ≤ β := by
  have hn' : (0 : ℝ) < (n : ℝ) - 2 := by have : (3 : ℝ) ≤ n := by exact_mod_cast hn
                                         linarith
  have hlogL : 0 < Real.log L := Real.log_pos (by exact_mod_cast hL)
  have hlog : Real.log H ≤ Real.log β := Real.log_le_log (by linarith) hβ
  have hpi : 0 < 2 * Real.pi := by positivity
  have hcrit : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have hmono : logLength n H ≤ logLength n β :=
    (logLength_strictMonoOn hn).monotoneOn (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by
      linarith)) hβ
  have hfl : (gridTop n L H β : ℝ) ≤ (logLength n β - logLength n H) / Real.log L :=
    Nat.floor_le (div_nonneg (by linarith) hlogL.le)
  rw [le_div_iff₀ hlogL] at hfl
  have h1 : ((n : ℝ) - 2) * (logLength n β - logLength n H) =
      2 * Real.pi * (β - H) - (Real.log β - Real.log H) := by
    unfold logLength; field_simp; ring
  have h2 : stiffGamma n L * gridTop n L H β ≤ β - H := by
    unfold stiffGamma
    rw [div_mul_eq_mul_div, div_le_iff₀ hpi]
    nlinarith [mul_le_mul_of_nonneg_left hfl hn'.le]
  unfold stepH; linarith

theorem stepH_ge {L : ℕ} (hn : 3 ≤ n) (H : ℝ) (k : ℕ) : H ≤ stepH n L H k := by
  have hn' : (0 : ℝ) ≤ (n : ℝ) - 2 := by have : (3 : ℝ) ≤ n := by exact_mod_cast hn
                                         linarith
  have : 0 ≤ stiffGamma n L * k := by
    unfold stiffGamma
    exact mul_nonneg (div_nonneg (mul_nonneg hn' (Real.log_natCast_nonneg L)) (by positivity))
      (Nat.cast_nonneg k)
  unfold stepH; linarith

/-! ### Level zero -/

theorem zero_regular {M : ℕ} (hM : 0 < M) (u s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    SmoothFamily.IsRegular (0 : SmoothFamily n l) M u s δ where
  scale_pos := hM
  supp o P X h := absurd rfl h
  isLocal o P X := fun _ _ _ => rfl
  invariant o P X g q := rfl
  smooth o P X q hq m A := contDiffAt_const
  bound := by
    refine ⟨0, fun o P X => ⟨0, by simp, fun m hm q hq A hA => ?_⟩, fun o S => by simpa using hδ⟩
    have : (fun z : Fin m → ℝ => (0 : SmoothFamily n l) o P X (rotateBy A z q)) = fun _ => 0 := rfl
    rw [this, iteratedFDeriv_fun_zero]; simp

/-- **u.s45.initial**: level zero lies in the class. `IsRegularPrefix` holds for `j = 0`, with zero
  polynomials, zero
volume scalar and no smooth errors, on every side `R ≥ 13 M`, with one bulk family for all sides,
  for all spins. The only
hypothesis on the edge kernel at level zero is the choice `𝖤_0 = √(1-c₀) I` of L1097. -/
theorem level_zero (hT : SigmaModel.Bg.SupportTour.Stmt.{0}) (hC : SigmaModel.Bg.TourCount.Stmt.{0})
    (hn : 3 ≤ n) {L : ℕ} [NeZero L] (hL : 2 ≤ L) (φ : ℝ → ℝ) (G : StepGeometry)
    (hpos : 0 < G.dStar ∧ G.dStar < G.c₀ / 16 ∧ 0 < G.rStar) (hc : G.c₀ ≤ 1)
    (hE : ∀ y μ ν, G.edge 0 y μ ν = if y = 0 ∧ μ = ν then √(1 - G.c₀) else 0) {P : ℝ} (hP : 1 ≤ P)
      (Dlog : ℝ) :
    ∃ H₀ : ℝ, 1 < H₀ ∧ ∀ H β : ℝ, H₀ ≤ H → H ≤ β → ∃ Y₀ : BulkData n,
      ∀ (a : ℕ → PolyCoef) (b : ℕ → ℝ) (Y : ℕ → BulkData n), a 0 = 0 → b 0 = β → Y 0 = Y₀ →
        ∀ R : ℕ, 13 * (stepM n L H (gridTop n L H β) : ℝ) ≤ R →
          IsRegularPrefix φ L G a H P Dlog β (gridTop n L H β) b Y 0 R := by
  obtain ⟨H₀, hH1, hsc⟩ := scales hpos.2.2 hP
  refine ⟨H₀, hH1, fun H β hH hβ => ?_⟩
  set N := gridTop n L H β with hN
  set X := stepH n L H N with hX
  have hXH : H ≤ X := stepH_ge hn H N
  have hXβ : X ≤ β := stepH_le hn hL (by linarith) hβ
  obtain ⟨hu, hM, hlog, hκ⟩ := hsc X (hH.trans hXH)
  have hX0 : 0 < X := by linarith
  have hβ0 : 0 < β := by linarith
  set M := stepM n L H N with hMdef
  set u := stepU n L H P N with hudef
  have hM13 : 13 ≤ M := hM
  have hlog' : G.rStar * Real.log (2 / u) + 2 ≤ (M : ℝ) := hlog
  have hδ : 0 ≤ stepDelta n L H Dlog N :=
    div_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _) (pow_nonneg hX0.le _)
  have hbu : (Real.log X ^ P) ^ 2 ≤ β * u ^ 2 := by
    have : u ^ 2 = (Real.log X ^ P) ^ 2 / X := by
      rw [hudef, stepU, div_pow, Real.sq_sqrt hX0.le]; rfl
    rw [this, mul_div_assoc', le_div_iff₀ hX0]
    nlinarith [sq_nonneg (Real.log X ^ P)]
  have hκ' : 2 * ((deg M : ℝ) ^ 2 * Real.exp (11520 - β * (7 / 16 * u ^ 2))) ≤ stepW n L H P N := by
    refine le_trans ?_ hκ
    have : Real.exp (11520 - β * (7 / 16 * u ^ 2)) ≤ Real.exp (11520 - 7 / 16 * (Real.log X ^ P) ^
      2) :=
      Real.exp_le_exp.mpr (by linarith)
    change 2 * ((deg M : ℝ) ^ 2 * _) ≤ 2 * ((deg M : ℝ) ^ 2 * _)
    gcongr
  have hw1 : stepW n L H P N ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg (Real.rpow_nonneg (Real.log_nonneg (by
      linarith)) _) _))
  have hreg : ∀ l : ℕ, (weight (n := n) (l := l) G M β u).IsRegular M u 64 (stepW n L H P N) := fun
    l =>
    weight_regular hT hC G hpos.1 hpos.2.1 hc (by omega) hu hβ0 hw1 hκ'
  refine ⟨⟨0, 0, weight G M β u⟩, fun a b Y ha hb hY R hR => ?_⟩
  have hR' : 13 * M ≤ R := by exact_mod_cast hR
  refine ⟨Nat.zero_le _, by rw [pow_zero]; omega, by simp, fun i hi => ?_⟩
  obtain rfl : i = 0 := by omega
  rw [Nat.sub_zero, ha, hY]
  refine ⟨⟨zero_regular (by omega) _ _ hδ, hreg 0, fun t o Q J q => ⟨rfl, weight_sym G β u
    (sym_translate t) Q J q⟩,
    fun g o Q J q => ⟨rfl, weight_sym G β u (sym_square g) Q J q⟩, fun o Q J e v h => ⟨rfl, ?_⟩⟩,
      ?_⟩
  · change iteratedDeriv 2 (fun _ : ℝ => (0 : ℝ)) 0 = 0
    simp
  · intro w _ hw
    rw [pow_zero, one_mul] at hw
    subst hw
    refine ⟨0, weight G M β u, zero_regular (by omega) _ _ hδ, hreg w, fun Q J hQ hJ q => ⟨fun _ _
      => rfl, ?_⟩, fun V => ?_⟩
    · exact weight_agree G hpos.2.2 hu hlog' (by omega) β hQ hJ q
    · rw [hb]
      exact density_identity G hc hpos.2.2 hu hE hlog' β V _

end SigmaModel.InitialSquare

namespace SigmaModel

/-- The level-zero prefix (L1096–L1103). -/
theorem InitialPrefix.proof : InitialPrefix.Stmt :=
  fun _ _ _ φ S _ D hn hL hpos hc hE hP =>
    InitialSquare.level_zero Bg.SupportTour.proof Bg.TourCount.proof hn hL φ S hpos hc hE hP D

end SigmaModel
