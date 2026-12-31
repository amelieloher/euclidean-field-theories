module

public import Phi44.Statements.S1011.TwoTori
public import Phi44.Statements.S7.ConsecutiveLevels
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S8a.Step
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S8b.Coefficients
import Phi44.Proofs.S1011.Tori.Matrices
import Phi44.Proofs.S1011.Tori.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Lemma 11.5, the comparison of two tuned tori at matched levels (paper lines 3600–3634). -/

open Filter
open scoped Matrix Topology

namespace Phi44.Proofs

private theorem tori_transportWindow {b m N P : ℕ} [NeZero b] [NeZero N] [NeZero P]
    (e : N = P) {H : TorusField N → ℝ} {cst : AdmConstants} {t K W g a ν r x : ℝ}
    (h : InWindow b m N cst t K W g a H ν r x) :
    InWindow b m P cst t K W g a (transportEnergy e H) ν r x := by
  subst P
  have he : transportEnergy rfl H = H := by
    funext φ
    congr 1
  rwa [he]

private theorem tori_sched_le {b M i : ℕ} {θ : ℝ} (hb : (1 : ℝ) ≤ b) (hθ : 0 ≤ θ)
    (hi : i ≤ M) : schedAt b M θ i ≤ θ := by
  unfold schedAt
  have he : 2 * ((i : ℤ) - M) ≤ 0 := by omega
  exact mul_le_of_le_one_right hθ (zpow_le_one_of_nonpos₀ hb he)

private theorem tori_transportCovBound {b i N N' : ℕ} [NeZero b] [NeZero N] [NeZero N']
    (h : N = N') (ν t C ρ : ℝ)
    (hbound : ∀ x y : TorusSite N',
      |(refCov b i N' ν t)⁻¹ x y - (refCov b (i - 1) N' ν t)⁻¹ x y| ≤
        C * Real.exp (-ρ * torusDist x y)) :
    ∀ x y : TorusSite N,
      |(refCov b i N ν t)⁻¹ x y - (refCov b (i - 1) N ν t)⁻¹ x y| ≤
        C * Real.exp (-ρ * torusDist x y) := by
  subst N'
  exact hbound

private theorem tori_absIncrement {v w B x E : ℝ}
    (h : |w - (v + B * x ^ 2)| ≤ E) : |w - v| ≤ E + |B| * x ^ 2 := by
  rw [show w - v = (w - (v + B * x ^ 2)) + B * x ^ 2 by ring]
  exact (abs_add_le ..).trans (add_le_add h (by rw [abs_mul, abs_of_nonneg (sq_nonneg x)]))

private theorem tori_weighted_bound {a x y w S U E R L z d : ℝ}
    (ha : a ≤ 4 * S * x ^ 2 * y + 4 * U * x ^ 3 + 4 * E * w)
    (hxy : x ^ 2 * y ≤ R ^ 3 * z ^ 3) (hx : x ^ 3 ≤ R ^ 3 * z ^ 3)
    (hw : w ≤ L * (z ^ 3 + d)) (hS : 0 ≤ S) (hU : 0 ≤ U) (hE : 0 ≤ E)
    (hR : 0 ≤ R) (hz : 0 ≤ z) (hd : 0 ≤ d) :
    a ≤ (4 * (S + U + E) * R ^ 3 + 4 * E * (L + 1)) * (z ^ 3 + d) := by
  have htail : z ^ 3 ≤ z ^ 3 + d := le_add_of_nonneg_right hd
  have hp := mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ 4 * (S + U + E) * R ^ 3)
  nlinarith only [ha, mul_le_mul_of_nonneg_left hxy (by positivity : 0 ≤ 4 * S),
    mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 4 * U),
    mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 4 * E), hp,
    mul_nonneg (by positivity : 0 ≤ 4 * E * R ^ 3) (pow_nonneg hz 3),
    mul_nonneg (by positivity : 0 ≤ 4 * E) (add_nonneg (pow_nonneg hz 3) hd)]

private theorem tori_add_weighted_bounds {a b d B R F P C z t : ℝ}
    (ha : a ≤ P * (z ^ 3 + t)) (hb : b ≤ P * (z ^ 3 + t))
    (hd : d ≤ 8 * R * F * z ^ 3) (hz : 0 ≤ z) (ht : 0 ≤ t) (hR : 0 ≤ R) (hF : 0 ≤ F)
    (hC : 2 * P + |B| * (8 * R * F) ≤ C) : a + b + |B| * d ≤ C * (z ^ 3 + t) := by
  have h := mul_le_mul_of_nonneg_left hd (abs_nonneg B)
  nlinarith only [ha, hb, h, mul_le_mul_of_nonneg_right hC (add_nonneg (pow_nonneg hz 3) ht),
    mul_nonneg (by positivity : 0 ≤ |B| * (8 * R * F)) ht]

private theorem tori_flowComparison (D : TunedSetup) (hb : 3 ≤ D.b)
    {ct Ct S U E B c cc Cmat : ℝ} (hct : 0 < ct) (hCt : 0 < Ct) (hS : 0 ≤ S)
    (hU : 0 ≤ U) (hE : 0 ≤ E) (hcc : 0 < cc) (hc_le : c ≤ cc) (hCmat : 0 < Cmat) :
    ∃ C > (0 : ℝ), Cmat ≤ C ∧ ∀ {g : ℝ}, 0 < g → g ≤ 1 → ∀ T : TunedFlow D g,
      (∀ (N : ℕ), 1 ≤ N →
        (∀ j ≤ N, ct / (g⁻¹ + j) ≤ T.coup N j ∧ T.coup N j ≤ Ct / (g⁻¹ + j) ∧
          T.coup N j ∈ Set.Icc (0 : ℝ) 1 ∧ T.nu N j ∈ Set.Icc (0 : ℝ) 2) ∧
        ∀ j < N,
          let x := T.coup N j
          let y := T.coup N (j + 1)
          let v := T.nu N j
          let w := T.nu N (j + 1)
          |w - v| + |y - x| ≤ S * x ^ 2 ∧
          |w ^ 2 * y - v ^ 2 * x + B * (v ^ 2 * x ^ 2)| ≤
            4 * S * x ^ 2 * y + 4 * U * x ^ 3 + 4 * E * ((((D.b : ℝ) ^ j) ^ (-cc) + ((D.b : ℝ) ^ j / (D.b : ℝ) ^ N) ^ cc) * x ^ 2)) →
      ∀ m : ℕ, 1 ≤ m → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
        2 * m + 1 < M ∧
        (∀ i, 1 ≤ i → i ≤ 2 * m →
          |T.nu M i - primeNu T M i| + |T.coup M i - primeG T M i| ≤
            C * (T.coup M i ^ 2 + T.coup M m ^ 3)) ∧
        ∀ i, m ≤ i → i ≤ 2 * m →
          T.coup M i ≤ C * T.coup M m ∧
          |T.nu M i - T.nu M m| ≤ C * T.coup M m ∧
          |twoToriQ T M i| ≤ C * T.coup M m ^ 2 ∧
          |twoToriQ T M (i + 1) - twoToriQ T M i| ≤ C * (T.coup M m ^ 3 + D.ell m ^ (-c)) := by
  let b := D.b
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  let R := 1 + 2 * Ct / ct
  let H := 1 + S * R ^ 2
  let F := H * (R ^ 2 + 1)
  let L := (b : ℝ) ^ cc + 1
  let P := 4 * (S + U + E) * R ^ 3 + 4 * E * (L + 1)
  let C := Cmat + H + R + S * R ^ 2 * Ct + 4 * F + 2 * P + |B| * (8 * R * F)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hSC : 0 ≤ S * R ^ 2 * Ct := by positivity
  have hBF : 0 ≤ |B| * (8 * R * F) := by positivity
  have hCH : H ≤ C := by dsimp only [C]; linarith only [hCmat, hR, hF, hP, hSC, hBF]
  have hCmatC : Cmat ≤ C := by dsimp only [C]; linarith only [hH, hR, hF, hP, hSC, hBF]
  refine ⟨C, hC, hCmatC, ?_⟩
  intro g hg₀ hg₁ T hdata m hm
  let z₀ : ℝ := ct / (g⁻¹ + m)
  have hz₀ : 0 < z₀ := by dsimp [z₀]; positivity
  let massRatio (M j : ℕ) : ℝ := ((b : ℝ) ^ j / (b : ℝ) ^ M) ^ cc
  let decay (j : ℕ) : ℝ := ((b : ℝ) ^ j) ^ (-cc)
  -- Line 3557: both depths are large enough for the finite collection of limits.
  have hshift : Tendsto (fun M : ℕ => M - 1) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (n + 1)] with M hM
    omega
  have hclose : ∀ᶠ M : ℕ in atTop, ∀ j : Fin (2 * m + 2),
      |T.nu M j - T.nu (M - 1) j| + |T.coup M j - T.coup (M - 1) j| ≤ z₀ ^ 3 := by
    refine eventually_all.mpr fun j => ?_
    have hν := ((T.tendsto_nu j).sub ((T.tendsto_nu j).comp hshift)).abs
    have hg' := ((T.tendsto_coup j).sub ((T.tendsto_coup j).comp hshift)).abs
    have ht := hν.add hg'
    simp only [sub_self, abs_zero, add_zero, Function.comp_apply] at ht
    exact (ht.eventually (Iio_mem_nhds (pow_pos hz₀ 3))).mono fun _ hz => hz.le
  have hratioLimit (j : ℕ) : Tendsto (fun M => massRatio M j) atTop (𝓝 0) := by
    have hb' : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
    have hi := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hb')
    have ht := (Real.continuous_rpow_const hcc.le).continuousAt.tendsto.comp
      (hi.const_mul ((b : ℝ) ^ j))
    simpa only [massRatio, Function.comp_def, mul_zero, Real.zero_rpow hcc.ne', div_eq_mul_inv] using ht
  have hsmall := (hratioLimit (2 * m + 1)).eventually (Iio_mem_nhds (pow_pos hz₀ 3))
  have hsmall' := ((hratioLimit (2 * m + 1)).comp hshift).eventually (Iio_mem_nhds (pow_pos hz₀ 3))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1
    ((eventually_ge_atTop (2 * m + 2)).and (hclose.and (hsmall.and hsmall')))
  refine ⟨M₀, fun M hM => ?_⟩
  obtain ⟨hdeep, hclose, hsmall, hsmall'⟩ := hM₀ M hM
  have hM₁ : 1 ≤ M := by omega
  have hM₂ : 1 ≤ M - 1 := by omega
  let z := T.coup M m
  have hzlo : z₀ ≤ z := ((hdata M hM₁).1 m (by omega)).1
  have hz : 0 ≤ z := hz₀.le.trans hzlo
  have hz₁ : z ≤ 1 := ((hdata M hM₁).1 m (by omega)).2.2.1.2
  have hzCube : z₀ ^ 3 ≤ z ^ 3 := pow_le_pow_left₀ hz₀.le hzlo _
  have hpow (j : ℕ) : 1 ≤ (b : ℝ) ^ j := one_le_pow₀ hb₁
  have hrel {N j k : ℕ} (hN : 1 ≤ N) (hj : j ≤ N) (hk : k ≤ M) (hjk : k ≤ j + 1) :
      T.coup N j ≤ R * T.coup M k := by
    have hi : (k : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast hjk
    have hgInv : 1 ≤ g⁻¹ := one_le_inv₀ hg₀ |>.2 hg₁
    have hj₀ : 0 < g⁻¹ + (j : ℝ) := by positivity
    have hk₀ : 0 < g⁻¹ + (k : ℝ) := by positivity
    have hden : g⁻¹ + (k : ℝ) ≤ 2 * (g⁻¹ + (j : ℝ)) := by
      linarith only [hi, hgInv, Nat.cast_nonneg (α := ℝ) j]
    calc
      _ ≤ Ct / (g⁻¹ + j) := ((hdata N hN).1 j hj).2.1
      _ ≤ 2 * Ct / (g⁻¹ + k) := by
        apply (div_le_div_iff₀ hj₀ hk₀).2
        nlinarith only [mul_le_mul_of_nonneg_left hden hCt.le]
      _ = (2 * Ct / ct) * (ct / (g⁻¹ + k)) := by field_simp
      _ ≤ (2 * Ct / ct) * T.coup M k :=
        mul_le_mul_of_nonneg_left ((hdata M hM₁).1 k hk).1 (by positivity)
      _ ≤ R * T.coup M k := mul_le_mul_of_nonneg_right (by dsimp [R]; linarith)
        (((hdata M hM₁).1 k hk).2.2.1.1)
  have hcstep (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 2 * m + 1) :
      |T.nu M i - primeNu T M i| + |T.coup M i - primeG T M i| ≤
        H * (T.coup M i ^ 2 + z ^ 3) := by
    have hcl := hclose ⟨i, by omega⟩
    change |T.nu M i - T.nu (M - 1) i| + |T.coup M i - T.coup (M - 1) i| ≤ z₀ ^ 3 at hcl
    have hst := ((hdata (M - 1) hM₂).2 (i - 1) (by omega)).1
    change |T.nu (M - 1) (i - 1 + 1) - T.nu (M - 1) (i - 1)| +
      |T.coup (M - 1) (i - 1 + 1) - T.coup (M - 1) (i - 1)| ≤
        S * T.coup (M - 1) (i - 1) ^ 2 at hst
    rw [show i - 1 + 1 = i by omega] at hst
    have hu := hrel hM₂ (j := i - 1) (k := i) (by omega) (by omega) (by omega)
    have hu₂ := pow_le_pow_left₀ (((hdata (M - 1) hM₂).1 (i - 1) (by omega)).2.2.1.1) hu 2
    have hx : 0 ≤ T.coup M i := ((hdata M hM₁).1 i (by omega)).2.2.1.1
    unfold primeNu primeG
    calc
      _ ≤ (|T.nu M i - T.nu (M - 1) i| + |T.coup M i - T.coup (M - 1) i|) +
          (|T.nu (M - 1) i - T.nu (M - 1) (i - 1)| +
            |T.coup (M - 1) i - T.coup (M - 1) (i - 1)|) := by
        linarith only [abs_sub_le (T.nu M i) (T.nu (M - 1) i) (T.nu (M - 1) (i - 1)),
          abs_sub_le (T.coup M i) (T.coup (M - 1) i) (T.coup (M - 1) (i - 1))]
      _ ≤ _ := by
        dsimp only [H]
        nlinarith only [hcl, hst, hzCube, mul_le_mul_of_nonneg_left hu₂ hS, sq_nonneg (T.coup M i),
          mul_nonneg (mul_nonneg hS (sq_nonneg R)) (pow_nonneg hz 3)]
  have hrelz (N j : ℕ) (hN : 1 ≤ N) (hj : j ≤ N) (hmj : m ≤ j + 1) :
      T.coup N j ≤ R * z := hrel hN hj (by omega) hmj
  have hnuSum (i : ℕ) (hi : m ≤ i) (hi' : i ≤ 2 * m) :
      |T.nu M i - T.nu M m| ≤ (i - m : ℕ) * (S * (R * z) ^ 2) := by
    induction i, hi using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      have hstep := (((hdata M hM₁).2 i (by omega)).1)
      have hsize := hrelz M i hM₁ (by omega) (by omega)
      have hi₀ := ((hdata M hM₁).1 i (by omega)).2.2.1.1
      have hsq := pow_le_pow_left₀ hi₀ hsize 2
      have htri := abs_sub_le (T.nu M (i + 1)) (T.nu M i) (T.nu M m)
      rw [show i + 1 - m = (i - m) + 1 by omega, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith only [hstep, htri, ih (by omega), mul_le_mul_of_nonneg_left hsq hS,
        abs_nonneg (T.coup M (i + 1) - T.coup M i)]
  have hdenz : (m : ℝ) * z ≤ Ct := by
    have hzup := ((hdata M hM₁).1 m (by omega)).2.1
    have hh := (le_div_iff₀ (by positivity : 0 < g⁻¹ + (m : ℝ))).1 hzup
    nlinarith only [hh, mul_nonneg hz (inv_nonneg.mpr hg₀.le)]
  have hdecayMono {j k : ℕ} (hjk : j ≤ k) : decay k ≤ decay j := by
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (pow_le_pow_right₀ hb₁ hjk) (neg_nonpos.mpr hcc.le)
  have hdecayPrime : decay (m - 1) = (b : ℝ) ^ cc * decay m := by
    dsimp [decay]
    rw [show m = (m - 1) + 1 by omega, pow_succ, Real.mul_rpow (by positivity) (by positivity),
      Real.rpow_neg (by positivity : 0 ≤ (b : ℝ)) cc]
    rw [show m - 1 + 1 - 1 = m - 1 by omega]
    field_simp [Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < b) cc |>.ne']
  have hratioMono (N : ℕ) {j k : ℕ} (hjk : j ≤ k) : massRatio N j ≤ massRatio N k :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ hb₁ hjk) (by positivity)) hcc.le
  have hdecayC : decay m ≤ D.ell m ^ (-c) :=
    Real.rpow_le_rpow_of_exponent_le (hpow m) (neg_le_neg hc_le)
  have hweightedBound (N j : ℕ) (hN : 1 ≤ N) (hj : j < N) (hjm : m - 1 ≤ j)
      (hmass : massRatio N j ≤ z ^ 3) :
      |T.nu N (j + 1) ^ 2 * T.coup N (j + 1) - T.nu N j ^ 2 * T.coup N j +
        B * (T.nu N j ^ 2 * T.coup N j ^ 2)| ≤ P * (z ^ 3 + D.ell m ^ (-c)) := by
    have hst := ((hdata N hN).2 j hj).2
    have hx := ((hdata N hN).1 j hj.le).2.2.1
    have hy := ((hdata N hN).1 (j + 1) hj).2.2.1
    have hxb := hrelz N j hN hj.le (by omega)
    have hyb := hrelz N (j + 1) hN hj (by omega)
    have hx₂ := pow_le_pow_left₀ hx.1 hxb 2
    have p₁ : T.coup N j ^ 2 * T.coup N (j + 1) ≤ R ^ 3 * z ^ 3 := by
      calc
        _ ≤ (R * z) ^ 2 * (R * z) := mul_le_mul hx₂ hyb hy.1 (sq_nonneg _)
        _ = _ := by ring
    have p₂ : T.coup N j ^ 3 ≤ R ^ 3 * z ^ 3 := (pow_le_pow_left₀ hx.1 hxb 3).trans_eq (by ring)
    have pe : decay j + massRatio N j ≤ L * (z ^ 3 + D.ell m ^ (-c)) := by
      have hd := hdecayMono hjm
      rw [hdecayPrime] at hd
      have hbcc : 0 ≤ (b : ℝ) ^ cc := by positivity
      have hd₀ : 0 ≤ D.ell m ^ (-c) := by unfold TunedSetup.ell; positivity
      dsimp only [L]
      nlinarith only [hd, hmass, mul_le_mul_of_nonneg_left hdecayC hbcc,
        mul_nonneg hbcc (pow_nonneg hz 3), hd₀]
    have px : T.coup N j ^ 2 ≤ 1 := by simpa only [one_pow] using (sq_le_sq₀ hx.1 zero_le_one).2 hx.2
    have p₃ := (mul_le_of_le_one_right
      (show 0 ≤ decay j + massRatio N j by dsimp [decay, massRatio]; positivity) px).trans pe
    have hd₀ : 0 ≤ D.ell m ^ (-c) := by unfold TunedSetup.ell; positivity
    exact tori_weighted_bound hst p₁ p₂ p₃ hS hU hE hR hz hd₀
  refine ⟨by omega, ?_, ?_⟩
  · intro i hi hi'
    exact (hcstep i hi (by omega)).trans (mul_le_mul_of_nonneg_right hCH (by positivity))
  · intro i hi hi'
    have hxi := hrelz M i hM₁ (by omega) (by omega)
    have hxip := hrelz (M - 1) (i - 1) hM₂ (by omega) (by omega)
    have hni := (hdata M hM₁).1 i (by omega)
    have hnip := (hdata (M - 1) hM₂).1 (i - 1) (by omega)
    have hcoord := hcstep i (by omega) (by omega)
    have hclose' : |T.nu M i - primeNu T M i| + |T.coup M i - primeG T M i| ≤ F * z ^ 2 := by
      have hh := pow_le_pow_left₀ hni.2.2.1.1 hxi 2
      have hh' : z ^ 3 ≤ z ^ 2 := by rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) hz₁
      exact hcoord.trans ((mul_le_mul_of_nonneg_left (add_le_add hh hh') hH).trans_eq (by dsimp [F]; ring))
    have hsize : R ≤ C := by dsimp only [C]; linarith only [hCmat, hH, hF, hP, hSC, hBF]
    have hsumC : S * R ^ 2 * Ct ≤ C := by dsimp only [C]; linarith only [hCmat, hH, hR, hF, hP, hBF]
    have hqC : 4 * F ≤ C := by dsimp only [C]; linarith only [hCmat, hH, hR, hP, hSC, hBF]
    refine ⟨hxi.trans (mul_le_mul_of_nonneg_right hsize hz), ?_, ?_, ?_⟩
    · have hcount : ((i - m : ℕ) : ℝ) ≤ m := by exact_mod_cast (show i - m ≤ m by omega)
      calc
        _ ≤ ((i - m : ℕ) : ℝ) * (S * (R * z) ^ 2) := hnuSum i hi hi'
        _ ≤ (m : ℝ) * (S * (R * z) ^ 2) := mul_le_mul_of_nonneg_right hcount (by positivity)
        _ = S * R ^ 2 * ((m : ℝ) * z) * z := by ring
        _ ≤ S * R ^ 2 * Ct * z := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdenz (by positivity)) hz
        _ ≤ C * z := mul_le_mul_of_nonneg_right hsumC hz
    · unfold twoToriQ
      exact (tori_weightedDifference hni.2.2.2 hnip.2.2.2 hnip.2.2.1).trans
        ((mul_le_mul_of_nonneg_left hclose' (by norm_num)).trans
          ((by ring : 4 * (F * z ^ 2) = (4 * F) * z ^ 2).le.trans
            (mul_le_mul_of_nonneg_right hqC (sq_nonneg _))))
    · have hA' := hweightedBound M i hM₁ (by omega) (by omega)
        ((hratioMono M (show i ≤ 2 * m + 1 by omega)).trans (hsmall.le.trans hzCube))
      have hB' := hweightedBound (M - 1) (i - 1) hM₂ (by omega) (by omega)
        ((hratioMono (M - 1) (show i - 1 ≤ 2 * m + 1 by omega)).trans (hsmall'.le.trans hzCube))
      rw [show i - 1 + 1 = i by omega] at hB'
      have hleading := tori_weightedSquareDifference hni.2.2.2 hnip.2.2.2
        hni.2.2.1 hnip.2.2.1 hz hR hxi hxip hclose'
      have htri (u v p q : ℝ) : |u - v| ≤ |u + B * p| + |v + B * q| + |B| * |p - q| := by
        rw [show u - v = ((u + B * p) - (v + B * q)) - B * (p - q) by ring]
        exact (abs_sub ..).trans (add_le_add (abs_sub ..) (by rw [abs_mul]))
      unfold twoToriQ primeNu primeG
      rw [Nat.add_sub_cancel]
      rw [show T.nu M (i + 1) ^ 2 * T.coup M (i + 1) - T.nu (M - 1) i ^ 2 * T.coup (M - 1) i -
          (T.nu M i ^ 2 * T.coup M i - T.nu (M - 1) (i - 1) ^ 2 * T.coup (M - 1) (i - 1)) =
          (T.nu M (i + 1) ^ 2 * T.coup M (i + 1) - T.nu M i ^ 2 * T.coup M i) -
          (T.nu (M - 1) i ^ 2 * T.coup (M - 1) i -
            T.nu (M - 1) (i - 1) ^ 2 * T.coup (M - 1) (i - 1)) by ring]
      refine (htri _ _ (T.nu M i ^ 2 * T.coup M i ^ 2)
        (T.nu (M - 1) (i - 1) ^ 2 * T.coup (M - 1) (i - 1) ^ 2)).trans ?_
      have hd₀ : 0 ≤ D.ell m ^ (-c) := by unfold TunedSetup.ell; positivity
      have hc' : 2 * P + |B| * (8 * R * F) ≤ C := by
        dsimp only [C]
        linarith only [hCmat, hH, hR, hF, mul_nonneg (mul_nonneg hS (sq_nonneg R)) hCt.le]
      exact tori_add_weighted_bounds hA' hB' hleading hz hd₀ hR hF hc'

/-- The comparison of consecutive tuned depths through their matched levels. -/
public theorem twoToriSameLevels_of (h1 : Phi44.TunedMass.Stmt) (h2 : Phi44.OneStep.partA.Stmt)
    (h3 : Phi44.OneStep.partB.Stmt) (h4 : Phi44.FlowCoefficients.Stmt)
    (h5 : Phi44.ConsecutiveLevels.Stmt) (h6 : Phi44.GaussianReference.Stmt) :
    Phi44.TwoToriSameLevels.Stmt := by
  obtain ⟨cm, hcm, ρ₀, hρ₀, hmat⟩ := tori_matrixBounds h5 h6
  unfold TunedMass.Stmt at h1
  unfold OneStep.partA.Stmt at h2
  unfold OneStep.partB.Stmt at h3
  unfold FlowCoefficients.Stmt at h4
  -- Section 7 constants preceding the rate and block size.
  obtain ⟨ϱ, h1, h2, h3⟩ := (h1.and (h2.and h3)).exists
  obtain ⟨κ, h1, h2, h3⟩ := (h1.and (h2.and h3)).exists
  obtain ⟨δ, h1, h2, h3⟩ := (h1.and (h2.and h3)).exists
  obtain ⟨Λ, h1, h2, h3⟩ := (h1.and (h2.and h3)).exists
  unfold TwoToriSameLevels.Stmt TunedSetup.Eventually
  filter_upwards [h1, h2, h3, h4, Ioc_mem_nhdsGT hρ₀] with ρ h1 h2 h3 h4 hρ
  refine Eventually.of_forall fun kap => ?_
  filter_upwards [h1, h2, h3, h4, eventually_ge_atTop (3 : ℕ)] with b h1 h2 h3 h4 hb
  intro bpos hodd
  let : NeZero b := ⟨bpos.ne'⟩
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  obtain ⟨Cmat, hCmat, hmat⟩ := hmat ρ hρ b hb hodd
  obtain ⟨C₀, hC₀, h2⟩ := h2 hodd
  filter_upwards [h1 hodd, h2, h3 hodd, h4 hodd, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with
    θ h1 h2 h3 h4 hθ
  obtain ⟨Λ', h1, h2, h3⟩ := (h1.and (h2.and h3)).exists
  obtain ⟨ς, h1, h2, h3⟩ := (h1.and (h2.and h3)).exists
  intro Q Qpos hratio
  let : NeZero Q := ⟨Qpos.ne'⟩
  obtain ⟨K, h1, hK⟩ := ((h1 Q hratio).and (eventually_gt_atTop (0 : ℝ))).exists
  obtain ⟨ct, hct, Ct, hCt, h1⟩ := h1
  obtain ⟨cc, hcc, E, hE, hcoef⟩ := h4 Q hratio
  obtain ⟨_, _, h2⟩ := h2 Q hratio
  obtain ⟨A, hA, h2⟩ := h2 K hK 1 le_rfl
  have h3 := h3 Q hratio K hK 1 le_rfl
  have hW : Tendsto (fun W : ℝ => Ct * W) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hCt).2 tendsto_id
  filter_upwards [h1] with Cbar h1
  filter_upwards [h1, hW.eventually h2, hW.eventually h3, eventually_ge_atTop (0 : ℝ)] with
    W h1 h2 h3 hW₀
  obtain ⟨_, _, h2⟩ := h2
  obtain ⟨U, hU, h3⟩ := h3
  let D : TunedSetup := ⟨kap, b, θ, Q, Cbar, W, bpos, Qpos⟩
  let B : ℝ := 9 * Real.log b / (8 * Real.pi ^ 2)
  let c := min cm cc
  let S := A * (1 + Ct * W) + C₀ * (Ct * W) + U + |B| + 2 * E
  have hc : 0 < c := lt_min hcm hcc
  have hS : 0 ≤ S := by dsimp [S]; positivity
  obtain ⟨C, hC, hCmatC, hflow⟩ :=
    tori_flowComparison D hb (B := B) hct hCt hS hU.le hE.le hcc (min_le_right cm cc) hCmat
  refine ⟨c, hc, C, hC, ?_⟩
  filter_upwards [h1, h2, h3, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with g h1 h2 h3 hg
  intro T m hm
  change TunedFlow D g at T
  have hg₀ : 0 < g := hg.1
  have hg₁ : g ≤ 1 := hg.2.trans (by norm_num)
  let massRatio (M j : ℕ) : ℝ := ((b : ℝ) ^ j / (b : ℝ) ^ M) ^ cc
  let decay (j : ℕ) : ℝ := ((b : ℝ) ^ j) ^ (-cc)
  have hdata (M : ℕ) (hM : 1 ≤ M) :
      (∀ j ≤ M, ct / (g⁻¹ + j) ≤ T.coup M j ∧ T.coup M j ≤ Ct / (g⁻¹ + j) ∧
        T.coup M j ∈ Set.Icc (0 : ℝ) 1 ∧ T.nu M j ∈ Set.Icc (0 : ℝ) 2) ∧
      ∀ j < M,
        let x := T.coup M j
        let y := T.coup M (j + 1)
        let v := T.nu M j
        let w := T.nu M (j + 1)
        |w - v| + |y - x| ≤ S * x ^ 2 ∧
        |w ^ 2 * y - v ^ 2 * x + B * (v ^ 2 * x ^ 2)| ≤
          4 * S * x ^ 2 * y + 4 * U * x ^ 3 + 4 * E * ((decay j + massRatio M j) * x ^ 2) := by
    let s := Stop.last b θ M hM hb hodd hratio.1
    obtain ⟨α, β, hα, hβ, huniq, hInfo⟩ := (h1 M s).2 (T.lam M) (T.isTunedMass M hM)
    obtain ⟨ν, rem, gm, hCoords⟩ := huniq.exists_isFlowCoords
    obtain ⟨rem', hTCoords⟩ := T.isFlowCoords M hM
    have hl : T.lam M ∈ Set.Ioo α β := ⟨hα, hβ⟩
    have hEq (j : ℕ) (hj : j ≤ M) :
        (ν j (T.lam M), rem j (T.lam M), gm j (T.lam M)) =
        (T.nu M j, rem' j (T.lam M), T.coup M j) :=
      (huniq j hj _ hl).unique (hCoords j hj _ hl) (hTCoords j hj _ (Set.mem_singleton _))
    have hν (j : ℕ) (hj : j ≤ M) : ν j (T.lam M) = T.nu M j := congrArg Prod.fst (hEq j hj)
    have hx (j : ℕ) (hj : j ≤ M) : gm j (T.lam M) = T.coup M j :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (hEq j hj)
    have hi := hInfo ν rem gm hCoords
    have hwin (j : ℕ) (hj : j ≤ M) := (hi.1 j hj).2.2.2 (T.lam M) hl
    have hxI (j : ℕ) (hj : j ≤ M) : gm j (T.lam M) ∈ Set.Icc (0 : ℝ) 1 := by
      have hw := (hwin j hj).2.2.2.2
      exact ⟨hw.1.le, hw.2.1.trans (by linarith only [hg.2])⟩
    have hvI (j : ℕ) (hj : j ≤ M) : ν j (T.lam M) ∈ Set.Icc (3 / 4 : ℝ) (5 / 4) := by
      have hw := abs_le.mp (hwin j hj).2.2.2.2.2.2.1
      exact ⟨by linarith only [hw.1], by linarith only [hw.2]⟩
    have hv₂ (j : ℕ) (hj : j ≤ M) : ν j (T.lam M) ∈ Set.Icc (0 : ℝ) 2 :=
      ⟨(by norm_num : (0 : ℝ) ≤ 3 / 4).trans (hvI j hj).1,
        (hvI j hj).2.trans (by norm_num)⟩
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · obtain ⟨-, -, -, hlo, hup, -⟩ := hi.2.2.2.2 j hj
      simpa only [hx j hj, hν j hj] using
        (show _ ∧ _ ∧ _ ∧ _ from ⟨hlo, hup, hxI j hj, hv₂ j hj⟩)
    · let j₁ : j + 1 ≤ M := hj
      let x := gm j (T.lam M)
      let y := gm (j + 1) (T.lam M)
      let v := ν j (T.lam M)
      let w := ν (j + 1) (T.lam M)
      let t := s.sched j
      let N := levelSide Q b M (j + 1)
      let J := stepEnergy b Q M (T.lam M) g j
      have hwin' : InWindow b j (b * N) ⟨ϱ, ρ, κ * δ, δ, Λ, Λ', ς, θ⟩ t K (Ct * W) g 0 J v
          (rem j (T.lam M)) x := by
        dsimp only [J]
        rw [stepEnergy_eq b Q M (T.lam M) g j j₁]
        exact tori_transportWindow (levelSide_succ Q b M j j₁) (hwin j hj.le)
      have hnext : IsCoords b (j + 1) N θ (s.sched (j + 1)) (rgStep b N J) w (rem (j + 1) (T.lam M)) y := by
        rw [← flowEnergy_succ b Q M (T.lam M) g j j₁]
        exact hCoords (j + 1) j₁ _ hl
      have ha := (h2 M s j hj J v _ x 0 le_rfl (by simpa only [one_mul] using (hxI j hj.le).1) hwin')
      have hνstep := (ha.2.2.2.2.2.2.2 _ _ _ hnext).1
      have hbg := (h3 M s j hj J v _ x 0 le_rfl (by simpa only [one_mul] using (hxI j hj.le).1) hwin').2.2 _ _ _ hnext
      simp only [zero_mul, add_zero] at hbg
      have hβ := ((hcoef M s j hj).1 v (hvI j hj.le)).2.2.2
      have hbβ : |betaCoef b j N v t - B| ≤ E * (decay j + massRatio M j) :=
        (le_add_of_nonneg_right (abs_nonneg _)).trans hβ
      have hd₁ : decay j ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ hb₁) (neg_nonpos.mpr hcc.le)
      have hr₁ : massRatio M j ≤ 1 := Real.rpow_le_one (by positivity)
        ((div_le_one (by positivity)).mpr (pow_le_pow_right₀ hb₁ hj.le)) hcc.le
      have hβ₁ : |betaCoef b j N v t| ≤ |B| + 2 * E := by
        calc
          _ ≤ |B| + |betaCoef b j N v t - B| := by
            have h := abs_add_le B (betaCoef b j N v t - B)
            rwa [show B + (betaCoef b j N v t - B) = betaCoef b j N v t by ring] at h
          _ ≤ _ := by linarith only [hbβ, mul_le_mul_of_nonneg_left (add_le_add hd₁ hr₁) hE.le]
      have ht₀ : 0 ≤ t := (s.sched_pos j).le
      have ht₁ : t ≤ 1 := (tori_sched_le hb₁ hθ.1.le hj.le).trans hθ.2
      have hxs : x ^ 3 ≤ x ^ 2 := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (sq_nonneg _) (hxI j hj.le).2
      have hts : t ^ 2 ≤ 1 := by simpa only [one_pow] using (sq_le_sq₀ ht₀ zero_le_one).2 ht₁
      have hvstep : |w - v| ≤ (A * (1 + Ct * W) + C₀ * (Ct * W)) * x ^ 2 := by
        have h₁ := mul_le_mul_of_nonneg_left hxs (mul_nonneg hCt.le hW₀)
        have h₂ := mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (mul_nonneg hCt.le hW₀) hts) (sq_nonneg x)
        have h₃ := mul_le_mul_of_nonneg_left h₂ hC₀.le
        have h₄ := mul_le_mul_of_nonneg_left (add_le_add_left h₁ (x ^ 2)) hA.le
        change |w - v| ≤ _ at hνstep
        nlinarith only [hνstep, h₃, h₄]
      have hystep : |y - x| ≤ (U + |B| + 2 * E) * x ^ 2 := by
        have hinc := tori_absIncrement (B := -betaCoef b j N v t)
          (by simpa only [sub_eq_add_neg, neg_mul] using hbg)
        rw [abs_neg] at hinc
        nlinarith only [hinc, mul_le_mul_of_nonneg_left hxs hU.le,
          mul_le_mul_of_nonneg_right hβ₁ (sq_nonneg x)]
      have hstep : |w - v| + |y - x| ≤ S * x ^ 2 := by dsimp only [S]; linarith only [hvstep, hystep]
      have hweighted := tori_weightedStep (hv₂ j hj.le) (hv₂ (j + 1) j₁) (hxI (j + 1) j₁).1
        ((le_add_of_nonneg_right (abs_nonneg _)).trans hstep) hbg hbβ
      dsimp only [v, w, x, y] at hstep hweighted
      rw [hν j hj.le, hν (j + 1) j₁, hx j hj.le, hx (j + 1) j₁] at hstep hweighted
      exact ⟨hstep, hweighted⟩
  obtain ⟨M₀, hcompare⟩ := hflow hg₀ hg₁ T hdata m hm
  refine ⟨M₀, fun M hM => ?_⟩
  obtain ⟨hdeep, hcoordinates, hvalues⟩ := hcompare M hM
  have hM₁ : 1 ≤ M := by omega
  let s := Stop.last b θ M hM₁ hb hodd hratio.1
  have hmass (i : ℕ) (hi : i ≤ 2 * m) :
      schedAt b M θ i ∈ Set.Ioc (0 : ℝ) 1 ∧ (b : ℝ) ^ 2 * schedAt b M θ i ≤ 1 := by
    refine ⟨⟨s.sched_pos i, (tori_sched_le hb₁ hθ.1.le (show i ≤ M by omega)).trans hθ.2⟩, ?_⟩
    change (b : ℝ) ^ 2 * s.sched i ≤ 1
    rw [← s.sched_succ (NeZero.ne b)]
    change schedAt b M θ (i + 1) ≤ 1
    exact (tori_sched_le hb₁ hθ.1.le (show i + 1 ≤ M by omega)).trans hθ.2
  have hN (i : ℕ) : Even (D.levSide M (i + 1)) := hratio.2.2.1.mul_right _
  have hccm (i : ℕ) : Cmat * D.ell i ^ (-cm) ≤ C * D.ell i ^ (-c) :=
    mul_le_mul hCmatC (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hb₁) (neg_le_neg (min_le_left cm cc)))
      (by unfold TunedSetup.ell; positivity) hC.le
  refine ⟨hdeep, hcoordinates, hvalues, ?_, ?_⟩
  · intro i hi hi' ν hv
    obtain ⟨ht, hs⟩ := hmass i hi'
    have hbnd := (hmat (D.levSide M (i + 1)) (hN i) i hi ν hv _ ht hs).1
    have he : D.levSide M i = b * D.levSide M (i + 1) := levelSide_succ Q b M i (by omega)
    exact tori_transportCovBound he ν _ _ ρ fun x y =>
      (hbnd x y).trans (mul_le_mul_of_nonneg_right (hccm i) (Real.exp_nonneg _))
  · intro i hi hi' ν hv x y
    obtain ⟨ht, hs⟩ := hmass i hi'
    have hbnd := (hmat (D.levSide M (i + 1)) (hN i) i hi ν hv _ ht hs).2 x y
    exact hbnd.trans (mul_le_mul_of_nonneg_right (hccm i) (Real.exp_nonneg _))

end Phi44.Proofs
