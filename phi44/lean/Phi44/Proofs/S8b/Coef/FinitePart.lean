module

public import Phi44.Statements.S8a.StepKernels
public import Phi44.Statements.Foundations.S8a.CoefficientAnnulus
import Phi44.Proofs.S8b.Coef.BlockAverage
public import Phi44.Statements.Foundations.P1.LatticeGreen
public import Phi44.Statements.Foundations.Fnd.Inequalities
import Phi44.Proofs.S8b.Coef.GreenBase
import Phi44.Proofs.S8b.Coef.LatticeSums
import Phi44.Proofs.S8b.Coef.Telescoping
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniformly bounded finite parts of the covariance powers

In Step 5 of Proposition 8.12, subtract the homogeneous Green power outside the
block scale. The resulting moments have uniformly bounded absolute sums.
-/

namespace Phi44.Proofs

private theorem finite_part_majorant {K a L r w u v : ℝ} (hK : 1 ≤ K) (ha : 0 < a)
    (hL : 1 ≤ L) (hr : 0 ≤ r) (hw : |w| ≤ r) (p : ℕ)
    (hu : |u| ≤ K * L⁻¹ ^ 2)
    (hfar : L ≤ r → |u - v| ≤ K * (L⁻¹ ^ 2 * Real.exp (-a * (r / L)) + r⁻¹ ^ 4) ∧
      |u| ≤ K * r⁻¹ ^ 2 ∧ |v| ≤ K * r⁻¹ ^ 2) :
    |w ^ (2 * p) * (u ^ (p + 2) - if L ≤ r then v ^ (p + 2) else 0)| ≤
      ((p + 2 : ℕ) : ℝ) * K ^ (p + 2) * Real.exp a *
        (L⁻¹ ^ 4 * Real.exp (-a * (r / L)) + (r ^ 6)⁻¹) := by
  have hL0 := zero_lt_one.trans_le hL
  let E := Real.exp (-a * (r / L))
  have hE : 0 < E := Real.exp_pos _
  let M := ((p + 2 : ℕ) : ℝ) * K ^ (p + 2)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hw' : |w ^ (2 * p)| ≤ r ^ (2 * p) := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hw _
  by_cases h : L ≤ r
  · have hr0 := hL0.trans_le h
    obtain ⟨hd, hu', hv'⟩ := hfar h
    let B := K * r⁻¹ ^ 2
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hp : |u ^ (p + 2) - v ^ (p + 2)| ≤
        (K * (L⁻¹ ^ 2 * E + r⁻¹ ^ 4)) * ((p + 2 : ℕ) : ℝ) * B ^ (p + 1) := by
      refine (abs_pow_sub_pow_le u v (p + 2)).trans ?_
      rw [show p + 2 - 1 = p + 1 by omega]
      gcongr
      exact max_le hu' hv'
    have hscale : r ^ (2 * p) * B ^ (p + 1) = K ^ (p + 1) * r⁻¹ ^ 2 := by
      simp only [B, pow_succ _ p, mul_pow, ← pow_mul, Nat.mul_comm 2 p, inv_pow]
      field_simp
    have hinv : r⁻¹ ^ 2 ≤ L⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ hL0 h) 2
    have hexp : 1 ≤ Real.exp a := Real.one_le_exp ha.le
    rw [ite_eq_left h, abs_mul]
    calc
      _ ≤ r ^ (2 * p) * ((K * (L⁻¹ ^ 2 * E + r⁻¹ ^ 4)) * ((p + 2 : ℕ) : ℝ) * B ^ (p + 1)) :=
        mul_le_mul hw' hp (abs_nonneg _) (by positivity)
      _ = M * (r⁻¹ ^ 2 * (L⁻¹ ^ 2 * E + r⁻¹ ^ 4)) := by
        rw [show r ^ (2 * p) * ((K * (L⁻¹ ^ 2 * E + r⁻¹ ^ 4)) *
          ((p + 2 : ℕ) : ℝ) * B ^ (p + 1)) =
          (r ^ (2 * p) * B ^ (p + 1)) * (K * (L⁻¹ ^ 2 * E + r⁻¹ ^ 4)) *
            ((p + 2 : ℕ) : ℝ) by ring, hscale]
        simp only [M, show p + 2 = p + 1 + 1 by omega, pow_succ K (p + 1)]
        ring
      _ ≤ M * (L⁻¹ ^ 4 * E + (r ^ 6)⁻¹) := by
        refine mul_le_mul_of_nonneg_left ?_ hM
        have ht : r⁻¹ ^ 2 * r⁻¹ ^ 4 = (r ^ 6)⁻¹ := by rw [← pow_add, inv_pow]
        rw [mul_add, ht, show L⁻¹ ^ 4 * E = L⁻¹ ^ 2 * (L⁻¹ ^ 2 * E) by ring]
        exact add_le_add_left (mul_le_mul_of_nonneg_right hinv (by positivity : 0 ≤ L⁻¹ ^ 2 * E)) _
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hM hexp) (by positivity)
  · have hsmall : r / L ≤ 1 := (div_le_one hL0).2 (le_of_not_ge h)
    have hexp : 1 ≤ Real.exp a * E := by
      dsimp [E]
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith
    have hs : L ^ (2 * p) * (K * L⁻¹ ^ 2) ^ (p + 2) = K ^ (p + 2) * L⁻¹ ^ 4 := by
      rw [show p + 2 = p + 1 + 1 by omega]
      simp only [pow_succ _ (p + 1), pow_succ _ p, mul_pow, ← pow_mul, Nat.mul_comm 2 p, inv_pow]
      field_simp
    rw [ite_eq_right h, sub_zero, abs_mul, abs_pow u]
    calc
      _ ≤ L ^ (2 * p) * (K * L⁻¹ ^ 2) ^ (p + 2) :=
        mul_le_mul (hw'.trans (pow_le_pow_left₀ hr (le_of_not_ge h) _))
          (pow_le_pow_left₀ (abs_nonneg _) hu _) (by positivity) (by positivity)
      _ = K ^ (p + 2) * L⁻¹ ^ 4 := hs
      _ ≤ M * L⁻¹ ^ 4 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact le_mul_of_one_le_left (by positivity) (by norm_cast; omega)
      _ ≤ (M * L⁻¹ ^ 4) * (Real.exp a * E) := le_mul_of_one_le_right (by positivity) hexp
      _ = M * Real.exp a * (L⁻¹ ^ 4 * E) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

private theorem coef_far_exp_to_inv_sq {a L r : ℝ} (ha : 0 < a) (hL : 0 < L)
    (hr : 0 < r) :
    L⁻¹ ^ 2 * Real.exp (-a * (r / L)) ≤ (2 / a ^ 2) * r⁻¹ ^ 2 := by
  let w := a * (r / L)
  have hw : 0 < w := by dsimp [w]; positivity
  have hh := Real.pow_div_factorial_le_exp w hw.le 2
  norm_num at hh
  have he : Real.exp (-w) ≤ 2 / w ^ 2 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _),
      div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hw), one_mul]
    linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).1 hh]
  rw [show -a * (r / L) = -w by dsimp [w]; ring]
  calc
    _ ≤ L⁻¹ ^ 2 * (2 / w ^ 2) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = 2 / a ^ 2 * r⁻¹ ^ 2 := by dsimp [w]; field_simp

private theorem coef_cov_tail_estimates
    (hk : StepKernels.onZ4.Stmt) (hg : LatticeGreenFunction.Stmt)
    (hasym : LatticeGreen.asymptotics.Stmt) (b : ℕ) [NeZero b] (hb : 3 ≤ b) (hodd : Odd b) :
    ∃ a K : ℝ, 0 < a ∧ 1 ≤ K ∧ ∀ (m : ℕ) (ν : ℝ), ν ∈ Set.Icc (1 / 2 : ℝ) 2 →
      ∀ x z : Site,
        let L := (b : ℝ) ^ m
        let r := siteNorm z
        let u := levelZeroCovZ4 b m ν 0 x (x + z)
        let v := (4 * Real.pi ^ 2 * ν)⁻¹ * r⁻¹ ^ 2
        |u| ≤ K * L⁻¹ ^ 2 ∧
        (L ≤ r → |u - v| ≤ K * (L⁻¹ ^ 2 * Real.exp (-a * (r / L)) + r⁻¹ ^ 4) ∧
          |u| ≤ K * r⁻¹ ^ 2 ∧ |v| ≤ K * r⁻¹ ^ 2) := by
  obtain ⟨a, ha, A, hA, hfar⟩ := coef_far_covariance hk b hb hodd
  obtain ⟨_d, _hd, B, hB, hcov⟩ := hk b hb hodd
  obtain ⟨F, hF⟩ := hasym
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  let K := 1 + B + A + 2 * |F| + A * (2 / a ^ 2) + 2 * (4 * Real.pi ^ 2)⁻¹
  have hK : 1 ≤ K := by
    dsimp [K]
    linarith only [hA, hB, abs_nonneg F, show 0 ≤ A * (2 / a ^ 2) by positivity,
      show 0 ≤ 2 * (4 * Real.pi ^ 2)⁻¹ by positivity]
  refine ⟨a, K, ha, hK, ?_⟩
  intro m ν hν x z L r u v
  have hL : 1 ≤ L := one_le_pow₀ hb'
  have hL0 := zero_lt_one.trans_le hL
  have hv : 0 < ν := by linarith [hν.1]
  have hv2 : ν⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hv (by norm_num)]
    simpa only [one_div] using hν.1
  constructor
  · have hh := ((hcov m ν hν 0 ⟨le_rfl, by positivity⟩).2.2.1 x (x + z)).2.2.1
    rw [inv_pow]
    refine hh.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    dsimp [K]
    linarith only [hA, abs_nonneg F, show 0 ≤ A * (2 / a ^ 2) by positivity,
      show 0 ≤ 2 * (4 * Real.pi ^ 2)⁻¹ by positivity]
  · intro h
    have hr : 1 ≤ r := hL.trans h
    have hr0 := zero_lt_one.trans_le hr
    have hz : z ≠ 0 := by
      intro hz
      have : r = 0 := by dsimp [r]; simp [hz, siteNorm]
      linarith
    have hsep : siteNorm (x - (x + z)) = r := by
      rw [show x - (x + z) = -z by abel]
      dsimp [r, siteNorm]
      simp only [Int.cast_neg, neg_sq]
    have hbase := coef_levelZeroCovZ4_base hg b hν.1 x (x + z)
    have hxy : x ≠ x + z := by
      intro he
      apply hz
      exact add_left_cancel (a := x) (by simpa only [add_zero] using he.symm)
    rw [ite_eq_right hxy, zero_div, sub_zero, add_sub_cancel_left] at hbase
    have hh := hfar m ν hν x (x + z) (hsep.symm ▸ h)
    rw [hbase, abs_sub_comm, hsep, ← inv_pow, mul_div_assoc] at hh
    let V := 2 * (4 * Real.pi ^ 2)⁻¹
    have hV : 0 ≤ V := by dsimp [V]; positivity
    have hvv : |v| ≤ V * r⁻¹ ^ 2 := by
      dsimp [v, V]
      rw [abs_of_nonneg (by positivity), mul_inv,
        show (4 * Real.pi ^ 2)⁻¹ * ν⁻¹ = ν⁻¹ * (4 * Real.pi ^ 2)⁻¹ by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hv2 (by positivity)) (by positivity)
    have hG : |ν⁻¹ * latticeGreen z - v| ≤ 2 * |F| * r⁻¹ ^ 4 := by
      dsimp [v]
      rw [show (4 * Real.pi ^ 2 * ν)⁻¹ * r⁻¹ ^ 2 =
        ν⁻¹ * (4 * Real.pi ^ 2 * r ^ 2)⁻¹ by rw [mul_inv, mul_inv, inv_pow]; ring,
        ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ν⁻¹)]
      have hg' := (hF z hz).trans (div_le_div_of_nonneg_right (le_abs_self F) (by positivity : 0 ≤ r ^ 4))
      rw [div_eq_mul_inv, ← inv_pow] at hg'
      calc
        _ ≤ 2 * (|F| * r⁻¹ ^ 4) := mul_le_mul hv2 hg' (abs_nonneg _) (by norm_num)
        _ = _ := by ring
    have hd : |u - v| ≤ A * (L⁻¹ ^ 2 * Real.exp (-a * (r / L))) + 2 * |F| * r⁻¹ ^ 4 :=
      (abs_sub_le u (ν⁻¹ * latticeGreen z) v).trans (add_le_add (by simpa only [mul_assoc] using hh) hG)
    have hkA : A ≤ K := by
      dsimp [K]
      linarith only [hB, abs_nonneg F, show 0 ≤ A * (2 / a ^ 2) by positivity, hV]
    have hkF : 2 * |F| ≤ K := by
      dsimp [K]
      linarith only [hA, hB, show 0 ≤ A * (2 / a ^ 2) by positivity, hV]
    refine ⟨hd.trans ?_, ?_, hvv.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
    · rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hkA (by positivity))
        (mul_le_mul_of_nonneg_right hkF (by positivity))
    · have hsmall : r⁻¹ ^ 4 ≤ r⁻¹ ^ 2 := by
        rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add]
        exact mul_le_of_le_one_left (by positivity)
          (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hr))
      calc
        |u| ≤ |u - v| + |v| := by simpa only [sub_add_cancel] using abs_add_le (u - v) v
        _ ≤ A * (L⁻¹ ^ 2 * Real.exp (-a * (r / L))) + 2 * |F| * r⁻¹ ^ 4 + V * r⁻¹ ^ 2 :=
          add_le_add hd hvv
        _ ≤ A * ((2 / a ^ 2) * r⁻¹ ^ 2) + 2 * |F| * r⁻¹ ^ 2 + V * r⁻¹ ^ 2 :=
          add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left
            (coef_far_exp_to_inv_sq ha hL0 hr0) hA.le)
            (mul_le_mul_of_nonneg_left hsmall (by positivity))) _
        _ = (A * (2 / a ^ 2) + 2 * |F| + V) * r⁻¹ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [K, V]; linarith only [hA, hB]) (by positivity)
    · dsimp [K, V]
      linarith only [hA, hB, abs_nonneg F, show 0 ≤ A * (2 / a ^ 2) by positivity]

/-- The subtracted row moments in the annulus argument are absolutely summable
with a bound uniform in the level, the first site, and the stiffness. -/
public theorem coef_finite_part
    (hk : StepKernels.onZ4.Stmt) (hg : LatticeGreenFunction.Stmt)
    (hasym : LatticeGreen.asymptotics.Stmt) (b : ℕ) [NeZero b] (hb : 3 ≤ b) (hodd : Odd b)
    (p : ℕ) :
    ∃ C > (0 : ℝ), ∀ (m : ℕ) (ν : ℝ), ν ∈ Set.Icc (1 / 2 : ℝ) 2 → ∀ x : Site,
      let L := (b : ℝ) ^ m
      let F (z : Site) := (z 0 : ℝ) ^ (2 * p) *
        (levelZeroCovZ4 b m ν 0 x (x + z) ^ (p + 2) -
          if L ≤ siteNorm z then ((4 * Real.pi ^ 2 * ν)⁻¹ * (siteNorm z)⁻¹ ^ 2) ^ (p + 2)
          else 0)
      Summable F ∧ (∑' z, |F z|) ≤ C := by
  obtain ⟨a, K, ha, hK, H⟩ := coef_cov_tail_estimates hk hg hasym b hb hodd
  obtain ⟨D, hD, hsum⟩ := coef_lattice_exp_sum ha
  have hpos : (0 : ℝ) ≤ ∑' z : Site, (siteNorm z ^ 6)⁻¹ :=
    tsum_nonneg fun z => inv_nonneg.mpr (pow_nonneg (Real.sqrt_nonneg _) _)
  let T := ((p + 2 : ℕ) : ℝ) * K ^ (p + 2) * Real.exp a
  refine ⟨T * (D + ∑' z : Site, (siteNorm z ^ 6)⁻¹), by positivity, ?_⟩
  intro m ν hν x L F
  have hL : 1 ≤ L := one_le_pow₀ (by exact_mod_cast (show 1 ≤ b by omega))
  obtain ⟨hL1, hL2⟩ := hsum L hL
  let G (z : Site) := T * (L⁻¹ ^ 4 * Real.exp (-a * (siteNorm z / L)) + (siteNorm z ^ 6)⁻¹)
  have hG : Summable G := (hL1.add coef_lattice_inv_six_summable).mul_left T
  have hFG (z : Site) : |F z| ≤ G z := by
    have hw : |(z 0 : ℝ)| ≤ siteNorm z := Real.abs_le_sqrt (Finset.single_le_sum
      (f := fun i : Fin 4 => ((z i : ℤ) : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _))
    exact finite_part_majorant hK ha hL (Real.sqrt_nonneg _) hw p (H m ν hν x z).1 (H m ν hν x z).2
  have hFs : Summable F := hG.of_norm_bounded fun z => (Real.norm_eq_abs _).trans_le (hFG z)
  refine ⟨hFs, (hFs.abs.tsum_le_tsum hFG hG).trans ?_⟩
  simp only [G, tsum_mul_left]
  rw [hL1.tsum_add coef_lattice_inv_six_summable]
  exact mul_le_mul_of_nonneg_left (add_le_add_left hL2 _) (by dsimp [T]; positivity)

/-- The absolutely convergent row moments averaged over one period, with
`p = 0` for the bubble and `p = 1` for the weighted third power. -/
@[expose] public noncomputable def coef_stepMoment (b : ℕ) [NeZero b] (m : ℕ)
    (ν : ℝ) (p : ℕ) : ℝ :=
  (↑(b ^ (m + 1)) : ℝ)⁻¹ ^ 4 * (∑ a : Fin 4 → Fin (b ^ (m + 1)),
    let x : Site := fun i => (a i : ℕ)
    ∑' z : Site, (z 0 : ℝ) ^ (2 * p) * stepDecreaseZ4 b m ν 0 (p + 2) x (x + z))

private theorem average_abs_le {N : ℕ} (hN : 0 < N) (f : (Fin 4 → Fin N) → ℝ)
    (C : ℝ) (hf : ∀ a, |f a| ≤ C) :
    |(N : ℝ)⁻¹ ^ 4 * ∑ a, f a| ≤ C := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [inv_pow, abs_mul, abs_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ a, |f a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin 4 → Fin N, C := Finset.sum_le_sum fun i _ => hf i
    _ = _ := by simp [Fintype.card_pi]

/-- The averaged moments summed over a range of levels are linear in the number
of levels, up to a bounded error. This gives paper lines 2172–2178 before dividing
by the number of levels. -/
public theorem coef_annulus_linear
    (hk : StepKernels.onZ4.Stmt) (hg : LatticeGreenFunction.Stmt)
    (hasym : LatticeGreen.asymptotics.Stmt) (hann : CoefficientAnnulus.Stmt)
    (b : ℕ) [NeZero b] (hb : 3 ≤ b) (hodd : Odd b) (p : ℕ) (hp : p ≤ 1) :
    ∃ C > (0 : ℝ), ∀ (m n : ℕ), m ≤ n → ∀ (ν : ℝ), ν ∈ Set.Icc (1 / 2 : ℝ) 2 →
      |(∑ j ∈ Finset.Ico m n, coef_stepMoment b j ν p) -
        (4 * Real.pi ^ 2 * ν)⁻¹ ^ (p + 2) * (2 * Real.pi ^ 2 / (4 : ℝ) ^ p) *
          ((n : ℝ) - m) * Real.log b| ≤ C := by
  obtain ⟨C₀, hC₀, hfinite⟩ := coef_finite_part hk hg hasym b hb hodd p
  obtain ⟨D, hD, hAnn⟩ := hann
  let G := (4 * Real.pi ^ 2)⁻¹ * 2
  have hG : 0 < G := by dsimp [G]; positivity
  refine ⟨2 * C₀ + G ^ (p + 2) * D, by positivity, ?_⟩
  intro m n hmn ν hν
  let L (j : ℕ) := (b : ℝ) ^ j
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hL (j : ℕ) : 1 ≤ L j := one_le_pow₀ hb'
  have hLn : L m ≤ L n := pow_le_pow_right₀ hb' hmn
  have hv : 0 < ν := by linarith [hν.1]
  let g := (4 * Real.pi ^ 2 * ν)⁻¹ ^ (p + 2)
  have hg0 : 0 ≤ g := by dsimp [g]; positivity
  have hgG : g ≤ G ^ (p + 2) := by
    refine pow_le_pow_left₀ (by positivity) ?_ _
    dsimp [G]
    rw [mul_inv]
    exact mul_le_mul_of_nonneg_left (by
      rw [inv_le_comm₀ hv (by norm_num)]
      simpa only [one_div] using hν.1) (by positivity)
  have hp' : p + 2 ∈ ({2, 3} : Finset ℕ) := by
    have hh : p = 0 ∨ p = 1 := by omega
    rcases hh with rfl | rfl <;> simp
  let W (z : Site) := if siteNorm z ∈ Set.Ico (L m) (L n) then
    (z 0 : ℝ) ^ (2 * p) / siteNorm z ^ (2 * (p + 2)) else 0
  have hW : Summable W ∧
      |(∑' z, W z) - 2 * Real.pi ^ 2 / (4 : ℝ) ^ p * Real.log (L n / L m)| ≤ D := by
    simpa only [Nat.add_sub_cancel] using hAnn (p + 2) hp' (L m) (L n) (hL m) hLn
  have hlog : Real.log (L n / L m) = ((n : ℝ) - m) * Real.log b := by
    rw [Real.log_div (ne_of_gt (one_pos.trans_le (hL n))) (ne_of_gt (one_pos.trans_le (hL m)))]
    simp only [L, Real.log_pow]
    ring
  let F (j : ℕ) (x z : Site) := (z 0 : ℝ) ^ (2 * p) *
        (levelZeroCovZ4 b j ν 0 x (x + z) ^ (p + 2) -
          if L j ≤ siteNorm z then ((4 * Real.pi ^ 2 * ν)⁻¹ * (siteNorm z)⁻¹ ^ 2) ^ (p + 2)
          else 0)
  have hF (j : ℕ) (x : Site) : Summable (F j x) ∧ (∑' z, |F j x z|) ≤ C₀ :=
    hfinite j ν hν x
  have hdiff (x z : Site) :
      (z 0 : ℝ) ^ (2 * p) * (levelZeroCovZ4 b m ν 0 x (x + z) ^ (p + 2) -
        levelZeroCovZ4 b n ν 0 x (x + z) ^ (p + 2)) = F m x z - F n x z + g * W z := by
    dsimp [F, W]
    by_cases h₁ : L m ≤ siteNorm z <;> by_cases h₂ : siteNorm z < L n
    · simp only [Set.mem_Ico, h₁, h₂, and_self, ite_true, ite_eq_right (not_le.mpr h₂), g,
        mul_pow, ← pow_mul, inv_pow, div_eq_mul_inv]
      ring
    · rw [ite_eq_left h₁, ite_eq_left (le_of_not_gt h₂),
        ite_eq_right (fun hs : siteNorm z ∈ Set.Ico (L m) (L n) => h₂ hs.2)]
      ring
    · rw [ite_eq_right h₁, ite_eq_right (not_le.mpr h₂),
        ite_eq_right (fun hs : siteNorm z ∈ Set.Ico (L m) (L n) => h₁ hs.1)]
      ring
    · exact (h₁ (hLn.trans (le_of_not_gt h₂))).elim
  have htotal := coef_averaged_telescope hk b hb hodd m n hmn ν hν
    (p + 2) (by simpa only [Finset.mem_insert, Finset.mem_singleton] using Or.inr hp') (2 * p)
  change (∑ j ∈ Finset.Ico m n, coef_stepMoment b j ν p) = _ at htotal
  simp_rw [hdiff] at htotal
  let f (x : Site) := (∑' z, F m x z) - ∑' z, F n x z
  have hf (x : Site) : |f x| ≤ 2 * C₀ := by
    have hx (j : ℕ) : |∑' z, F j x z| ≤ C₀ :=
      (norm_tsum_le_tsum_norm (hF j x).1.norm).trans (by simpa only [Real.norm_eq_abs] using (hF j x).2)
    exact (abs_sub _ _).trans ((add_le_add (hx m) (hx n)).trans_eq (by ring))
  have hsum (x : Site) :
      (∑' z, (F m x z - F n x z + g * W z)) = f x + g * ∑' z, W z := by
    rw [((hF m x).1.sub (hF n x).1).tsum_add (hW.1.mul_left g),
      (hF m x).1.tsum_sub (hF n x).1, tsum_mul_left]
  simp_rw [hsum] at htotal
  let f' (a : Fin 4 → Fin (b ^ n)) := f (fun i => (a i : ℕ))
  have hcard : (0 : ℝ) < ((b ^ n : ℕ) : ℝ) := by positivity
  have hadd :
      (↑(b ^ n) : ℝ)⁻¹ ^ 4 * (∑ a : Fin 4 → Fin (b ^ n), (f' a + g * ∑' z, W z)) =
        (↑(b ^ n) : ℝ)⁻¹ ^ 4 * (∑ a, f' a) + g * ∑' z, W z := by
    rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [Nat.cast_pow]
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by simpa only [Nat.cast_pow] using hcard.ne'), one_pow, one_mul]
  rw [htotal, hadd]
  rw [show g * (2 * Real.pi ^ 2 / (4 : ℝ) ^ p) * ((n : ℝ) - m) * Real.log b =
    g * (2 * Real.pi ^ 2 / (4 : ℝ) ^ p * Real.log (L n / L m)) by rw [hlog]; ring]
  rw [add_sub_assoc, ← mul_sub]
  exact (abs_add_le _ _).trans (add_le_add
    (average_abs_le (by exact_mod_cast hcard) f' _ (fun a => hf _))
    (by rw [abs_mul, abs_of_nonneg hg0]; exact mul_le_mul hgG hW.2 (abs_nonneg _) (by positivity)))

end Phi44.Proofs
