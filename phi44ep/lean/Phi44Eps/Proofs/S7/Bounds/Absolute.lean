module

public import Phi44Eps.Proofs.S7.Bounds.Moments
import Phi44Eps.Proofs.S7.Bounds.KernelMoments
import Phi44Eps.Proofs.S7.Bounds.Numbers
import Phi44Eps.Proofs.S7.Loops.Proof
import Phi44Eps.Proofs.S7.Running.Sums

/-!
# Absolute sums over trees, and the size of the defect

Paper `paper/phi44eps.tex`, lines 2011–2014 and 2213–2222. The sums of `|Π_R|`, `|Π_R[η]|`, `|Π_R^B|`, `|Π_R^B[η]|` in the coordinates of the construction, and the bounds `ρ_R + σ_R ≤ C g_R`,
`∑ |η_R| ≤ C g_R`, `∑ |η_R(x)| |x| ≤ C g_R R`.
-/

public section

open Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.Present

theorem ofReal_abs_tsum_le {X : Type*} (f : X → ℝ) : ENNReal.ofReal |∑' x, f x| ≤ ∑' x, ENNReal.ofReal |f x| := by
  by_cases h : Summable f
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => abs_nonneg (f x)) h.abs]
    exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm h.norm)
  · rw [tsum_eq_zero_of_not_summable h, abs_zero, ENNReal.ofReal_zero]
    exact bot_le

private theorem ofReal_abs_prod {m : ℕ} (a : Fin m → ℝ) : ENNReal.ofReal |∏ i, a i| = ∏ i, ENNReal.ofReal |a i| := by
  rw [abs_prod, ENNReal.ofReal_prod_of_nonneg fun i _ => abs_nonneg (a i)]

/-! ### Trees -/

section Trees

variable {m : ℕ}

/-- The sum of a star against a function of configurations modulo translations. -/
theorem tsum_star_le (q : Fin m → Site → ℝ) {G : (Fin m → Site) → ℝ≥0∞} (hG : Shift G) (i₀ : Fin m) :
    ∑' x : Pin i₀, ENNReal.ofReal |starShape q x.1| * G x.1 ≤ ∑' v : Fin m → Site, (∏ i, ENNReal.ofReal |q i (v i)|) * G v := by
  have h1 (x : Pin i₀) : ENNReal.ofReal |starShape q x.1| * G x.1 ≤ ∑' w : Site, (∏ i, ENNReal.ofReal |q i (x.1 i - w)|) * G fun i => x.1 i - w := by
    refine (mul_le_mul' (ofReal_abs_tsum_le _) le_rfl).trans_eq ?_
    rw [← ENNReal.tsum_mul_right]
    exact tsum_congr fun w => by rw [ofReal_abs_prod, hG.sub]
  refine (ENNReal.tsum_le_tsum h1).trans_eq ?_
  rw [← ENNReal.tsum_prod' (f := fun p : Pin i₀ × Site => (∏ i, ENNReal.ofReal |q i (p.1.1 i - p.2)|) * G fun i => p.1.1 i - p.2)]
  exact (starEquiv i₀).tsum_eq fun v : Fin m → Site => (∏ i, ENNReal.ofReal |q i (v i)|) * G v

/-- The total variation of the law with two centres. -/
theorem tsum_pair_le (B : Finset (Fin m)) (q₀ : Site → ℝ) (q : Fin m → Site → ℝ) {i₀ : Fin m} (h₀ : i₀ ∈ B) :
    ∑' x : Pin i₀, ENNReal.ofReal |pairShape B q₀ q x.1| ≤ (∑' y, ENNReal.ofReal |q₀ y|) * ∏ i, ∑' y, ENNReal.ofReal |q i y| := by
  have h1 (x : Pin i₀) : ENNReal.ofReal |pairShape B q₀ q x.1| ≤
      ∑' p : Site × Site, ENNReal.ofReal |q₀ (p.2 - p.1)| * ∏ i, ENNReal.ofReal |q i (x.1 i - if i ∈ B then p.1 else p.2)| := by
    refine (ofReal_abs_tsum_le _).trans_eq (tsum_congr fun p => ?_)
    rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _), ofReal_abs_prod]
  refine (ENNReal.tsum_le_tsum h1).trans_eq ?_
  rw [← ENNReal.tsum_prod' (f := fun p : Pin i₀ × Site × Site => ENNReal.ofReal |q₀ (p.2.2 - p.2.1)| * ∏ i, ENNReal.ofReal |q i (p.1.1 i - if i ∈ B then p.2.1 else p.2.2)|)]
  refine ((pairEquiv B i₀ h₀).tsum_eq fun v : Site × (Fin m → Site) => ENNReal.ofReal |q₀ v.1| * ∏ i, ENNReal.ofReal |q i (v.2 i)|).trans ?_
  rw [ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  rw [tsum_prod_maps fun i y => ENNReal.ofReal |q i y|]

/-- The first moment of a product: one factor carries the distance. -/
theorem tsum_prod_norm_le (A : Fin m → Site → ℝ≥0∞) (N : Site → ℝ≥0∞) (t : Fin m → ℝ≥0∞) (S : ℝ≥0∞) (h0 : ∀ i, ∑' y, A i y ≤ t i) (h1 : ∀ i, ∑' y, A i y * N y ≤ t i * S) :
    ∑' v : Fin m → Site, (∏ i, A i (v i)) * ∑ j, N (v j) ≤ m * ((∏ i, t i) * S) := by
  simp only [mul_sum]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine (sum_le_card_nsmul univ _ ((∏ i, t i) * S) fun j _ => ?_).trans_eq (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul])
  have h2 (v : Fin m → Site) : (∏ i, A i (v i)) * N (v j) = ∏ i, A i (v i) * if i = j then N (v i) else 1 := by
    rw [prod_mul_distrib, prod_ite_eq' univ j fun i => N (v i), ite_eq_left (mem_univ j)]
  simp only [h2]
  rw [tsum_prod_maps fun i y => A i y * if i = j then N y else 1]
  calc _ ≤ ∏ i, t i * if i = j then S else 1 := by
        refine prod_le_prod fun i _ => ?_
        split_ifs
        · exact h1 i
        · simpa only [mul_one] using h0 i
    _ = _ := by rw [prod_mul_distrib, prod_ite_eq' univ j fun _ => S, ite_eq_left (mem_univ j)]

end Trees

/-! ### The loops and the defect -/

/-- The bounds that the forcing terms need at one length. -/
structure LoopData (c ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) : Prop where
  massLoop_nonneg : 0 ≤ massLoop ε g lam R
  massLoop_le : massLoop ε g lam R ≤ c * runningCoupling ε g lam R
  couplingLoop_nonneg : 0 ≤ couplingLoop ε g lam R
  couplingLoop_le : couplingLoop ε g lam R ≤ c * runningCoupling ε g lam R
  chi_nonneg : 0 ≤ scaledChi ε g lam R
  chi_le : scaledChi ε g lam R ≤ c
  factor_nonneg : 0 ≤ alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R
  factor_le : alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R ≤ c
  kernel_le : ∀ x, R ^ 3 * smoothingKernel R x ≤ c
  profile_mass : ∑' y, ENNReal.ofReal |profileWeight ε g lam R y| = 1
  profile_moment : ∑' y, ENNReal.ofReal |profileWeight ε g lam R y| * ENNReal.ofReal (siteNorm y) ≤ ENNReal.ofReal (c * R)
  defect_mass : ∑' y, ENNReal.ofReal |profileDefect ε g lam R y| ≤ ENNReal.ofReal (c * runningCoupling ε g lam R)
  defect_moment : ∑' y, ENNReal.ofReal |profileDefect ε g lam R y| * ENNReal.ofReal (siteNorm y) ≤ ENNReal.ofReal (c * runningCoupling ε g lam R) * ENNReal.ofReal (c * R)

variable {r₀ θ : ℝ}

/-- The mass of `μ_{n,R}` as a real number. -/
theorem shapeMass_le {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ} (hp : IsFlowParam ε g lam) (hR : 0 < R) {n : ℕ} (hn : 1 ≤ n) {A : ℝ} (hA : 0 ≤ A) (h : OrderBound ε g lam R n 0 A) :
    shapeMass (shapeWeight ε g lam R : (Fin (2 * n) → Site) → ℝ) ≤ A := by
  have h0 : 0 < 2 * n := by omega
  have h1 := h (Fin (2 * n)) (by simp) ⟨0, h0⟩ ⟨0, h0⟩ ⟨0, h0⟩
  rw [pairSum_zero, ← tsum_pinned h0 fun x : Fin (2 * n) → Site => ENNReal.ofReal (shapeWeight ε g lam R x)] at h1
  have h2 := (summable_of_ofReal (fun x : PinnedFamily Site (2 * n) => shapeWeight_nonneg (n := n) hp hR hn (by simp) x.1) ENNReal.ofReal_ne_top h1).2
  rwa [ENNReal.toReal_ofReal hA] at h2

private def pairSites : Site ≃ Pin (0 : Fin 2) where
  toFun z := ⟨![0, z], rfl⟩
  invFun x := x.1 1
  left_inv _ := rfl
  right_inv x := by
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i
    · exact x.2.symm
    · rfl

theorem exists_loopData (hθ : SmallLoops θ) (h1 : 1 ≤ r₀) : ∃ c : ℝ, 1 ≤ c ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R₁ : ℝ}, InRange θ r₀ ε g lam R₁ → ∀ R ∈ Set.Icc r₀ R₁, LoopData c ε g lam R := by
  obtain ⟨L, hL⟩ := loopBounds
  obtain ⟨D, hD, hker⟩ := exists_scaledKernel_bound
  obtain ⟨m, hm, X, hX, hstrip⟩ := exists_strip_bounds
  obtain ⟨P, hP, hprof⟩ := exists_profile_moment hθ h1 1
  obtain ⟨M, hM, hmass⟩ := exists_order_bound hθ h1 3 0
  obtain ⟨M', hM', hmom⟩ := exists_order_bound hθ h1 3 1
  set c : ℝ := 1 + |L| + |L| * M + X + 2 * X + D + P + (|L| + X * X * (D * M)) + (|L| * P + X * X * (D * M')) with hc
  have h0 : 0 ≤ |L| := abs_nonneg L
  have a1 : 0 ≤ |L| * M := by positivity
  have a2 : 0 ≤ X * X * (D * M) := by positivity
  have a3 : 0 ≤ X * X * (D * M') := by positivity
  have a4 : 0 ≤ |L| * P := by positivity
  have hc1 : 1 ≤ c := by linarith
  refine ⟨c, hc1, fun {ε g lam R₁} hh R hR => ?_⟩
  obtain ⟨hR1, hχ, hy, hs, hg, -, hρ0, -, ha0, ha⟩ := hh.at hθ h1 hR
  obtain ⟨hX0, hX1, -, -⟩ := hstrip ε g lam R hh.param hy
  have hR0 : 0 < R := one_pos.trans_le hR1
  obtain ⟨-, -, hρ, hσ0, hσ⟩ := hL ε g lam R hh.param hR1 hχ hy
  set γ := runningCoupling ε g lam R with hγ
  have hχ0 := hm.le.trans hX0
  have hK0 := FlowRunning.smoothingKernel_nonneg R
  have hρ' : massLoop ε g lam R ≤ |L| * γ := hρ.trans (mul_le_mul_of_nonneg_right (le_abs_self L) hg.le)
  have hσ' : couplingLoop ε g lam R ≤ |L| * M * γ := by
    have h2 := shapeMass_le hh.param hR0 (n := 3) (by norm_num) (by positivity) (hmass 3 (by norm_num) le_rfl hh R hR)
    rw [pow_zero, one_mul] at h2
    have h3 : 0 ≤ shapeMass (shapeWeight ε g lam R : (Fin 6 → Site) → ℝ) := tsum_nonneg fun x => shapeWeight_nonneg (n := 3) hh.param hR0 (by norm_num) (by simp) x.1
    refine hσ.trans ((div_le_div_of_nonneg_right (mul_le_mul (le_abs_self L) h2 h3 h0) hg.le).trans_eq ?_)
    rw [← hγ]
    field_simp
  have hPabs (y : Site) : |profileWeight ε g lam R y| = profileWeight ε g lam R y := abs_of_nonneg (hs.profile.1 y)
  have hP1 : ∑' y, ENNReal.ofReal |profileWeight ε g lam R y| = 1 := by
    simp only [hPabs]
    rw [← ENNReal.ofReal_tsum_of_nonneg hs.profile.1 hs.profile.2.summable, hs.profile.2.tsum_eq, ENNReal.ofReal_one]
  have hP2 : ∑' y, ENNReal.ofReal |profileWeight ε g lam R y| * ENNReal.ofReal (siteNorm y) ≤ ENNReal.ofReal (P * R) := by
    have h := hprof hh R hR
    simp only [siteMoment, pow_one] at h
    simpa only [hPabs] using h
  -- the contact of `μ_{2,R}`
  let C : Site → ℝ := fun y => contactShape R (shapeWeight ε g lam R) (![0, y] : Fin 2 → Site)
  have hw0 (x : Option (Option (Fin 2)) → Site) : 0 ≤ shapeWeight ε g lam R x := shapeWeight_nonneg (n := 2) hh.param hR0 (by norm_num) (by simp) x
  have hC0 (y : Site) : 0 ≤ C y := tsum_nonneg fun p => mul_nonneg (mul_nonneg (by positivity) (hK0 _)) (hw0 _)
  have hCk (k : ℕ) (A : ℝ) (hA : 0 ≤ A) (hb : OrderBound ε g lam R 2 k A) : ∑' y, ENNReal.ofReal (C y) * ENNReal.ofReal (siteNorm y ^ k) ≤ ENNReal.ofReal (D * A) := by
    have e1 := pairSites.tsum_eq fun x : Pin (0 : Fin 2) => ENNReal.ofReal (contactShape R (shapeWeight ε g lam R) x.1) * ENNReal.ofReal (siteNorm (x.1 1 - x.1 0) ^ k)
    have e2 (y : Site) : ENNReal.ofReal (C y) * ENNReal.ofReal (siteNorm y ^ k) =
        ENNReal.ofReal (contactShape R (shapeWeight ε g lam R) (pairSites y).1) * ENNReal.ofReal (siteNorm ((pairSites y).1 1 - (pairSites y).1 0) ^ k) := by
      change _ = ENNReal.ofReal (C y) * ENNReal.ofReal (siteNorm (y - 0) ^ k)
      rw [sub_zero]
    rw [tsum_congr e2, e1]
    refine (tsum_contact_le hR0.le (hker R hR1) hK0 hw0 (fun x : Fin 2 → Site => ENNReal.ofReal (siteNorm (x 1 - x 0) ^ k)) 0).trans ?_
    rw [ENNReal.ofReal_mul hD.le]
    exact mul_le_mul' le_rfl (hb (Option (Option (Fin 2))) (by simp) (some (some 0)) (some (some 1)) (some (some 0)))
  set κ := alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R ^ 2 / 2 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hκ1 : κ ≤ X * X := by
    rw [hκ]
    have h2 : scaledChi ε g lam R ^ 2 ≤ X * X := by rw [sq]; exact mul_le_mul hX1 hX1 hχ0 hX.le
    calc _ ≤ 2 * (X * X) / 2 := div_le_div_of_nonneg_right (mul_le_mul (ha.trans (by norm_num)) h2 (sq_nonneg _) zero_le_two) zero_le_two
      _ = _ := by ring
  have hηk (k : ℕ) (p A : ℝ) (hp0 : 0 ≤ p) (hA : 0 ≤ A) (hpk : ∑' y, ENNReal.ofReal |profileWeight ε g lam R y| * ENNReal.ofReal (siteNorm y ^ k) ≤ ENNReal.ofReal p)
      (hb : OrderBound ε g lam R 2 k A) : ∑' y, ENNReal.ofReal |profileDefect ε g lam R y| * ENNReal.ofReal (siteNorm y ^ k) ≤ ENNReal.ofReal (|L| * γ * p + X * X * (D * A)) := by
    have h2 (y : Site) : ENNReal.ofReal |profileDefect ε g lam R y| * ENNReal.ofReal (siteNorm y ^ k) ≤
        ENNReal.ofReal (|L| * γ) * (ENNReal.ofReal |profileWeight ε g lam R y| * ENNReal.ofReal (siteNorm y ^ k)) +
          ENNReal.ofReal (X * X) * (ENNReal.ofReal (C y) * ENNReal.ofReal (siteNorm y ^ k)) := by
      rw [← mul_assoc, ← mul_assoc, ← add_mul]
      refine mul_le_mul' ?_ le_rfl
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) (hC0 y))]
      refine ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (add_le_add ?_ ?_))
      · rw [abs_mul, abs_of_nonneg hρ0]
        exact mul_le_mul_of_nonneg_right hρ' (abs_nonneg _)
      · rw [abs_of_nonneg (mul_nonneg hκ0 (hC0 y))]
        exact mul_le_mul_of_nonneg_right hκ1 (hC0 y)
    refine (ENNReal.tsum_le_tsum h2).trans ?_
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (show 0 ≤ |L| * γ by positivity),
      ENNReal.ofReal_mul (show 0 ≤ X * X by positivity)]
    exact add_le_add (mul_le_mul' le_rfl hpk) (mul_le_mul' le_rfl (hCk k A hA hb))
  have hη0 := hηk 0 1 (M * γ) zero_le_one (by positivity) (by simp [hP1]) (by simpa using hmass 2 le_rfl (by norm_num) hh R hR)
  have hη1 := hηk 1 (P * R) (M' * (R * γ)) (by positivity) (by positivity) (by simpa using hP2) (by simpa using hmom 2 le_rfl (by norm_num) hh R hR)
  simp only [pow_zero, ENNReal.ofReal_one, mul_one] at hη0
  simp only [pow_one] at hη1
  exact {
    massLoop_nonneg := hρ0
    massLoop_le := hρ'.trans (mul_le_mul_of_nonneg_right (by linarith) hg.le)
    couplingLoop_nonneg := hσ0
    couplingLoop_le := hσ'.trans (mul_le_mul_of_nonneg_right (by linarith) hg.le)
    chi_nonneg := hχ0
    chi_le := hX1.trans (by linarith)
    factor_nonneg := mul_nonneg ha0 hχ0
    factor_le := (mul_le_mul (ha.trans (by norm_num : (1.705 : ℝ) ≤ 2)) hX1 hχ0 zero_le_two).trans (by linarith)
    kernel_le := fun x => (hker R hR1 x).trans (by linarith)
    profile_mass := hP1
    profile_moment := hP2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hR0.le))
    defect_mass := by
      refine hη0.trans (ENNReal.ofReal_le_ofReal ?_)
      calc _ = (|L| + X * X * (D * M)) * γ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hg.le
    defect_moment := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine hη1.trans (ENNReal.ofReal_le_ofReal ?_)
      have h2 : |L| * P + X * X * (D * M') ≤ c * c := (show _ ≤ c by linarith).trans (le_mul_of_one_le_left (by linarith) hc1)
      calc _ = (|L| * P + X * X * (D * M')) * (γ * R) := by ring
        _ ≤ c * c * (γ * R) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = _ := by ring }

end Phi44Eps.Proofs.Present
