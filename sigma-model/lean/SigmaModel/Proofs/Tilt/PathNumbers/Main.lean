module

public import SigmaModel.Statements.Tilt.PathParts
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# u.tilt.pathsum: the elementary estimates of the path sum (P2:L5735–5746)

Proof of `TiltPathNumbers.Stmt`. The power `p < 1` is chosen so close to one that
`2(1-p) log L < c₀p/2` (P2:L5737). The depth `r₀` is then so large that the exceptional terms of
a factor are a geometric series bounded by `2 exp(-c₁ b/2)` (P2:L5734–5737), and the factors
after division by `L^{2(1-p)}` have a bounded product by geometric summation (P2:L5752). The
polynomial `(b_i/b_j)²` is absorbed by a part of the exponential decay in `i`.
-/

public section

open Filter Topology

namespace SigmaModel

namespace TiltPathNumbers

/-- For large `x` the ratio of the geometric series of one exceptional step is at most
`exp(-c₁x/2) ≤ 1/2`. -/
private theorem eventually_ratio (C' K c₁ : ℝ) (P' K' : ℕ) (hC' : 0 < C') (hK : 0 ≤ K)
    (hc₁ : 0 < c₁) :
    ∀ᶠ x : ℝ in atTop,
      2*(Nat.ceil (C'*(1+Real.log x)^P') : ℝ)^2 * (K*x^K') * Real.exp (-c₁*x)
        ≤ Real.exp (-(c₁/2)*x) ∧ Real.exp (-(c₁/2)*x) ≤ 1/2 := by
  have hc : 0 < c₁/2 := by positivity
  have h1 : Tendsto (fun x : ℝ => 2*(C'+1)^2*K *
      (x^(((2*P'+K' : ℕ)) : ℝ) * Real.exp (-(c₁/2)*x))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      (((2*P'+K' : ℕ)) : ℝ) (c₁/2) hc).const_mul (2*(C'+1)^2*K)
  have h2 : Tendsto (fun x : ℝ => Real.exp (-(c₁/2)*x)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (c₁/2) hc
  filter_upwards [h1.eventually_le_const zero_lt_one,
    h2.eventually_le_const (by norm_num : (0:ℝ) < 1/2), eventually_ge_atTop (1:ℝ)]
    with x hx1 hx2 hx
  refine ⟨?_, hx2⟩
  rw [Real.rpow_natCast] at hx1
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlog : 1 + Real.log x ≤ x := by
    linarith [Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hx)]
  have hpow : 1 ≤ x^P' := one_le_pow₀ hx
  have hceil : (Nat.ceil (C'*(1+Real.log x)^P') : ℝ) ≤ (C'+1)*x^P' := by
    have h3 : (Nat.ceil (C'*(1+Real.log x)^P') : ℝ) ≤ C'*(1+Real.log x)^P' + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h4 : C'*(1+Real.log x)^P' ≤ C'*x^P' := by gcongr
    linarith
  have hsplit : Real.exp (-c₁*x) = Real.exp (-(c₁/2)*x) * Real.exp (-(c₁/2)*x) := by
    rw [← Real.exp_add]; congr 1; ring
  calc 2*(Nat.ceil (C'*(1+Real.log x)^P') : ℝ)^2 * (K*x^K') * Real.exp (-c₁*x)
      ≤ 2*((C'+1)*x^P')^2 * (K*x^K') * Real.exp (-c₁*x) := by gcongr
    _ = (2*(C'+1)^2*K * (x^(2*P'+K') * Real.exp (-(c₁/2)*x))) * Real.exp (-(c₁/2)*x) := by
        rw [hsplit]; ring
    _ ≤ 1 * Real.exp (-(c₁/2)*x) := by gcongr
    _ = Real.exp (-(c₁/2)*x) := one_mul _

/-- A truncated geometric series with ratio at most `e ≤ 1/2` is at most `2e`. -/
private theorem sum_Icc_pow_le {q e : ℝ} (hq : 0 ≤ q) (hqe : q ≤ e) (he : e ≤ 1/2) (m : ℕ) :
    ∑ a ∈ Finset.Icc 1 m, q^a ≤ 2*e := by
  have he0 : 0 ≤ e := hq.trans hqe
  calc ∑ a ∈ Finset.Icc 1 m, q^a
      = ∑ k ∈ Finset.range m, q^(k+1) := by
        rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun a => q^a), zero_add,
          Finset.Ico_add_one_right_eq_Icc]
    _ ≤ ∑ k ∈ Finset.range m, e * (1/2)^k := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [pow_succ']
        exact mul_le_mul hqe (pow_le_pow_left₀ hq (hqe.trans he) k) (pow_nonneg hq k) he0
    _ = e * ∑ k ∈ Finset.range m, (1/2 : ℝ)^k := (Finset.mul_sum _ _ _).symm
    _ ≤ e * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le m) he0
    _ = 2*e := mul_comm _ _

/-- The product of the factors of the steps (P2:L5748–5752): if every exceptional part `S d` is
at most `2 ρ^d` with `ρ < 1`, the product of the `exp A + S d` is at most
`exp (A i) exp (2/(1-ρ))`. -/
private theorem prod_le {A ρ : ℝ} (hA : 0 ≤ A) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (j i : ℕ)
    (S : ℕ → ℝ) (hS0 : ∀ d ∈ Finset.Ioc j i, 0 ≤ S d)
    (hS : ∀ d ∈ Finset.Ioc j i, S d ≤ 2*ρ^d) :
    ∏ d ∈ Finset.Ioc j i, (Real.exp A + S d) ≤ Real.exp (A*i) * Real.exp (2/(1-ρ)) := by
  have hstep : ∀ d ∈ Finset.Ioc j i, Real.exp A + S d ≤ Real.exp (A + 2*ρ^d) := by
    intro d hd
    have h1 : 1 ≤ Real.exp A := Real.one_le_exp hA
    have h2 : S d ≤ Real.exp A * (2*ρ^d) :=
      (hS d hd).trans (le_mul_of_one_le_left (by positivity) h1)
    calc Real.exp A + S d ≤ Real.exp A * (2*ρ^d + 1) := by linarith
      _ ≤ Real.exp A * Real.exp (2*ρ^d) :=
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
      _ = Real.exp (A + 2*ρ^d) := (Real.exp_add _ _).symm
  refine (Finset.prod_le_prod₀ (fun d hd => add_nonneg (Real.exp_pos _).le (hS0 d hd))
    hstep).trans ?_
  rw [← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp, Finset.sum_add_distrib,
    Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, ← Finset.mul_sum]
  have hcard : ((i-j : ℕ) : ℝ) ≤ i := by exact_mod_cast Nat.sub_le i j
  have hgeom : ∑ d ∈ Finset.Ioc j i, ρ^d ≤ (1-ρ)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hρ0 hρ1]
    exact (summable_geometric_of_lt_one hρ0 hρ1).sum_le_tsum _ fun d _ => pow_nonneg hρ0 d
  rw [mul_comm A, div_eq_mul_inv]
  exact add_le_add (mul_le_mul_of_nonneg_right hcard hA)
    (mul_le_mul_of_nonneg_left hgeom zero_le_two)

end TiltPathNumbers

/-- The elementary estimates of the path sum (P2:L5735–5746). -/
theorem TiltPathNumbers.proof : TiltPathNumbers.Stmt := by
  intro L c₀ hL hc₀
  have hL0 : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hlogL : 0 < Real.log L := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (1/4) (c₀/(16*Real.log L)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; exact lt_min (by norm_num) (by positivity)
  have hε4 : ε ≤ 1/4 := by rw [hε]; exact min_le_left _ _
  have hεL : ε * (16*Real.log L) ≤ c₀ := by
    rw [← le_div_iff₀ (by positivity), hε]; exact min_le_right _ _
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 1 - ε := ⟨_, rfl⟩
  have hp34 : 3/4 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  refine ⟨p, by linarith, by linarith, ?_⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Real.log L * (2*(1-p)) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]; exact mul_nonneg hlogL.le (by linarith)
  have hAc : A ≤ c₀*p/2 := by
    have h1 : A = 2*(ε*Real.log L) := by rw [hA, hp]; ring
    have h2 : c₀*(3/4) ≤ c₀*p := mul_le_mul_of_nonneg_left hp34 hc₀.le
    linarith
  intro CL H C' K c₁ P' K' hCL hH hC' hK hc₁
  obtain ⟨X, hX⟩ := eventually_atTop.1
    (TiltPathNumbers.eventually_ratio C' K c₁ P' K' hC' (by linarith) hc₁)
  obtain ⟨X', hX'⟩ : ∃ X' : ℝ, X' = max X 0 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Real.exp (-(c₁/2/CL)) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact (Real.exp_pos _).le
  have hρ1 : ρ < 1 := by
    rw [hρ, Real.exp_lt_one_iff, neg_lt_zero]; positivity
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = c₀*p/4 := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  refine ⟨max 1 (Nat.ceil (CL*X')), K*CL^4*(2/a^2)*Real.exp (a*H)*Real.exp (2/(1-ρ)), a,
    le_max_left _ _, by positivity, ha0, ?_⟩
  intro j hj i hij m b hb
  have hbpos : ∀ d ≤ i, 0 < b d := fun d hd =>
    lt_of_lt_of_le (div_pos (by positivity) hCL) (hb d hd).1
  -- the factors of the steps
  have hfac : ∀ d ∈ Finset.Ioc j i,
      0 ≤ ∑ n ∈ Finset.Icc 1 m,
        (2*(Nat.ceil (C'*(1+Real.log (b d))^P') : ℝ)^2)^n *
          ((K*b d^K')^n * Real.exp (-c₁*b d*n)) ∧
      ∑ n ∈ Finset.Icc 1 m,
        (2*(Nat.ceil (C'*(1+Real.log (b d))^P') : ℝ)^2)^n *
          ((K*b d^K')^n * Real.exp (-c₁*b d*n)) ≤ 2*ρ^d := by
    intro d hd
    rw [Finset.mem_Ioc] at hd
    have hbd := hbpos d hd.2
    have hdX : (d:ℝ)/CL ≤ b d :=
      (div_le_div_of_nonneg_right (by linarith) hCL.le).trans (hb d hd.2).1
    have hXb : X ≤ b d := by
      have h1 : CL*X' ≤ d :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans (hj.trans hd.1.le))
      have h2 : X' ≤ (d:ℝ)/CL := by rw [le_div_iff₀ hCL, mul_comm]; exact h1
      exact (le_max_left X 0).trans (hX' ▸ h2.trans hdX)
    obtain ⟨hq, he⟩ := hX (b d) hXb
    have hK0 : 0 ≤ K := by linarith
    have hterm : ∀ n : ℕ,
        (2*(Nat.ceil (C'*(1+Real.log (b d))^P') : ℝ)^2)^n *
          ((K*b d^K')^n * Real.exp (-c₁*b d*n)) =
        (2*(Nat.ceil (C'*(1+Real.log (b d))^P') : ℝ)^2 * (K*b d^K') *
          Real.exp (-c₁*b d))^n := by
      intro n
      rw [mul_comm (-c₁*b d), Real.exp_nat_mul]
      simp only [mul_pow, mul_assoc]
    simp only [hterm]
    have hq0 : 0 ≤ 2*(Nat.ceil (C'*(1+Real.log (b d))^P') : ℝ)^2 * (K*b d^K') *
        Real.exp (-c₁*b d) := by positivity
    refine ⟨Finset.sum_nonneg fun n _ => pow_nonneg hq0 n,
      (TiltPathNumbers.sum_Icc_pow_le hq0 hq he m).trans ?_⟩
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    rw [hρ, ← Real.exp_nat_mul, Real.exp_le_exp]
    have h3 := mul_le_mul_of_nonneg_left hdX (by positivity : (0:ℝ) ≤ c₁/2)
    have h4 : c₁/2*((d:ℝ)/CL) = d*(c₁/2/CL) := by ring
    linarith
  have hLA : (L:ℝ)^(2*(1-p)) = Real.exp A := by rw [hA, Real.rpow_def_of_pos hL0]
  rw [hLA]
  have hprod := TiltPathNumbers.prod_le hA0 hρ0 hρ1 j i _ (fun d hd => (hfac d hd).1)
    (fun d hd => (hfac d hd).2)
  -- the endpoint
  have hbj := hbpos j hij.le
  have hbi := hbpos i le_rfl
  have hHi : 0 ≤ H + i := by positivity
  have hratio : b i / b j ≤ CL^2*(H+i) := by
    rw [div_le_iff₀ hbj]
    have h1 : 1 ≤ H + j := le_add_of_le_of_nonneg hH (Nat.cast_nonneg j)
    have h2 : 1 ≤ CL * b j := by
      have := (hb j hij.le).1
      rw [div_le_iff₀ hCL] at this
      linarith
    calc b i ≤ CL*(H+i) := (hb i le_rfl).2
      _ ≤ CL*(H+i) * (CL * b j) := le_mul_of_one_le_right (mul_nonneg hCL.le hHi) h2
      _ = CL^2*(H+i) * b j := by ring
  have hsq : (H+i)^2 ≤ 2/a^2 * Real.exp (a*(H+i)) := by
    have h1 := Real.quadratic_le_exp_of_nonneg (mul_nonneg ha0.le hHi)
    have h2 : (a*(H+i))^2/2 ≤ Real.exp (a*(H+i)) := by
      have := mul_nonneg ha0.le hHi
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  have hend : K*(b i/b j)^2*Real.exp (-c₀*p*(H+i)) ≤
      K*CL^4*(2/a^2) * (Real.exp (a*(H+i)) * Real.exp (-c₀*p*(H+i))) := by
    have h1 : (b i/b j)^2 ≤ CL^4*(2/a^2 * Real.exp (a*(H+i))) := by
      calc (b i/b j)^2 ≤ (CL^2*(H+i))^2 :=
            pow_le_pow_left₀ (div_nonneg hbi.le hbj.le) hratio 2
        _ = CL^4*(H+i)^2 := by ring
        _ ≤ CL^4*(2/a^2 * Real.exp (a*(H+i))) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
    calc K*(b i/b j)^2*Real.exp (-c₀*p*(H+i))
        ≤ K*(CL^4*(2/a^2 * Real.exp (a*(H+i))))*Real.exp (-c₀*p*(H+i)) := by
          gcongr
      _ = K*CL^4*(2/a^2) * (Real.exp (a*(H+i)) * Real.exp (-c₀*p*(H+i))) := by ring
  -- the exponents
  have hexp : Real.exp (A*i) * (Real.exp (a*(H+i)) * Real.exp (-c₀*p*(H+i))) ≤
      Real.exp (a*H) * Real.exp (-a*i) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h1 : A*i ≤ c₀*p/2*i := mul_le_mul_of_nonneg_right hAc (Nat.cast_nonneg i)
    have h2 : 0 ≤ c₀*p*H := by
      have : (0:ℝ) ≤ H := by linarith
      positivity
    have h3 : c₀*p = 4*a := by rw [ha]; ring
    have h4 : c₀*p/2*i = 2*(a*i) := by rw [h3]; ring
    have h5 : -c₀*p*(H+i) = -(4*(a*H)) - 4*(a*i) := by
      rw [neg_mul, neg_mul, h3]; ring
    have h6 : 0 ≤ a*H := mul_nonneg ha0.le (by linarith)
    have h7 : 0 ≤ a*i := mul_nonneg ha0.le (Nat.cast_nonneg i)
    linarith
  refine (mul_le_mul hprod hend (by positivity) (by positivity)).trans ?_
  calc Real.exp (A*i) * Real.exp (2/(1-ρ)) *
        (K*CL^4*(2/a^2) * (Real.exp (a*(H+i)) * Real.exp (-c₀*p*(H+i))))
      = (K*CL^4*(2/a^2) * Real.exp (2/(1-ρ))) *
          (Real.exp (A*i) * (Real.exp (a*(H+i)) * Real.exp (-c₀*p*(H+i)))) := by ring
    _ ≤ (K*CL^4*(2/a^2) * Real.exp (2/(1-ρ))) * (Real.exp (a*H) * Real.exp (-a*i)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = K*CL^4*(2/a^2)*Real.exp (a*H)*Real.exp (2/(1-ρ)) * Real.exp (-a*i) := by ring

end SigmaModel
