module

public import SigmaModel.Proofs.Spin.Prediction.PeriodScales
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Logarithmic contraction depth
L5243 and L5253–L5263. All levels used in the contraction have comparable
remaining stiffness, with a polynomially large surplus averaging side.
-/

public section

namespace SigmaModel.MobRadialBounds

open SpinPredictionBounds

/-- A logarithmic number of halvings absorbs any prescribed power of the stiffness. -/
theorem contraction_depth (M : ℝ) (hM : 0 < M) :
    ∃ c : ℝ, 0 < c ∧ ∀ B ≥ 2, let h := ⌈c * Real.log B⌉₊
      B^M ≤ (2 : ℝ)^h ∧ (h : ℝ) ≤ (c + (Real.log 2)⁻¹) * Real.log B := by
  let c := M / Real.log 2
  have hlog₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hc : 0 < c := div_pos hM hlog₂
  refine ⟨c,hc,?_⟩
  intro B hB h
  have hlog : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  have hl := Nat.le_ceil (c * Real.log B)
  have hu := Nat.ceil_lt_add_one (mul_nonneg hc.le hlog)
  have hBpos : 0 < B := by linarith
  constructor
  · rw [← Real.rpow_natCast]
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hBpos _) (by positivity)).mp
    rw [Real.log_rpow hBpos, Real.log_rpow (by norm_num : (0:ℝ) < 2)]
    have hh := mul_le_mul_of_nonneg_right hl hlog₂.le
    have heq : c * Real.log B * Real.log 2 = M * Real.log B := by
      dsimp [c]
      field_simp
    rw [heq] at hh
    exact hh
  · have hlog' := Real.log_le_log (by norm_num : (0:ℝ) < 2) hB
    have h' : 1 ≤ (Real.log 2)⁻¹ * Real.log B := by
      rw [← div_eq_inv_mul, le_div_iff₀ hlog₂, one_mul]
      exact hlog'
    linarith only [hu,h']

/-- Extra logarithmic levels dominate any fixed power in the averaging side. -/
theorem averaging_side {L : ℕ} (hL : 2 ≤ L) {B M : ℝ} (hB : 1 ≤ B)
    {m : ℕ} (hm : M * Real.log B ≤ (m : ℝ) * Real.log L) :
    B^M ≤ (L : ℝ)^m := by
  have hL₀ : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hB₀ _) (pow_pos hL₀ _)).mp
  rw [Real.log_rpow hB₀, Real.log_pow]
  linarith

/-- On an interval of length at most a fixed multiple of log B, the remaining
stiffness stays within a factor two of its initial value, for large B. -/
theorem logarithmic_comparison (n L : ℕ) (hn : 3 ≤ n) (hL : 2 ≤ L)
    (K : ℝ) (hK : 0 ≤ K) :
    ∃ T : ℝ, 1 < T ∧ ∀ {β B B' : ℝ} {i r : ℕ},
      IsRemaining n β ((L:ℝ)^i) B → IsRemaining n β ((L:ℝ)^r) B' →
      i ≤ r → T ≤ B' → ((r-i:ℕ):ℝ) ≤ K * Real.log B → B/2 ≤ B' ∧ B' ≤ B := by
  have he : Filter.Eventually (fun B : ℝ =>
      2 * stiffGamma n L * K * Real.log B ≤ B/2) Filter.atTop := by
    have ht₀ : Filter.Tendsto (fun B : ℝ => Real.log B / B) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have ht := ht₀.eventually_le_const
      (show 0 < (4*(stiffGamma n L*K+1))⁻¹ by
        have := gamma_pos hn hL
        positivity)
    filter_upwards [ht, Filter.eventually_ge_atTop (1:ℝ)] with B hB hB₁
    have hBpos : 0 < B := by linarith
    have hgamma := gamma_pos hn hL
    have hD : 0 < 4*(stiffGamma n L*K+1) := by positivity
    have hh := (div_le_iff₀ hBpos).mp hB
    rw [mul_comm ((4*(stiffGamma n L*K+1))⁻¹) B, ← div_eq_mul_inv] at hh
    have hh' := (le_div_iff₀ hD).mp hh
    nlinarith only [hh', Real.log_nonneg hB₁]
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.1 he
  refine ⟨max 2 T, by linarith [le_max_left (2:ℝ) T],?_⟩
  intro β B B' i r hB hB' hir hBmin hgap
  have hmono := remaining_anti hn hL hB hB' hir
  have hspacing := (remaining_spacing hn hL hB hB' hir
    (by linarith [le_max_left (2:ℝ) T])).2
  have hlog := hT B ((le_max_right _ _).trans (hBmin.trans hmono))
  refine ⟨?_,hmono⟩
  have h := mul_le_mul_of_nonneg_left hgap (by
    have := gamma_pos hn hL
    positivity : 0 ≤ 2*stiffGamma n L)
  linarith only [h,hlog,hspacing]

/-- Choose one gap before the moment, leaving room for the reduction and the halvings. -/
theorem gap_interval (L shift : ℕ) (hL : 2 ≤ L) (g M : ℝ)
    (hg : 0 < g) (hM : 0 < M) :
    ∃ c K Cgap : ℝ, 0 < c ∧ 0 ≤ K ∧ 0 < Cgap ∧
    ∀ B ≥ 2, let h := ⌈c*Real.log B⌉₊
      B^M ≤ (2:ℝ)^h ∧ ((shift+h:ℕ):ℝ) ≤ K*Real.log B ∧
      ∀ i k : ℕ, i ≤ k → Cgap*Real.log B ≤ ((k-i:ℕ):ℝ) →
        i+shift+h ≤ k ∧ g*Real.log B ≤ ((k-(i+shift):ℕ):ℝ) ∧
        B^M ≤ (L:ℝ)^(k-(i+shift+h)) := by
  obtain ⟨c,hc,H⟩ := contraction_depth M hM
  have hlog₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hlogL : 0 < Real.log (L:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  let K := (shift:ℝ)/Real.log 2+c+(Real.log 2)⁻¹
  let Cgap := K+g+M/Real.log L
  refine ⟨c,K,Cgap,hc,by dsimp [K]; positivity,by dsimp [Cgap,K]; positivity,?_⟩
  intro B hB h
  have hlog := Real.log_nonneg (by linarith : 1 ≤ B)
  have hlog' := Real.log_le_log (by norm_num : (0:ℝ) < 2) hB
  obtain ⟨hpow,hh⟩ := H B hB
  have hshift : (shift:ℝ) ≤ (shift:ℝ)/Real.log 2*Real.log B := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hlog₂]
    gcongr
  have hspan : ((shift+h:ℕ):ℝ) ≤ K*Real.log B := by
    push_cast
    dsimp [K]
    linarith only [hshift,hh]
  refine ⟨hpow,hspan,fun i k hik hgap => ?_⟩
  have hgap' : K*Real.log B + g*Real.log B + M/Real.log L*Real.log B ≤ (k-i:ℕ) := by
    dsimp [Cgap] at hgap
    linarith
  have hglog := mul_nonneg hg.le hlog
  have hMlog := mul_nonneg (div_nonneg hM.le hlogL.le) hlog
  have hnat' : ((shift+h:ℕ):ℝ) ≤ ((k-i:ℕ):ℝ) := hspan.trans (by linarith)
  have hnat : shift+h ≤ k-i := by exact_mod_cast hnat'
  have hik' : i+shift+h ≤ k := by omega
  refine ⟨hik',?_,averaging_side hL (by linarith) ?_⟩
  · rw [Nat.cast_sub (show i+shift ≤ k by omega),Nat.cast_add]
    rw [Nat.cast_sub hik] at hgap'
    push_cast at hspan
    linarith [Nat.cast_nonneg (α := ℝ) h]
  · rw [Nat.cast_sub hik',Nat.cast_add,Nat.cast_add]
    rw [Nat.cast_sub hik] at hgap'
    push_cast at hspan
    have hh' : M/Real.log L*Real.log B ≤ (k:ℝ)-i-shift-h := by
      nlinarith only [hgap',hspan,mul_nonneg hg.le hlog]
    have := mul_le_mul_of_nonneg_right hh' hlogL.le
    rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hlogL.ne'] at this
    convert this using 1
    ring

end SigmaModel.MobRadialBounds
