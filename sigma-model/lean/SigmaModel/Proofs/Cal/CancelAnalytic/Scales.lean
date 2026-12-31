module

public import SigmaModel.Defs.Cal.Setup
import SigmaModel.Proofs.Point.Susceptibility.Scales

/-!
# Sides and strengths along a lag, P2:L4891

For `CalCancelAnalytic`: powers of the logarithm against the strength, the strengths of the
levels within a lag, and the reference sides of those levels.
-/

public section

namespace SigmaModel.CalCancelAnalytic

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal

/-- The square of the logarithm is below any multiple of the fourth root. -/
theorem logScale_sq_le (δ : ℝ) (hδ : 0 < δ) :
    ∃ b₁ : ℝ, 1 ≤ b₁ ∧ ∀ b ≥ b₁, 0 ≤ logScale b ∧ (1+logScale b)^2 ≤ δ*b^(1/4 : ℝ) := by
  refine ⟨max 2 ((1089/δ)^(8 : ℕ)), le_trans one_le_two (le_max_left _ _), fun b hb => ?_⟩
  have hb2 : 2 ≤ b := (le_max_left _ _).trans hb
  have hb0 : 0 < b := by linarith
  have hl0 : 0 ≤ logScale b := Real.log_nonneg (by linarith)
  refine ⟨hl0, ?_⟩
  have hu1 : 1 ≤ b^(1/16 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have h1 : logScale b ≤ 32*b^(1/16 : ℝ) := by
    have h := Real.log_le_rpow_div hb0.le (ε := 1/16) (by norm_num)
    have h' : Real.log (2+b) ≤ Real.log (b^2) := Real.log_le_log (by linarith) (by nlinarith)
    rw [Real.log_pow] at h'
    push_cast at h'
    unfold logScale
    linarith
  have hv : 1089/δ ≤ b^(1/8 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hb)
      (by norm_num : (0 : ℝ) ≤ 1/8)
    rwa [show (1/8 : ℝ) = ((8 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast (by positivity) (by norm_num),
      show ((8 : ℕ) : ℝ)⁻¹ = 1/8 by norm_num] at h
  have h2 : (b^(1/16 : ℝ))^2 = b^(1/8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]; norm_num
  have h3 : b^(1/8 : ℝ)*b^(1/8 : ℝ) = b^(1/4 : ℝ) := by
    rw [← Real.rpow_add hb0]; norm_num
  rw [div_le_iff₀ hδ] at hv
  calc (1+logScale b)^2 ≤ (33*b^(1/16 : ℝ))^2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
    _ = 1089*b^(1/8 : ℝ) := by rw [mul_pow, h2]; norm_num
    _ ≤ (b^(1/8 : ℝ)*δ)*b^(1/8 : ℝ) := mul_le_mul_of_nonneg_right hv (by positivity)
    _ = δ*b^(1/4 : ℝ) := by rw [← h3]; ring

/-- For a large strength the patch is small against the noise and against the strength, and
the lag is below half the strength over `CL`. P2:L4889–4891. -/
theorem numbers (Dp D₁ CL κ : ℝ) (hDp : 0 < Dp) (hD₁ : 0 < D₁) (hCL : 0 < CL) (hκ : 0 < κ) :
    ∃ b₁ : ℝ, 1 ≤ b₁ ∧ ∀ b ≥ b₁, 0 ≤ logScale b ∧
      100*(⌈Dp*logScale b⌉₊ : ℝ)*b^(-(1/4 : ℝ)) ≤ 1 ∧
      (⌈Dp*logScale b⌉₊ : ℝ) < κ*b ∧
      ∀ h : ℕ, h ≤ ⌈D₁*logScale b+logScale b^2⌉₊ → (h : ℝ) ≤ b/(2*CL) := by
  set δ : ℝ := min (1/(100*(Dp+1))) (min (1/(2*CL*(D₁+1))) (κ/(Dp+1))) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨b₁, hb₁, hsmall⟩ := logScale_sq_le δ hδ0
  refine ⟨b₁, hb₁, fun b hb => ?_⟩
  have hb1 : 1 ≤ b := hb₁.trans hb
  have hb0 : 0 < b := by linarith
  obtain ⟨hl0, hl2⟩ := hsmall b hb
  set lb : ℝ := logScale b with hlb
  set ε : ℝ := b^(-(1/4 : ℝ)) with hε
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hb0 _
  have hroot : b^(1/4 : ℝ) ≤ b := by
    conv_rhs => rw [← Real.rpow_one b]
    exact Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num)
  have hsq : (1+lb)^2 ≤ δ*b := hl2.trans (mul_le_mul_of_nonneg_left hroot hδ0.le)
  have hlin : 1+lb ≤ (1+lb)^2 := le_self_pow₀ (by linarith) two_ne_zero
  have hmlt : (⌈Dp*lb⌉₊ : ℝ) < (Dp+1)*(1+lb) := by
    refine (Nat.ceil_lt_add_one (mul_nonneg hDp.le hl0)).trans_le ?_
    have e : (Dp+1)*(1+lb) = Dp*lb+1+(Dp+lb) := by ring
    linarith
  refine ⟨hl0, ?_, ?_, fun h hh => ?_⟩
  · have h1 : (1+lb) ≤ δ*b^(1/4 : ℝ) := hlin.trans hl2
    have h2 : b^(1/4 : ℝ)*ε = 1 := by
      rw [hε, ← Real.rpow_add hb0, add_neg_cancel, Real.rpow_zero]
    have h3 : (1+lb)*ε ≤ 1/(100*(Dp+1)) := by
      refine (mul_le_mul_of_nonneg_right h1 hε0.le).trans ?_
      rw [mul_assoc, h2, mul_one]
      exact min_le_left _ _
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 100*(Dp+1) by positivity)
    rw [mul_one_div_cancel (by positivity)] at h4
    refine le_trans ?_ h4
    calc 100*(⌈Dp*lb⌉₊ : ℝ)*ε ≤ 100*((Dp+1)*(1+lb))*ε := by gcongr
      _ = 100*(Dp+1)*((1+lb)*ε) := by ring
  · have h4 : δ ≤ κ/(Dp+1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h4
    refine hmlt.trans_le ?_
    calc (Dp+1)*(1+lb) ≤ (Dp+1)*(δ*b) :=
          mul_le_mul_of_nonneg_left (hlin.trans hsq) (by positivity)
      _ = (δ*(Dp+1))*b := by ring
      _ ≤ κ*b := mul_le_mul_of_nonneg_right h4 hb0.le
  · have h1 : (h : ℝ) ≤ D₁*lb + lb^2 + 1 :=
      le_trans (Nat.cast_le.mpr hh) (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : D₁*lb + lb^2 + 1 ≤ (D₁+1)*(1+lb)^2 := by
      have e : (D₁+1)*(1+lb)^2 = D₁*lb + lb^2 + 1 + (D₁*(1+lb+lb^2) + 2*lb) := by ring
      have : 0 ≤ D₁*(1+lb+lb^2) := mul_nonneg hD₁.le (by positivity)
      linarith
    have h3 : (D₁+1)*δ ≤ 1/(2*CL) := by
      have h4 : δ ≤ 1/(2*CL*(D₁+1)) := (min_le_right _ _).trans (min_le_left _ _)
      refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
      field_simp
    calc (h : ℝ) ≤ (D₁+1)*(1+lb)^2 := h1.trans h2
      _ ≤ (D₁+1)*(δ*b) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = ((D₁+1)*δ)*b := by ring
      _ ≤ (1/(2*CL))*b := mul_le_mul_of_nonneg_right h3 hb0.le
      _ = b/(2*CL) := by ring

variable {s : Schedule} {hs : s.Valid}

/-- Within a lag below half the starting strength over `CL`, strengths stay comparable. -/
theorem strength_lower (r : Rules) (D : Chain s hs) (hC : 0 < r.CL)
    (hD : D.ClockBounds r.CL r.C₁ r.cρ r.ρ) (i₀ i : Fin (s.J+1))
    (hlag : ((i.val-i₀.val : ℕ) : ℝ) ≤ D.b i₀.val/(2*r.CL)) :
    D.b i₀.val/(2*r.CL^2) ≤ D.b i.val ∧ 1 ≤ D.b i.val := by
  obtain ⟨-, -, hH, -, hcomp, -⟩ := hD
  have hi : i.val ≤ s.J := Nat.lt_succ_iff.mp i.isLt
  have h0 : i₀.val ≤ s.J := Nat.lt_succ_iff.mp i₀.isLt
  refine ⟨?_, hs.2.2.2.2.1.trans (hH _ hi)⟩
  have hup := (hcomp _ h0).2.2
  have hlow := (hcomp _ hi).2.1
  have hsub : ((s.J-i₀.val : ℕ) : ℝ) ≤ ((s.J-i.val : ℕ) : ℝ) + ((i.val-i₀.val : ℕ) : ℝ) := by
    exact_mod_cast (show s.J-i₀.val ≤ (s.J-i.val)+(i.val-i₀.val) by omega)
  have h1 : D.b i₀.val/r.CL ≤ s.H+((s.J-i₀.val : ℕ) : ℝ) := by
    rw [div_le_iff₀ hC, mul_comm]; exact hup
  have h2 : D.b i₀.val/(2*r.CL) ≤ s.H+((s.J-i.val : ℕ) : ℝ) := by
    have e : D.b i₀.val/r.CL = 2*(D.b i₀.val/(2*r.CL)) := by field_simp
    linarith
  refine le_trans ?_ hlow
  rw [show D.b i₀.val/(2*r.CL^2) = D.b i₀.val/(2*r.CL)/r.CL by ring]
  exact div_le_div_of_nonneg_right h2 hC.le

/-- The reference side of a level is at least linear in its strength. -/
theorem side_lower (r : Rules) (D : Chain s hs) (ha : 0 < r.a) (hL : s.L = r.L)
    (hR : r.a*rBeta s.n s.β ≤ s.R) (hD : D.ClockBounds r.CL r.C₁ r.cρ r.ρ)
    (i : Fin (s.J+1)) (hb : 1 ≤ D.b i.val) :
    4*r.a*Real.exp (-r.C₁)*(D.b i.val/((s.n : ℝ)-2)) ≤ s.sideAt true i := by
  obtain ⟨-, -, -, -, hcomp, -⟩ := hD
  have hi : i.val ≤ s.J := Nat.lt_succ_iff.mp i.isLt
  have hL0 : 0 < s.L := lt_of_lt_of_le two_pos hs.2.1
  have hmesh : 0 < s.mesh := hs.2.2.2.1
  -- the integer bound
  have hnat : 4*s.R ≤ s.sideAt true i * s.L^i.val := by
    have hside : s.sideAt true i = referenceTerminal s.mesh s.R s.J s.L * s.L^(s.J-i.val) := by
      simp [Schedule.sideAt, referenceSide]
    have hceil : 4*(side s.L s.R s.J+1) ≤ referenceTerminal s.mesh s.R s.J s.L := by
      unfold referenceTerminal
      generalize 4*(side s.L s.R s.J+1) = x
      have h1 := Nat.div_add_mod (x+s.mesh-1) s.mesh
      have h2 := Nat.mod_lt (x+s.mesh-1) hmesh
      omega
    have hR' : s.R ≤ (side s.L s.R s.J+1)*s.L^s.J := by
      have h := Nat.lt_div_mul_add (a := s.R) (pow_pos hL0 s.J)
      unfold side
      rw [add_mul, one_mul]
      exact h.le
    calc 4*s.R ≤ 4*((side s.L s.R s.J+1)*s.L^s.J) := Nat.mul_le_mul_left _ hR'
      _ = (4*(side s.L s.R s.J+1))*s.L^s.J := by rw [mul_assoc]
      _ ≤ referenceTerminal s.mesh s.R s.J s.L * s.L^s.J := Nat.mul_le_mul_right _ hceil
      _ = s.sideAt true i * s.L^i.val := by
          rw [hside, mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
  have hreal : 4*(s.R : ℝ) ≤ (s.sideAt true i : ℝ)*(s.L : ℝ)^i.val := by exact_mod_cast hnat
  have hLr : (0 : ℝ) < (s.L : ℝ)^i.val := pow_pos (by exact_mod_cast hL0) _
  -- the weak scale at this level
  have hlog := (abs_le.mp (hcomp _ hi).1).2
  have hexp : rBeta s.n (D.b i.val)*(s.L : ℝ)^i.val*Real.exp (-r.C₁) ≤ rBeta s.n s.β := by
    have e : (s.L : ℝ)^i.val = Real.exp (i.val*Real.log r.L) := by
      rw [← hL, Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hL0)]
    rw [e, rBeta, rBeta, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [← hL]
    linarith
  have hr := PointSusceptibilityTools.rBeta_lower hs.1 hb
  refine le_of_mul_le_mul_right ?_ hLr
  calc 4*r.a*Real.exp (-r.C₁)*(D.b i.val/((s.n : ℝ)-2))*(s.L : ℝ)^i.val
      ≤ 4*r.a*Real.exp (-r.C₁)*rBeta s.n (D.b i.val)*(s.L : ℝ)^i.val := by gcongr
    _ = 4*r.a*(rBeta s.n (D.b i.val)*(s.L : ℝ)^i.val*Real.exp (-r.C₁)) := by ring
    _ ≤ 4*r.a*rBeta s.n s.β := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ 4*(s.R : ℝ) := by rw [mul_assoc]; linarith
    _ ≤ (s.sideAt true i : ℝ)*(s.L : ℝ)^i.val := hreal

/-- Patches of a radius below a fixed multiple of the starting strength fit in the sides of all
levels within the lag. P2:L4891. -/
theorem patch_lt_side (r : Rules) (D : Chain s hs) (ha : 0 < r.a) (hCL : 0 < r.CL)
    (hchain : r.ChainInput D) (i₀ i : Fin (s.J+1)) (m : ℕ)
    (hlag : ((i.val-i₀.val : ℕ) : ℝ) ≤ D.b i₀.val/(2*r.CL))
    (hm : (m : ℝ) < r.a*Real.exp (-r.C₁)/(2*r.CL^2*((s.n : ℝ)-2))*D.b i₀.val) :
    4*m < s.sideAt true i := by
  obtain ⟨-, hsL, -, -, hR, -, -, -, -, hclock, -⟩ := hchain
  obtain ⟨hbi, hbi1⟩ := strength_lower r D hCL hclock i₀ i hlag
  have h1 := side_lower r D ha hsL hR hclock i hbi1
  have hn2 : (0 : ℝ) < (s.n : ℝ)-2 := by
    have : (3 : ℝ) ≤ s.n := by exact_mod_cast hs.1
    linarith
  have h2 : 4*r.a*Real.exp (-r.C₁)*(D.b i₀.val/(2*r.CL^2)/((s.n : ℝ)-2)) ≤
      s.sideAt true i := le_trans (by gcongr) h1
  have h3 : 4*(r.a*Real.exp (-r.C₁)/(2*r.CL^2*((s.n : ℝ)-2))*D.b i₀.val) =
      4*r.a*Real.exp (-r.C₁)*(D.b i₀.val/(2*r.CL^2)/((s.n : ℝ)-2)) := by
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have : (4*m : ℝ) < s.sideAt true i := by linarith
  exact_mod_cast this

end SigmaModel.CalCancelAnalytic
