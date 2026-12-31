module

public import SigmaModel.Statements.Replace.Spread
public import SigmaModel.Proofs.Replace.Sobolev.WeightedEnergy

/-! CompactReplaceRecursion, P2:L1361–1369. -/

public section

namespace SigmaModel

open Compact Replace

private theorem normalized_recursion {H J S l m u d t Q V Q' V' Z : ℝ}
    {k : ℕ} (hk : 2 ≤ k) (hH : 0 < H) (hJ : 0 < J) (hS : 1 ≤ S)
    (hl : 0 < l) (hm : 1 ≤ m) (hu : 0 < u)
    (hd : 0 ≤ d) (ht : 0 ≤ t) (hQ : 0 ≤ Q) (hZ : 0 ≤ Z)
    (hsmall : Q' ≤ 8 * (V' + Z)) (hlarge : V ≤ 8 * (Q + Z))
    (hhigh : V' ≤ H * m ^ (-2+2/(k:ℝ)) * (V + l^2*u^2*t))
    (hcompare : Z ≤ J * S * l^2 * u^2 * d) :
    Q' / S / (l/m*u)^2 ≤
      ((64*H+8)*(J+1)) * m ^ (2/(k:ℝ)) * (Q / S / (l*u)^2) +
      ((64*H+8)*(J+1)) * m^2 * (d+t) := by
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hS0 : 0 < S := lt_of_lt_of_le zero_lt_one hS
  have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  let r := m ^ (-2+2/(k:ℝ))
  have hr : 0 ≤ r := Real.rpow_nonneg hm0.le _
  have hr1 : r ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos hm
    have : (2:ℝ)/k ≤ 1 := (div_le_iff₀ hk0).2 (by linarith)
    linarith
  have htail : l^2*u^2*t ≤ S*l^2*u^2*t := by
    have h : 0 ≤ l^2*u^2*t := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hS) h]
  have hV' : V' ≤ H*r*(8*(Q+Z)+l^2*u^2*t) :=
    hhigh.trans (mul_le_mul_of_nonneg_left (add_le_add_left hlarge _) (by positivity))
  have hZr : r*Z ≤ Z := by nlinarith [mul_nonneg (sub_nonneg.mpr hr1) hZ]
  have htr : r*(l^2*u^2*t) ≤ S*l^2*u^2*t := by
    calc
      _ ≤ 1*(l^2*u^2*t) := mul_le_mul_of_nonneg_right hr1 (by positivity)
      _ ≤ _ := by simpa using htail
  have hbound : Q' ≤ 64*H*r*Q + (64*H+8)*Z + 8*H*(S*l^2*u^2*t) := by
    linarith [mul_le_mul_of_nonneg_left hZr (show 0 ≤ 64*H by positivity),
      mul_le_mul_of_nonneg_left htr (show 0 ≤ 8*H by positivity)]
  let B := (64*H+8)*(J+1)
  have hB1 : 64*H ≤ B := by dsimp [B]; nlinarith
  have hB2 : (64*H+8)*J ≤ B := by dsimp [B]; nlinarith
  have hB3 : 8*H ≤ B := by dsimp [B]; nlinarith
  have hb : Q' ≤ B*r*Q + B*S*l^2*u^2*(d+t) := by
    have h1 := mul_le_mul_of_nonneg_right hB1 (mul_nonneg hr hQ)
    have h2 := mul_le_mul_of_nonneg_left hcompare (show 0 ≤ 64*H+8 by positivity)
    have h3 := mul_le_mul_of_nonneg_right hB2 (show 0 ≤ S*l^2*u^2*d by positivity)
    have h4 := mul_le_mul_of_nonneg_right hB3 (show 0 ≤ S*l^2*u^2*t by positivity)
    linarith
  have hrpow : r*m^2 = m ^ (2/(k:ℝ)) := by
    dsimp [r]
    rw [← Real.rpow_natCast m 2, ← Real.rpow_add hm0]
    congr 1
    push_cast
    ring
  calc
    _ ≤ (B*r*Q + B*S*l^2*u^2*(d+t)) / S / (l/m*u)^2 :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hb hS0.le) (by positivity)
    _ = B * m ^ (2/(k:ℝ)) * (Q / S / (l*u)^2) + B*m^2*(d+t) := by
      rw [← hrpow]
      field_simp

theorem CompactReplaceRecursion.proof_of (hminimum : CompactReplaceMinimum.Stmt)
    (hcompare : CompactReplaceCompare.Stmt) (hhigher : CompactReplaceHigherIntegrability.Stmt) :
    CompactReplaceRecursion.Stmt := by
  intro c C rate hc hC hrate k hk
  obtain ⟨J, hJ, hcomp⟩ := hcompare c C rate hc hC hrate
  obtain ⟨H, η, hH, hη, hhigh⟩ := hhigher c C rate hc hC hrate k hk
  refine ⟨(64*H+8)*(J+1), η, by positivity, hη, ?_⟩
  intro CL cr agr hCL hcr hagr
  obtain ⟨τ₀, u₀, hτ₀, hu₀, hu₁, hcmp⟩ := hcomp CL cr agr hCL hcr hagr
  refine ⟨τ₀, u₀, hτ₀, hu₀, hu₁, ?_⟩
  intro ε hε R inst P hquad hreg hlocal hτ hu hstat l m hl hlu hm hml
  have hvalid := hlocal.1
  have hd : 0 < P.d.δ := hvalid.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hζ : 0 < P.d.ζ := hvalid.2.2.1
  have hu0 : 0 < P.u := hd.trans_le hlocal.2.2.1
  have hR : 3 ≤ R := by
    have h := hlocal.2.2.2.1
    have hp : 0 ≤ P.d.δ ^ (-5/4:ℝ) := by positivity
    have hS : 0 ≤ (P.s₀ : ℝ) := by positivity
    have : (3:ℝ) ≤ R := by linarith
    exact_mod_cast this
  let q := Replace.ambient P.q
  obtain ⟨v, hv, _, heuler⟩ :=
    hminimum c C rate hc hC hrate R hR P.d hvalid P.Kbar hquad.2.1
      q (ball P.x (radius (l/2)))
  have hcomp' := hcmp ε hε R P hquad hreg hlocal hτ hu hstat l hl hlu v hv heuler
  have hhigh' := hhigh ε hε R P hquad hlocal (hu.trans hu₁) l hl hlu v hv heuler m hm hml
  have hlam : 0 ≤ lambda P.d := by unfold lambda; positivity
  have hs : 1 ≤ scale (lambda P.d) P.u := by
    unfold scale
    linarith [mul_nonneg hlam (Real.sqrt_nonneg P.u)]
  have hsmall := energy_le_eight_add hlam q v (insideBonds (ball P.x (radius (l/m))))
  have hlarge := energy_le_eight_add hlam v q (insideBonds (ball P.x (radius l)))
  rw [energy_sub_swap (lambda P.d) v q] at hlarge
  have hQ := energy_nonneg hlam q (insideBonds (ball P.x (radius l)))
  have hZ := energy_nonneg hlam (q-v) Finset.univ
  have herror : 0 ≤ ε^2/l+(l*P.u)^(5/3:ℝ) := by positivity
  have h := normalized_recursion hk hH hJ hs (show 0 < l by linarith)
    (show 1 ≤ m by linarith) hu0 herror (Real.exp_pos _).le hQ hZ
    hsmall hlarge hhigh' hcomp'
  simpa only [Problem.F, Replace.F, E, q] using h

end SigmaModel
