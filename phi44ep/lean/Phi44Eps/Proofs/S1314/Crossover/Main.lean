module

public import Phi44Eps.Statements.S1314.Exits
import Phi44Eps.Proofs.S1314.Crossover.Transport
import Phi44Eps.Proofs.S1314.Exits.Main
import Phi44Eps.Proofs.S1314.Exits.Start
import Phi44Eps.Proofs.S8.CouplingSize.Size

/-!
# Proposition 13.6: crossover

Paper lines 4986–5034. Response growth gives the exit timing; the two
observables at their respective exits then obey the crossover bounds.
-/

public section

open Filter Set MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Crossover

private theorem log_sandwich {x y c C : ℝ} (hx : 0 < x) (hc : 0 < c)
    (hl : c*x ≤ y) (hu : y ≤ C*x) :
    0 < y ∧ |Real.log y - Real.log x| ≤ |Real.log c| + |Real.log C| := by
  have hy := (mul_pos hc hx).trans_le hl
  have hC := pos_of_mul_pos_left (hy.trans_le hu) hx.le
  have h1 := Real.log_le_log (mul_pos hc hx) hl
  have h2 := Real.log_le_log hy hu
  rw [Real.log_mul hc.ne' hx.ne'] at h1
  rw [Real.log_mul hC.ne' hx.ne'] at h2
  exact ⟨hy, abs_le.2 ⟨by linarith [neg_abs_le (Real.log c), abs_nonneg (Real.log C)],
    by linarith [le_abs_self (Real.log C), abs_nonneg (Real.log c)]⟩⟩

private theorem exp_bounds {x b l A ε E : ℝ} (hx : 0 < x) (hb : 0 < b) (hl : 0 < l)
    (h : |Real.log x - Real.log b - Real.log l/3| ≤ E+A*ε*Real.log l) :
    Real.exp (-E)*b*l^(1/3-A*ε) ≤ x ∧ x ≤ Real.exp E*b*l^(1/3+A*ε) := by
  have h1 : -E + Real.log b + (1/3-A*ε)*Real.log l ≤ Real.log x := by linarith [(abs_le.1 h).1]
  have h2 : Real.log x ≤ E + Real.log b + (1/3+A*ε)*Real.log l := by linarith [(abs_le.1 h).2]
  have hh (C p : ℝ) : Real.exp (C + Real.log b + p*Real.log l) = Real.exp C*b*l^p := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log hb, Real.rpow_def_of_pos hl, mul_comm p]
  have h3 := Real.exp_le_exp.mpr h1
  have h4 := Real.exp_le_exp.mpr h2
  rw [hh, Real.exp_log hx] at h3
  rw [hh, Real.exp_log hx] at h4
  exact ⟨h3, h4⟩

private theorem abs_le_of_mem_uIcc {s t : ℝ} (hs : s ∈ uIcc 0 t) : |s| ≤ |t| := by
  rcases le_total 0 t with h | h
  · rw [uIcc_of_le h] at hs
    rw [abs_of_nonneg hs.1, abs_of_nonneg h]
    exact hs.2
  · rw [uIcc_comm, uIcc_of_le h] at hs
    rw [abs_of_nonpos hs.2, abs_of_nonpos h]
    exact neg_le_neg hs.1

private theorem chi_log {ε K R x c C : ℝ} (hK : 1 ≤ K) (hR : K ≤ R)
    (he : 0 < ε) (he1 : ε ≤ 1) (hc : 0 < c)
    (hl : c*R^alphaExp ε ≤ x) (hu : x ≤ C*R^alphaExp ε) :
    0 < x ∧ |Real.log x - alphaExp ε * Real.log (R/K)| ≤
      |Real.log c| + |Real.log C| + 2*Real.log K := by
  have hK0 := zero_lt_one.trans_le hK
  have hR0 := hK0.trans_le hR
  obtain ⟨hx, h⟩ := log_sandwich (Real.rpow_pos_of_pos hR0 _) hc hl hu
  rw [Real.log_rpow hR0] at h
  have hα : 0 ≤ alphaExp ε := by unfold alphaExp; linarith
  have hα2 : alphaExp ε ≤ 2 := by unfold alphaExp; linarith
  have h1 := mul_nonneg hα (Real.log_nonneg hK)
  have h2 := mul_le_mul_of_nonneg_right hα2 (Real.log_nonneg hK)
  rw [Real.log_div hR0.ne' hK0.ne']
  exact ⟨hx, abs_le.2 ⟨by linarith [(abs_le.1 h).1], by linarith [(abs_le.1 h).2]⟩⟩

private theorem magn_log {ε K R x γ m L c C cG CG : ℝ} (hK : 1 ≤ K) (hR : K ≤ R)
    (he : 0 < ε) (he1 : ε ≤ 1) (hc : 0 < c)
    (hγ : 0 < γ) (hm : 0 < m) (hL : 0 < L) (hcG : 0 < cG)
    (hlG : cG*L ≤ (R/K)^ε*m/γ) (huG : (R/K)^ε*m/γ ≤ CG*L)
    (hl : c*R^(-((3-alphaExp ε)/2))*γ^(-(1/2:ℝ)) ≤ x)
    (hu : x ≤ C*R^(-((3-alphaExp ε)/2))*γ^(-(1/2:ℝ))) :
    0 < x ∧ |Real.log x + alphaExp ε/2*Real.log (R/K) +
      Real.log m/2 - Real.log L/2| ≤
      |Real.log c|+|Real.log C|+|Real.log cG|+|Real.log CG|+2*Real.log K := by
  have hK0 := zero_lt_one.trans_le hK
  have hR0 := hK0.trans_le hR
  have hρ := div_pos hR0 hK0
  obtain ⟨_, hG⟩ := log_sandwich hL hcG hlG huG
  rw [Real.log_div (by positivity : 0 < (R/K)^ε*m).ne' hγ.ne',
    Real.log_mul (Real.rpow_pos_of_pos hρ _).ne' hm.ne', Real.log_rpow hρ] at hG
  obtain ⟨hx, h⟩ := log_sandwich (mul_pos (Real.rpow_pos_of_pos hR0 _) (Real.rpow_pos_of_pos hγ _))
    hc (by simpa only [mul_assoc] using hl) (by simpa only [mul_assoc] using hu)
  rw [Real.log_mul (Real.rpow_pos_of_pos hR0 _).ne' (Real.rpow_pos_of_pos hγ _).ne',
    Real.log_rpow hR0, Real.log_rpow hγ] at h
  have hα : 3-alphaExp ε+ε = alphaExp ε := by unfold alphaExp; ring
  have hα1 : 0 ≤ (3-alphaExp ε)/2 := by unfold alphaExp; linarith
  have hα2 : (3-alphaExp ε)/2 ≤ 2 := by unfold alphaExp; linarith
  have h1 := mul_nonneg hα1 (Real.log_nonneg hK)
  have h2 := mul_le_mul_of_nonneg_right hα2 (Real.log_nonneg hK)
  have h3 := congrArg (fun z : ℝ => z*Real.log (R/K)/2) hα
  have h4 : Real.log R = Real.log (R/K) + Real.log K := by rw [Real.log_div hR0.ne' hK0.ne']; ring
  rw [h4] at h
  have h5 : 0 ≤ |Real.log cG|+|Real.log CG| := by positivity
  exact ⟨hx, abs_le.2 ⟨by linarith only [(abs_le.1 h).1, (abs_le.1 hG).1, h3, h1, h2, h5],
    by linarith only [(abs_le.1 h).2, (abs_le.1 hG).2, h3, h1, h2, h5]⟩⟩

end Phi44Eps.Proofs.Crossover

namespace Phi44Eps.Proofs

open _root_.Phi44Eps.Proofs.Crossover

/-- Proposition 13.6 (p.crossover), paper lines 4986–5034. -/
theorem crossover : Phi44Eps.Crossover.Stmt := by
  filter_upwards [exists_growth, nearCriticalExitLength, nearCriticalExitTiming, nearCriticalExitObservables,
    NearCriticalExit.exists_start] with Cw hgrowth hlength htime hobs hstart
  have hK := forStaticConstants_bounds Cw (δ₀ := 1) one_pos
    (G := fun _ => 1) (fun _ _ => one_pos) (fun _ _ => 1)
  refine ((((hgrowth.and hlength).and (htime.and hobs)).and hstart).and hK).mono fun K _ h => ?_
  obtain ⟨⟨⟨⟨⟨A, B, cG, CG, hA, hB, hcG, hCG, eG, heG, growth⟩, ⟨tL, htL, eL, heL, lengths⟩⟩,
    ⟨⟨tT, htT, cT, hcT, CT, eT, heT, times⟩, ⟨tO, htO, co, hco, Co, eO, heO, obs⟩⟩⟩,
    ⟨tS, htS, eS, heS, start⟩⟩, _, _, hK1⟩ := h
  let D := B+|Real.log CT|+|Real.log (cT/2)|
  let J := Real.log 2+D
  let N := D+(2*A+2)*J
  let E := N+|Real.log co|+|Real.log Co|+|Real.log cG|+|Real.log CG|+2*Real.log K.Rstar
  let t₀ := min (min tL tT) (min (min tO tS) (Real.exp (-2*(2*D+1))))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hJ : 0 ≤ J := add_nonneg (Real.log_nonneg (by norm_num)) hD
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have ht₀ : 0 < t₀ := lt_min (lt_min htL htT) (lt_min (lt_min htO htS) (Real.exp_pos _))
  have ht₀1 : t₀ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans
    (Real.exp_le_one_iff.2 (by linarith)))
  have heA : 0 < 1/(6*(A+1)) := by positivity
  refine ⟨t₀, ht₀, ht₀1, 2*A+1, Real.exp (-E), Real.exp E, Real.exp_pos _,
    min (min eG eL) (min (min eT eO) (min eS (min 1 (1/(6*(A+1)))))),
    lt_min (lt_min heG heL) (lt_min (lt_min heT heO) (lt_min heS (lt_min one_pos heA))), ?_⟩
  intro ε he he' g hg t ht ht' l hl
  subst l
  simp only [lt_min_iff] at he'
  obtain ⟨⟨heG', heL'⟩, ⟨⟨heT', heO'⟩, heS', he1, heA'⟩⟩ := he'
  have hsmall : A*ε ≤ 1/6 := by
    have hh := (lt_div_iff₀ (show 0 < 6*(A+1) by positivity)).1 heA'
    linarith
  have hK0 := zero_lt_one.trans_le hK1
  have htL' : t ≤ tL := ht'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htT' : t ≤ tT := ht'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htO' : t ≤ tO := ht'.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have htS' : t ≤ tS := ht'.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have htExp : t ≤ Real.exp (-2*(2*D+1)) := ht'.trans ((min_le_right _ _).trans (min_le_right _ _))
  let m := (min g 1).toReal
  let α := alphaExp ε
  let l := crossoverFactor ε g (t^(-(1/α)))
  have hα : 0 < α := by dsimp [α, alphaExp]; linarith
  have hm : 0 < m := CouplingSize.min_toReal_pos hg
  have hl : 0 < l := zero_lt_one.trans_le (ell_one_le he (by
    apply Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht (ht'.trans ht₀1)
    exact neg_nonpos.2 (div_nonneg zero_le_one hα.le)))
  have hh (q : ℝ) (hq : |q| = t) :
      let R := exitLength K.Rstar K.δ ε g q
      let L := crossoverFactor ε g (R/K.Rstar)
      let γ := runningCoupling ε g (nearCriticalMass ε g q) R
      K.Rstar ≤ R ∧ 0 < γ ∧ cG*L ≤ (R/K.Rstar)^ε*m/γ ∧
        (R/K.Rstar)^ε*m/γ ≤ CG*L ∧
        |α*Real.log (R/K.Rstar)+Real.log t-Real.log l/3| ≤ N+(2*A+1)*ε*Real.log l ∧
        |-(α/2)*Real.log (R/K.Rstar)-Real.log t/2+Real.log L/2-Real.log l/3| ≤ N+(2*A+1)*ε*Real.log l := by
    dsimp only
    let R := exitLength K.Rstar K.δ ε g q
    have hq0 : q ≠ 0 := by intro h; rw [h, abs_zero] at hq; linarith
    obtain ⟨_, hR, _, hw⟩ := lengths ε he heL' g hg q hq0 (hq ▸ htL')
    have hferro (s : ℝ) (hs : s ∈ uIcc 0 q) : IsFerroParam g (-nearCriticalMass ε g s) :=
      (start ε he heS' g hg).ferro s ((abs_le_of_mem_uIcc hs).trans (hq ▸ htS'))
    have hG' (s : ℝ) (hs : s ∈ uIcc 0 q) (r : ℝ) (hr : r ∈ Icc K.Rstar R) :=
      growth ε he heG' g (nearCriticalMass ε g s) (hferro s hs) r R hr.1 hr.2 (hw s hs)
    obtain ⟨_, _, hi, hj, hk, hupper, hlower⟩ := times ε he heT' g hg q hq0 (hq ▸ htT') R rfl
    have htim := timing_log hK0 hR.le hq0 he he1.le hA (hsmall.trans (by norm_num)) hcT hi hj hk hupper hlower
      (fun s hs r hr => (hG' s hs r hr).2.2.2)
    rw [hq] at htim
    have hρ : 1 ≤ R/K.Rstar := (le_div_iff₀ hK0).2 (by simpa using hR.le)
    have htrans := transport he he1.le hA hD hsmall ht htExp hρ htim
    obtain ⟨hγ, hg1, hg2, _, _⟩ := hG' q right_mem_uIcc K.Rstar ⟨le_rfl, hR.le⟩
    exact ⟨hR.le, hγ, hg1, hg2, htrans.1, htrans.2⟩
  let Rp := exitLength K.Rstar K.δ ε g t
  let Rm := exitLength K.Rstar K.δ ε g (-t)
  obtain ⟨hRp, _, _, _, htimep, _⟩ := hh t (abs_of_pos ht)
  obtain ⟨hRm, hγm, hg1, hg2, _, htimem⟩ := hh (-t) (by rw [abs_neg, abs_of_pos ht])
  obtain ⟨hχfin, hχl, hχu⟩ := (obs ε he heO' g hg t ht.ne' (by rwa [abs_of_pos ht]) Rp rfl).1 ht
  obtain ⟨hMlim, _, hMl, hMu⟩ := (obs ε he heO' g hg (-t) (neg_ne_zero.2 ht.ne')
    (by rwa [abs_neg, abs_of_pos ht]) Rm rfl).2 (neg_neg_of_pos ht)
  obtain ⟨hχpos, hχlog⟩ := chi_log hK1 hRp he he1.le hco hχl hχu
  obtain ⟨hMpos, hMlog⟩ := magn_log hK1 hRm he he1.le hco hγm hm
    (zero_lt_one.trans_le (ell_one_le he ((le_div_iff₀ hK0).2 (by simpa using hRm)))) hcG hg1 hg2 hMl hMu
  let χ := (susceptibility ε g (nearCriticalMass ε g t) 0).toReal
  let M := spontMagnetisation ε g (nearCriticalMass ε g (-t))
  have hχ' : |Real.log χ - Real.log t⁻¹ - Real.log l/3| ≤ E+(2*A+1)*ε*Real.log l := by
    rw [Real.log_inv]
    dsimp [E]
    exact abs_le.2 ⟨by linarith only [(abs_le.1 hχlog).1, (abs_le.1 htimep).1, abs_nonneg (Real.log cG), abs_nonneg (Real.log CG)],
      by linarith only [(abs_le.1 hχlog).2, (abs_le.1 htimep).2, abs_nonneg (Real.log cG), abs_nonneg (Real.log CG)]⟩
  have hM' : |Real.log M - Real.log ((t/m)^(1/2:ℝ)) - Real.log l/3| ≤ E+(2*A+1)*ε*Real.log l := by
    rw [Real.log_rpow (div_pos ht hm), Real.log_div ht.ne' hm.ne']
    dsimp [E]
    exact abs_le.2 ⟨by linarith only [(abs_le.1 hMlog).1, (abs_le.1 htimem).1],
      by linarith only [(abs_le.1 hMlog).2, (abs_le.1 htimem).2]⟩
  obtain ⟨hχL, hχU⟩ := exp_bounds hχpos (inv_pos.2 ht) hl hχ'
  obtain ⟨hML, hMU⟩ := exp_bounds hMpos (Real.rpow_pos_of_pos (div_pos ht hm) _) hl hM'
  exact ⟨hχfin, hχL, hχU, hMlim, hML, hMU⟩

end Phi44Eps.Proofs
