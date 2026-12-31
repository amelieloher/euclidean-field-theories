module

public import SigmaModel.Statements.Del.Profiles
public import SigmaModel.Proofs.Del.CompactProfile.Quadratic
public import SigmaModel.Proofs.Del.CompactProfile.Remainder
public import SigmaModel.Proofs.Pred.Incoming.ScalarHessian

/-!
# DelCompactProfileEnergy, P2:L3978–3992
The plane sampling estimate, folded and strip comparisons, and localized increment
give the energy cost of inserting one sphere at any translated centre.
-/

public section

namespace SigmaModel

open Compact Del Stiff SigmaModel.Pred
open DelCompactProfileEnergy

private theorem compact_profile_entry {L R : ℕ} [NeZero R]
    {α A E rate J a k : ℝ} (hα : 0 ≤ α) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (_hk : 0 < k) (hka : 2*k ≤ a) (hkr : 2*k ≤ rate) (hJ : 0 ≤ J)
    {K Kbar : Matrix (Site R R) (Site R R) ℝ}
    (hs : StripBound L α A E rate K Kbar)
    (hb : ∀ x y, |Kbar x y| ≤ J * Real.exp (-a * siteDist x y)) (x y : Site R R) :
    |K x y| ≤ (J + A / L * (1+E)) * Real.exp (-2*k*siteDist x y) := by
  have hx : 0 ≤ (siteDist x y : ℝ) := Nat.cast_nonneg _
  have hsw : stripWeight L α E x ≤ 1+E := by
    have hc : 0 ≤ (cutDistance x : ℝ) := Nat.cast_nonneg _
    unfold stripWeight
    have h₁ := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) hc)
        (Nat.cast_nonneg L))
    have h₂ := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) hc)
    linarith [mul_le_mul_of_nonneg_left h₂ hE]
  have hexp {a' : ℝ} (h : 2*k ≤ a') :
      Real.exp (-a' * siteDist x y) ≤ Real.exp (-2*k*siteDist x y) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right h hx]
  calc
    _ ≤ |K x y - Kbar x y| + |Kbar x y| := by
      convert abs_add_le (K x y - Kbar x y) (Kbar x y) using 2
      rw [sub_add_cancel]
    _ ≤ A / L * (1+E) * Real.exp (-2*k*siteDist x y) +
        J * Real.exp (-2*k*siteDist x y) := by
      refine add_le_add ((hs x y).trans ?_) ((hb x y).trans
        (mul_le_mul_of_nonneg_left (hexp hka) hJ))
      refine mul_le_mul (mul_le_mul_of_nonneg_left hsw (by positivity)) (hexp hkr)
        (Real.exp_nonneg _) (by positivity)
    _ = _ := by ring

private theorem compact_profile_tail {R : ℕ} [NeZero R] (P : Patch R)
    {ratio η : ℝ} (hr : 1 ≤ ratio) (hη : 0 < η) (hu : P.u = ratio*P.scale) :
    (P.centreSet.card : ℝ) * Real.exp (-η * ⌈P.scale⌉₊) ≤
      (6 * (4*ratio+3)^2 / η^3) / P.scale := by
  have hscale : 0 < P.scale := by linarith [P.scale_one]
  have hrad : 0 ≤ P.u := by linarith [P.scale_le_radius]
  have hr' : 0 ≤ ratio := by linarith
  have hcard : (P.centreSet.card : ℝ) ≤ (4*ratio+3)^2 * P.scale^2 := by
    refine (changedDisk_card hrad).trans ?_
    rw [hu, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [P.scale_one]) 2
  have he : Real.exp (-η * (⌈P.scale⌉₊ : ℝ)) ≤ 6 / (η * P.scale)^3 :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.le_ceil _) (neg_nonpos.mpr hη.le))).trans
      (by simpa only [neg_mul] using exp_neg_le_six_div_cube (mul_pos hη hscale))
  exact (mul_le_mul hcard he (Real.exp_nonneg _) (by positivity)).trans_eq (by
    field_simp)

private theorem chord_thresholds {A s τ δ : ℝ} (hs : 1 ≤ s) (hτ : 0 < τ) (hδ : 0 < δ)
    (hchart : (A+2)/τ + 1 ≤ s) (hpen : (A+2)^2/δ ≤ s) :
    (A+2)/s < τ ∧ ((A+2)/s)^2/2 ≤ δ := by
  have hsp : 0 < s := zero_lt_one.trans_le hs
  constructor
  · rw [div_lt_iff₀ hsp]
    have h := mul_le_mul_of_nonneg_right hchart hτ.le
    rw [add_mul, div_mul_cancel₀ _ hτ.ne', one_mul] at h
    linarith only [h, hτ]
  · have h := (div_le_iff₀ hδ).mp hpen
    have h' : s ≤ s^2 := by nlinarith only [mul_nonneg hsp.le (sub_nonneg.mpr hs)]
    rw [div_pow, div_div, div_le_iff₀ (by positivity)]
    nlinarith only [h, mul_le_mul_of_nonneg_right h' hδ.le, hδ, hsp]

private theorem insertion_cost_add {a a' r q s b C ratio M CQ Cr Ct : ℝ}
    (hs : 0 < s) (hb : 0 < b) (hM : 0 ≤ M) (hCQ : 0 ≤ CQ)
    (hCr : 0 ≤ Cr) (hCt : 0 ≤ Ct)
    (h₀ : |a - a'| ≤ Ct/s) (h₁ : |r| ≤ Cr/s)
    (h₂ : |q - 4*Real.pi| ≤ C/ratio^2+CQ/s+CQ*(M/b))
    (he : a' - 4*Real.pi = q - 4*Real.pi + r) :
    |a - 4*Real.pi| ≤ C/ratio^2+(CQ+Cr+Ct+CQ*M)/s+(CQ+Cr+Ct+CQ*M)/b := by
  refine (abs_sub_le a a' (4*Real.pi)).trans ?_
  rw [he]
  refine (add_le_add h₀ ((abs_add_le _ _).trans (add_le_add h₂ h₁))).trans ?_
  simp only [add_div, ← mul_div_assoc]
  linarith only [div_nonneg (mul_nonneg hCQ hM) hs.le,
    div_nonneg hCQ hb.le, div_nonneg hCr hb.le, div_nonneg hCt hb.le]

theorem DelCompactProfileEnergy.proof : DelCompactProfileEnergy.Stmt := by
  intro L r hr ψ hψ frame hf
  obtain ⟨_, hL, _, _, ht, hh, hCL, hcsp, hη, hα, hA, hE, hcK, hM, hM', _⟩ := hr
  have hτ : 0 < r.t.τ := ht.2.2.2.2.1
  have hδ : 0 < r.t.δ := ht.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨M, J, a, hMom, hJ, ha, href⟩ := reference_bounds r.F hh hCL
  let k := min r.csp (min a r.cK / 2)
  have hk : 0 < k := lt_min hcsp (half_pos (lt_min ha hcK))
  let B := J + r.A / L * (1+r.E)
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨Creg, c, hCr, hc, hReg⟩ :=
    CutIncomingRegular.proof 3 (by decide) k B hk hB (r.M 4) r.M' (hM 4) hM'
  obtain ⟨C, hC, hQ⟩ :=
    quadratic_profile_bound (by omega : 0 < L) hα hA.le hE.le hcK hMom ψ hψ
  refine ⟨C, hC, ?_⟩
  intro ratio hratio
  obtain ⟨Ap, hAp, hprof⟩ := profile_chord_bound ψ hψ ratio hratio
  obtain ⟨CQ, hCQ, hQuad⟩ := hQ ratio hratio Ap hAp
  obtain ⟨Cr, s₁, hCr', hs₁, hs₁₀, hRem⟩ :=
    remainder_bound hτ hCr hc hB hk hη r.s₀ hAp hratio
  let Ctail := 6*(4*ratio+3)^2/r.η^3
  let CD := CQ + Cr + Ctail + CQ*M
  let smin := max s₁ (max ((Ap+2)/r.t.τ+1) ((Ap+2)^2/r.t.δ))
  have hCT : 0 ≤ Ctail := by dsimp [Ctail]; positivity
  refine ⟨CD, smin, 1, by dsimp [CD]; positivity, hs₁.trans (le_max_left _ _), le_rfl, ?_⟩
  intro H β R hH hs D hChain i
  let : NeZero ((r.schedule H β R).sideAt false i) := (r.schedule H β R).levelNeZero hs false i
  intro scale hscale hside p offset hoff q b hq _ hflat phase sign
  let N := (r.schedule H β R).sideAt false i
  let u := ratio * scale
  have hs₁' : s₁ ≤ scale := (le_max_left _ _).trans hscale
  have hsone : 1 ≤ scale := hs₁.trans hs₁'
  have hsp : 0 < scale := by linarith
  have hsu : scale ≤ u := le_mul_of_one_le_left hsp.le hratio
  have hside' : 100*(u+1) < (N : ℝ) := by
    change 100000*(u+r.s₀+1) < (N : ℝ) at hside
    linarith only [Nat.cast_nonneg (α := ℝ) r.s₀, hsu, hsp, hside]
  obtain ⟨hunit, hext, hlip⟩ := hprof scale hsone
  let P : Patch N :=
    ⟨ψ, frame, hf, u, scale, hsone, hsu, p, offset, hoff, hside', b, phase, sign,
      Ap, hAp, hunit, hext, hlip⟩
  have hN : 3 ≤ N := by
    exact_mod_cast (show (3 : ℝ) ≤ N by linarith only [hside', hsu, hsp])
  have hb₁ : 1 ≤ D.b i.val := hH.trans (hChain.2.2.2.1.2.2.1 i.val (by omega))
  have hb' : 0 < D.b i.val := by linarith
  let U : Spins N 3 → ℝ := (D.laws false).U i
  let K : Matrix (Site N N) (Site N N) ℝ := D.K false i
  have hi := hChain.2.1 i
  obtain ⟨hstep, hInc⟩ := hi.1 false
  have hStrip := hi.2.2.2.2.1
  obtain ⟨heven, _, hsum, hmass, hmom, hfold⟩ := href hb₁ hi.2.2.1
  obtain ⟨hK, hRow⟩ := CutScalarHessian.proof 3 N (by decide) hN r.t.τ hτ U K
    hstep.1 hstep.2.1 hstep.2.2.1
  have hkmin : 2*k ≤ min a r.cK := by
    have h : k ≤ min a r.cK / 2 := min_le_right _ _
    linarith only [h]
  have hka := hkmin.trans (min_le_left a r.cK)
  have hkr := hkmin.trans (min_le_right a r.cK)
  have hentry := compact_profile_entry hα.le hA.le hE.le hk hka hkr hJ.le hStrip (hfold N)
  have hreg : IsRegularEnergy r.t.τ Creg c U := hReg N hN _ _ _ r.M hb' hτ rfl U K
    (stepRegular_rate hstep (min_le_left _ _) (fun m => (hM m).le) hM'.le hb'.le) hentry
  have hR := hRem N P hs₁' rfl rfl hside U K hreg hstep.2.2.1 hentry hInc
  have hQ' := hQuad N P rfl rfl rfl (div_nonneg hMom.le hb'.le) heven hsum hmass hmom K
    hK hRow hStrip
  have hpScale : (Ap+2)/r.t.τ + 1 ≤ scale :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hscale)
  have hpenScale : (Ap+2)^2/r.t.δ ≤ scale :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hscale)
  obtain ⟨hsmall, hpen⟩ := chord_thresholds hsone hτ hδ hpScale hpenScale
  have hce : r.s₀ ≤ ⌈scale⌉₊ := by
    exact_mod_cast (show (r.s₀ : ℝ) ≤ (⌈scale⌉₊ : ℝ) by
      linarith only [Nat.le_ceil scale, hs₁₀.trans hs₁'])
  have hflat' : ∀ x, ‖faceOffset P.p x - P.offset‖ ≤ 4*P.u → q x = P.b := by
    simpa only [P, u, mul_assoc] using hflat
  have hE' := (P.restore_exterior hInc hq hflat' hce hτ hδ hsmall hpen).trans
    (compact_profile_tail P hratio hη rfl)
  have hzero : spinQuadratic K P.flat = 0 := by
    rw [spinQuadratic_chords hK hRow]
    simp [Patch.flat]
  have huq : U (P.insert P.flat) - U P.flat - 4*Real.pi =
      (spinQuadratic K (P.insert P.flat) - 4*Real.pi) +
        (remainder K U (P.insert P.flat) - remainder K U P.flat) := by
    unfold remainder
    rw [hzero]
    ring
  change |spinEnergy r.t U (P.insert q) - spinEnergy r.t U q - 4*Real.pi| ≤ _
  exact insertion_cost_add hsp hb' hMom.le hCQ.le hCr'.le hCT hE' hR hQ' huq

end SigmaModel
