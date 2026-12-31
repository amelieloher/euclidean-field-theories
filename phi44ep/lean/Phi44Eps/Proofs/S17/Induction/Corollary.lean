module

public import Phi44Eps.Statements.S17.Induction
public import Phi44Eps.Statements.S17.LowerJunction
import Phi44Eps.Proofs.S17.Induction.Main
import Phi44Eps.Proofs.S17.Induction.Settings
import Phi44Eps.Proofs.S17.Induction.Rates
import Phi44Eps.Proofs.S17.Induction.Numbers
import Phi44Eps.Proofs.S16.Slopes.Length
import Phi44Eps.Proofs.S16.Slopes.Bijection
import Phi44Eps.Proofs.S16.Order.Rate
import Phi44Eps.Proofs.S16.Form.Bilinear
import Phi44Eps.Proofs.S16.Response.Signs

/-! Corollary 17.10, paper lines 7533–7553. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Matrix Topology

namespace Phi44Eps.Proofs

namespace Induction

/-- The Schur inequality for the response at zero source, using its constant row sum. -/
private theorem response_le_sqNorm {M : ObsModel} (hM : M.IsAdmissible) {R κ : ℝ}
    (hR : 4 * M.s₀ ≤ R) (hκ : 0 < κ) (b : M.Fld) :
    M.response (.ofReal R) 0 κ b b ≤ M.length (.ofReal R) κ ^ M.α * sqNorm b := by
  have hR' := ENNReal.ofReal_le_ofReal hR
  have hb := ObsSlopes.isBase_zero hM hR'
  obtain ⟨hform, hps, _⟩ := responseBilinear M hM (.ofReal R) 0 hb κ hκ
  let S := M.responseMat (.ofReal R) 0 κ
  have hS : S.IsSymm := hps.isHermitian.isSymm
  have h0 (x y : TorusSite M.N) : 0 ≤ S x y := (obsOrderSigns M hM (.ofReal R) 0 ⟨hb, hR'⟩ κ hκ).2 x y |>.1
  obtain ⟨_, hlen, hrow, _⟩ := lengthSlopes M hM (.ofReal R) hR' κ hκ
  have hrows (x : TorusSite M.N) : ∑ y, S x y = M.length (.ofReal R) κ ^ M.α := (hrow x).symm.trans hlen.symm
  have h1 : b ⬝ᵥ (S *ᵥ b) ≤ ∑ x, ∑ y, (S x y * b x ^ 2 / 2 + S x y * b y ^ 2 / 2) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    nlinarith only [mul_nonneg (h0 x y) (sq_nonneg (b x - b y))]
  have h2 : ∑ x, ∑ y, S x y * b y ^ 2 / 2 = ∑ x, ∑ y, S x y * b x ^ 2 / 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hS.apply]
  rw [hform]
  refine h1.trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib]
  rw [h2, ← Finset.sum_add_distrib, sqNorm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib, ← hrows x, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

private theorem star_le_rateNorm_eq {M : ObsModel} (hM : M.IsAdmissible) {R κ c₁ : ℝ}
    (hR : 4 * M.s₀ ≤ R) (hκ : 0 < κ) (hc₁ : 0 ≤ c₁) (x₀ : TorusSite M.N) (b : M.Fld) :
    M.rateNormSq c₁ R R 0 κ x₀ b = starNormSq (c₁ / 8) R x₀ b := by
  have hR₀ : 0 < R := by linarith [hM.s₀_pos]
  have hℓ := (lengthSlopes M hM (.ofReal R) (ENNReal.ofReal_le_ofReal hR) κ hκ).1
  have hpow := Real.rpow_pos_of_pos hℓ M.α
  have hs : sqNorm b ≤ starNormSq (c₁ / 8) R x₀ b := by
    unfold sqNorm starNormSq
    refine Finset.sum_le_sum fun x _ => ?_
    have ht : 0 ≤ torusNorm (x - x₀) := norm_nonneg _
    exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp (by positivity))
  unfold ObsModel.rateNormSq
  apply max_eq_left
  apply (div_le_iff₀ hpow).2
  exact (response_le_sqNorm hM hR hκ b).trans (by rw [mul_comm]; gcongr)

/-- Verification of the lower-junction hypotheses and the envelope bound, lines 7542–7552. -/
private theorem lower_hyp_and_env {M : ObsModel} (hM : M.IsAdmissible) {J : JunctionConstants} {D C₀ c Rmax : ℝ}
    (hD : 2 ≤ D) (hc : 0 < c) (hk : 3 ≤ J.k) (hΛ : 4 * D ≤ J.Λ)
    (hC₀ : D * (D * Real.exp 1) ≤ C₀) (hC₁ : D ^ 2 * (D * Real.exp 1) / c ≤ C₀)
    (hg : ∀ r R : ℝ, 4 * M.s₀ ≤ r → r ≤ R → R ≤ Rmax →
      M.cost R ≤ .ofReal (D * (R / r) ^ (D * J.gbar)) * M.cost r ∧ M.cost r < ⊤)
    (hs : ∀ r T l : ℝ, 4 * M.s₀ ≤ r → r ≤ T → T ≤ Rmax → 0 < l → D * l ≤ r →
      0 < M.rateAt (.ofReal T) l ∧ M.length (.ofReal T) (M.rateAt (.ofReal T) l) = l ∧
      .ofReal (M.invMobAt (.ofReal T) l) ≤ .ofReal D * M.cost r)
    (hv : ∀ R : ℝ, 4 * M.s₀ ≤ R → R ≤ Rmax → Var[M.obs (zeroWave M.N); M.etaLaw (.ofReal R) 0] ≤ D * R ^ M.α)
    (hmain : ∀ r T : ℝ, 4 * M.s₀ ≤ r → r ≤ T → T ≤ Rmax →
      M.cost r ≤ .ofReal (J.Cstar * M.invMobAt (.ofReal T) (r / J.Λ)))
    {s R κ : ℝ} (hs₀ : 4 * M.s₀ ≤ s) (hsR : s ≤ R) (hRm : R ≤ Rmax) (hκ : 0 < κ)
    (hcN : .ofReal c ≤ .ofReal (κ * R ^ M.α) * M.cost R) (hsℓ : s ≤ M.length (.ofReal R) κ) :
    M.LowerJunctionHyp J C₀ R R κ ∧
    M.invMobAt (.ofReal R) s / (C₀ * D * J.Cstar) ≤ M.slopeEnv J.slope R s ∧
    0 < M.invMobAt (.ofReal R) s ∧ 0 < M.invMob (.ofReal R) κ := by
  let B := 4 * M.s₀
  let Rtop := ENNReal.ofReal R
  let ℓ := M.length Rtop κ
  let A := M.invMobAt Rtop
  let N := fun r => (M.cost r).toReal
  let G := D * Real.exp 1
  let H := J.Λ ^ (J.k + 1)
  let β := D * J.gbar
  let L := Ioo 0 (Var[M.obs (zeroWave M.N); M.etaLaw Rtop 0] ^ (1 / M.α))
  have hD₀ : 0 < D := by linarith
  have hΛ₀ : 0 < J.Λ := by linarith
  have hΛ₁ : 1 ≤ J.Λ := by linarith
  have hG : D ≤ G := le_mul_of_one_le_right hD₀.le (Real.one_le_exp (by norm_num))
  have hG₀ : 0 < G := hD₀.trans_le hG
  have hG₁ : 1 ≤ G := by linarith
  have hDC : D ≤ C₀ := (le_mul_of_one_le_right hD₀.le hG₁).trans hC₀
  have hCpos : 0 < C₀ := hD₀.trans_le hDC
  have hstar : 0 < J.Cstar := Real.exp_pos _
  have hB : 0 < B := by dsimp [B]; linarith [hM.s₀_pos]
  have hspos : 0 < s := hB.trans_le hs₀
  have hBR : B ≤ R := hs₀.trans hsR
  have hR : 0 < R := hB.trans_le hBR
  have hRtop : ENNReal.ofReal (4 * M.s₀) ≤ Rtop := ENNReal.ofReal_le_ofReal hBR
  have hα := alpha_bounds hM
  have hα₀ : 0 < M.α := by linarith [hα.1]
  obtain ⟨hℓ₀, hlen, _, haκ, _, _⟩ := lengthSlopes M hM Rtop hRtop κ hκ
  obtain ⟨hb, hanti, _, hrates, hmono, hone, _⟩ := lengthBijection M hM Rtop hRtop
  have hLℓ : ℓ ∈ L := hb.mapsTo (show κ ∈ Ioi 0 from hκ)
  have hL (u : ℝ) (hu : 0 < u) (huℓ : u ≤ ℓ) : u ∈ L := ⟨hu, huℓ.trans_lt hLℓ.2⟩
  have hA (u : ℝ) (hu : 0 < u) (huℓ : u ≤ ℓ) : 0 < A u := zero_lt_one.trans_le (hone u (hL u hu huℓ))
  have hℓR : ℓ ≤ D * R := by
    have hb' := ObsSlopes.isBase_zero hM hRtop
    obtain ⟨_, _, _, _, _, hvar⟩ := (responseRate M hM Rtop 0 hb' (zeroWave M.N)).1 κ hκ
    change M.zeroResponse Rtop κ ≤ _ at hvar
    apply (Real.rpow_le_rpow_iff hℓ₀.le (mul_nonneg hD₀.le hR.le) hα₀).1
    rw [hlen, Real.mul_rpow hD₀.le hR.le]
    exact (hvar.trans (hv R hBR hRm)).trans (mul_le_mul_of_nonneg_right (by simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ D by linarith) hα.1) (Real.rpow_nonneg hR.le _))
  obtain ⟨hH, hδ, _, hβ, hsmall, hβδ⟩ := window_numbers hD hk hΛ
  have hDexp : D ≤ Real.exp (4 * H) := by linarith [Real.add_one_le_exp (4 * H)]
  have nnonneg (r : ℝ) : 0 ≤ N r := ENNReal.toReal_nonneg
  have nfinite (r : ℝ) (hr : B ≤ r) (hrR : r ≤ R) : M.cost r ≠ ⊤ := ((hg r r hr le_rfl (hrR.trans hRm)).2).ne
  have nreal (r : ℝ) (hr : B ≤ r) (hrR : r ≤ R) : ENNReal.ofReal (N r) = M.cost r := ENNReal.ofReal_toReal (nfinite r hr hrR)
  have ngrow (r t : ℝ) (hr : B ≤ r) (hrt : r ≤ t) (htR : t ≤ R) : N t ≤ D * (t / r) ^ β * N r := by
    have hpos : 0 ≤ D * (t / r) ^ β := mul_nonneg hD₀.le (Real.rpow_nonneg (div_nonneg (hB.le.trans (hr.trans hrt)) (hB.le.trans hr)) _)
    have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (nfinite r hr (hrt.trans htR))) (hg r t hr hrt (htR.trans hRm)).1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos] at he
  have ngrow_short (r t : ℝ) (hr : B ≤ r) (hrt : r ≤ t) (htR : t ≤ R) (hw : t / r ≤ D) : N t ≤ G * N r :=
    (ngrow r t hr hrt htR).trans (mul_le_mul_of_nonneg_right (growth_factor hD₀.le hβ hsmall (div_pos (hB.trans_le (hr.trans hrt)) (hB.trans_le hr)) (hw.trans hDexp)) (nnonneg r))
  have hcNr : c ≤ κ * R ^ M.α * N R := by
    rw [← nreal R hBR le_rfl, ← ENNReal.ofReal_mul (mul_nonneg hκ.le (Real.rpow_nonneg hR.le _))] at hcN
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hκ.le (Real.rpow_nonneg hR.le _)) (nnonneg R))).1 hcN
  have hupper (u : ℝ) (huB : B ≤ u) (huℓ : u ≤ ℓ) : A u ≤ C₀ * N (min u R) := by
    have hu := hB.trans_le huB
    by_cases hshort : D * u ≤ R
    · have hDu : u ≤ D * u := le_mul_of_one_le_left hu.le (by linarith)
      have hN := ngrow_short u (D * u) huB hDu hshort (by rw [mul_div_cancel_right₀ _ hu.ne'])
      have ha := (hs (D * u) R u (huB.trans hDu) hshort hRm hu le_rfl).2.2
      have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (nfinite (D * u) (huB.trans hDu) hshort)) ha
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD₀.le, ENNReal.toReal_ofReal (hA u hu huℓ).le] at he
      rw [min_eq_left (hDu.trans hshort)]
      calc A u ≤ D * N (D * u) := he
        _ ≤ D * (G * N u) := mul_le_mul_of_nonneg_left hN hD₀.le
        _ = D * G * N u := by ring
        _ ≤ C₀ * N u := mul_le_mul_of_nonneg_right hC₀ (nnonneg _)
    · obtain ⟨hκ', hlen'⟩ := hrates u (hL u hu huℓ)
      have hkrate : κ ≤ M.rateAt Rtop u := by
        by_contra! h
        have hh := hanti hκ' hκ h
        rw [hlen'] at hh
        exact (not_lt_of_ge huℓ) hh
      have ha' := (lengthSlopes M hM Rtop hRtop (M.rateAt Rtop u) hκ').2.2.2.2.1
      rw [hlen'] at ha'
      have huα := Real.rpow_pos_of_pos hu M.α
      have hRα := Real.rpow_pos_of_pos hR M.α
      have hratio : R / u ≤ D := (div_le_iff₀ hu).2 (le_of_not_ge hshort)
      have hpow : (R / u) ^ M.α ≤ D ^ 2 := calc
        (R / u) ^ M.α ≤ D ^ M.α := Real.rpow_le_rpow (div_nonneg hR.le hu.le) hratio hα₀.le
        _ ≤ D ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hα.2
        _ = D ^ 2 := Real.rpow_two _
      have hnear : R / min u R ≤ D := by
        by_cases hur : u ≤ R
        · simpa [min_eq_left hur] using hratio
        · rw [min_eq_right (le_of_not_ge hur), div_self hR.ne']; linarith
      have hNR := ngrow_short (min u R) R (le_min huB hBR) (min_le_right _ _) le_rfl hnear
      calc A u = (M.rateAt Rtop u * u ^ M.α)⁻¹ := ha'
        _ ≤ (κ * u ^ M.α)⁻¹ := (inv_le_inv₀ (mul_pos hκ' huα) (mul_pos hκ huα)).2 (mul_le_mul_of_nonneg_right hkrate huα.le)
        _ ≤ N R / c * (R / u) ^ M.α := by
          rw [inv_eq_one_div, div_le_iff₀ (mul_pos hκ huα), Real.div_rpow hR.le hu.le]
          calc 1 ≤ (κ * R ^ M.α * N R) / c := (le_div_iff₀ hc).2 (by simpa using hcNr)
            _ = N R / c * (R ^ M.α / u ^ M.α) * (κ * u ^ M.α) := by field_simp
        _ ≤ N R / c * D ^ 2 := mul_le_mul_of_nonneg_left hpow (div_nonneg (nnonneg _) hc.le)
        _ ≤ (G * N (min u R)) / c * D ^ 2 := by gcongr
        _ = (D ^ 2 * G / c) * N (min u R) := by ring
        _ ≤ C₀ * N (min u R) := mul_le_mul_of_nonneg_right hC₁ (nnonneg _)
  have hlower (u : ℝ) (huB : B ≤ u) (huR : u ≤ R) (huℓ : u ≤ ℓ) : N u ≤ J.Cstar * A u := by
    have hu := hB.trans_le huB
    have hmono' := hmono (hL (u / J.Λ) (div_pos hu hΛ₀) ((div_le_self hu.le hΛ₁).trans huℓ)) (hL u hu huℓ) (div_le_self hu.le hΛ₁)
    have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmain u R huB huR hRm)
    have ha := hA (u / J.Λ) (div_pos hu hΛ₀) ((div_le_self hu.le hΛ₁).trans huℓ)
    rw [ENNReal.toReal_ofReal (mul_nonneg hstar.le ha.le)] at he
    exact he.trans (mul_le_mul_of_nonneg_left hmono' hstar.le)
  refine ⟨⟨hκ, hs₀.trans hsℓ, hℓR.trans (mul_le_mul_of_nonneg_right hDC hR.le), ?_, ?_⟩, ?_, hA s hspos hsℓ, zero_lt_one.trans_le haκ⟩
  · intro u hu
    rw [← nreal (min u R) (le_min hu.1 hBR) (min_le_right _ _), ← ENNReal.ofReal_mul hCpos.le]
    exact ENNReal.ofReal_le_ofReal (hupper u hu.1 hu.2)
  · intro u hu
    have huR := hu.2.trans (min_le_right _ _)
    have huℓ := hu.2.trans (min_le_left _ _)
    rw [← nreal u hu.1 huR]
    apply ENNReal.ofReal_le_ofReal
    exact (hlower u hu.1 huR huℓ).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (hA u (hB.trans_le hu.1) huℓ).le)
  · let instInductionSlopeEnvNonempty : Nonempty (Icc B s) := ⟨⟨s, hs₀, le_rfl⟩⟩
    change A s / (C₀ * D * J.Cstar) ≤ ⨅ u : Icc B s, (s / u) ^ J.slope * A u
    apply le_ciInf
    intro u
    have hu₀ := hB.trans_le u.2.1
    have huR := u.2.2.trans hsR
    have huℓ := u.2.2.trans hsℓ
    have hp : (s / (u : ℝ)) ^ β ≤ (s / (u : ℝ)) ^ J.slope := Real.rpow_le_rpow_of_exponent_le ((one_le_div hu₀).2 u.2.2) (by linarith)
    apply (div_le_iff₀ (mul_pos (mul_pos hCpos hD₀) hstar)).2
    calc A s ≤ C₀ * N s := by simpa [min_eq_left hsR] using hupper s hs₀ hsℓ
      _ ≤ C₀ * (D * (s / (u : ℝ)) ^ β * N u) := mul_le_mul_of_nonneg_left (ngrow u s u.2.1 u.2.2 hsR) hCpos.le
      _ ≤ C₀ * (D * (s / (u : ℝ)) ^ J.slope * (J.Cstar * A u)) := by gcongr; exact hlower u u.2.1 huR huℓ
      _ = (s / (u : ℝ)) ^ J.slope * A u * (C₀ * D * J.Cstar) := by ring

end Induction

open Induction in
theorem lowerJunctionEveryRate_of (h1 : Phi44Eps.UpperJunction.Stmt) (h2 : Phi44Eps.LowerJunction.Stmt) : Phi44Eps.LowerJunctionEveryRate.Stmt := by
  intro K
  obtain ⟨D, hD, hsettings⟩ := cost_settings K
  obtain ⟨_, _, hcost⟩ := costInverseMobility_of h1 h2 K
  filter_upwards [h2 K, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with c₁ hlower hc₁
  intro c hc
  let G := D * Real.exp 1
  let C₀ := max (D * G) (D ^ 2 * G / c)
  let C := C₀ * D
  have hD₀ : 0 < D := by linarith
  have hG₀ : 0 < G := mul_pos hD₀ (Real.exp_pos _)
  have hC₀ : D * G ≤ C₀ := le_max_left _ _
  have hC₁ : D ^ 2 * G / c ≤ C₀ := le_max_right _ _
  have hCp : 0 < C₀ := (mul_pos hD₀ hG₀).trans_le hC₀
  refine ⟨C, mul_pos hCp hD₀, ?_⟩
  refine ((hsettings.and (hcost.and (hlower C₀))).with_conditions 0 (fun _ => 4 * D)).mono fun J M Rmax ⟨⟨_, hk, hΛ₁, hΛ, _⟩, ⟨hM, _, hg, hs, hv⟩, hcost', hlower'⟩ => ?_
  have hk' : 3 ≤ J.k := by norm_num [junctionC₄, junctionC₃] at hk; linarith
  intro s R κ hs₀ hsR hRm hκ hcN hsℓ b x₀ hb
  have hmain (r T : ℝ) (hr : 4 * M.s₀ ≤ r) (hrT : r ≤ T) (hTm : T ≤ Rmax) := (hcost' r T hr hrT hTm).1.2
  obtain ⟨hhyp, henv, hA, ha⟩ := lower_hyp_and_env hM hD hc hk' hΛ hC₀ hC₁ hg hs hv hmain hs₀ hsR hRm hκ hcN hsℓ
  have h := hlower' R R κ (hs₀.trans hsR) le_rfl hRm hhyp 0 b x₀ s hb hs₀ hsR
  dsimp only at h
  rw [min_eq_left hsℓ, star_le_rateNorm_eq hM (hs₀.trans hsR) hκ (le_of_lt (show 0 < c₁ from hc₁))] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  let a := M.invMob (.ofReal R) κ
  let A := M.invMobAt (.ofReal R) s
  let E := M.slopeEnv J.slope R s
  let P := starNormSq (c₁ / 8) R x₀ b
  let l := Real.log (R / s)
  have hstar : 0 < J.Cstar := Real.exp_pos _
  have hCstar : 0 < C * J.Cstar := mul_pos (mul_pos hCp hD₀) hstar
  have hspos : 0 < s := by linarith [hM.s₀_pos]
  have hRpos : 0 < R := hspos.trans_le hsR
  have hP : 0 ≤ P := Finset.sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hl : 0 ≤ l := Real.log_nonneg ((one_le_div hspos).2 hsR)
  have hΛ₀ : 0 < J.Λ := by linarith
  have hE : 0 < E := (div_pos hA hCstar).trans_le henv
  have hlog : J.Λ ^ 2 + l ≤ J.Λ ^ 2 * (1 + l) := by nlinarith only [mul_nonneg (show 0 ≤ J.Λ ^ 2 - 1 by nlinarith) hl]
  change (J.Λ ^ 2 + l) ^ 12 * P / (a * E) ≤ C * J.Cstar * J.Λ ^ 24 * (1 + l) ^ 12 * P / (a * A)
  calc (J.Λ ^ 2 + l) ^ 12 * P / (a * E) ≤ (J.Λ ^ 2 + l) ^ 12 * P / (a * (A / (C * J.Cstar))) :=
      div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg (by positivity) _) hP) (mul_pos ha (div_pos hA hCstar)) (mul_le_mul_of_nonneg_left henv ha.le)
    _ ≤ (J.Λ ^ 2 * (1 + l)) ^ 12 * P / (a * (A / (C * J.Cstar))) := by gcongr
    _ = C * J.Cstar * J.Λ ^ 24 * (1 + l) ^ 12 * P / (a * A) := by field_simp

end Phi44Eps.Proofs
