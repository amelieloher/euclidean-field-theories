module

public import SigmaModel.Proofs.Del.ReverseDensity.Input
import SigmaModel.Proofs.Del.ReverseDensity.Analysis
import SigmaModel.Proofs.Hist.Moments.Closed.HistoryMoments
import SigmaModel.Proofs.Compact.LocalCentres.Decay

/-!
# u.del.reverseDensity (P2:L3776–3808)
The restricted density equality of the joint draws at two coarse fields which agree off `A`,
under one measurable family of rotations of the fine field. The constants are fixed here:
the width beats the volume of the neighbourhood and the accuracy, and the mass of the
restriction is close to one by the history moments and the concentration of the residual.
-/

public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open MeasureTheory
open scoped ENNReal

namespace SigmaModel

namespace DelReverseDensity

/-- The discrepancy of the minima is below a quarter of the cutoff radius. -/
theorem small_disc {Ct Ccut eps acc e n : ℝ} (hCt : 0 < Ct) (hCcut : 0 < Ccut)
    (heps : 0 < eps) (heps1 : eps < 1) (hacc : 0 < acc) (hacc1 : acc < 1) (hn : 1 ≤ n)
    (he : 0 ≤ e) (h : n * e ≤ min (1/(8*Ct)) (1/(4*Ccut*Ct)) * eps * acc) :
    Ct * e ≤ min (acc/2) (eps/(Ccut*n)) / 4 := by
  have hea : 0 ≤ eps * acc := (mul_pos heps hacc).le
  rw [mul_assoc] at h
  have h1 : n * e ≤ 1/(8*Ct) * (eps * acc) :=
    h.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hea)
  have h2 : n * e ≤ 1/(4*Ccut*Ct) * (eps * acc) :=
    h.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hea)
  have h3 : e ≤ n * e := le_mul_of_one_le_left he hn
  have h4 : eps * acc ≤ acc := mul_le_of_le_one_left hacc.le heps1.le
  have h5 : eps * acc ≤ eps := mul_le_of_le_one_right heps.le hacc1.le
  have hn0 : 0 < n := by linarith
  rw [← min_div_div_right (by norm_num : (0:ℝ) ≤ 4)]
  refine le_min ?_ ?_
  · have h6 := mul_le_mul_of_nonneg_left (h3.trans h1) hCt.le
    have h7 : Ct * (1/(8*Ct) * (eps * acc)) = eps * acc / 8 := by
      field_simp
    linarith
  · have h6 := mul_le_mul_of_nonneg_left h2 hCt.le
    have h7 : Ct * (1/(4*Ccut*Ct) * (eps * acc)) = eps * acc / (4 * Ccut) := by
      field_simp
    have h8 : eps * acc / (4 * Ccut) ≤ eps / (4 * Ccut) :=
      div_le_div_of_nonneg_right h5 (by positivity)
    have h9 : eps / (Ccut * n) / 4 = eps / (4 * Ccut) / n := by
      field_simp
    rw [h9, le_div_iff₀ hn0]
    linarith

/-- The oscillation of the histories in the radius of the cutoff. -/
theorem small_osc {K eps acc n v : ℝ} (hK : 0 < K) (hn : 0 < n)
    (hv : v = min (acc/2) (eps/(32*K*n))) : K * n * v ≤ eps / 32 := by
  have h : v ≤ eps/(32*K*n) := hv ▸ min_le_right _ _
  refine (mul_le_mul_of_nonneg_left h (mul_pos hK hn).le).trans_eq ?_
  field_simp

/-- The two decays over a logarithmic width beat the volume and the accuracy. -/
theorem widths {atail agr Ct Ccut L : ℝ} (hat : 0 < atail) (hagr : 0 < agr) (hCt : 0 < Ct)
    (hCcut : 0 < Ccut) (hL : 0 ≤ L) :
    ∃ N : ℝ, ∀ C₀ : ℝ, N ≤ C₀ → ∀ a eps acc w n : ℝ, 1 ≤ a → 0 < eps → eps < 1 →
      0 < acc → acc < 1 → C₀ * (1 + Real.log ((2 + a) / (eps * acc))) ≤ w → 1 ≤ n →
      n ≤ a * (4 * w + 1)^2 →
      Ct * Real.exp (-atail * w) ≤ min (acc/2) (eps/(Ccut*n)) / 4 ∧
        3 * (L+1)^2 * n * Real.exp (-agr * w) ≤ eps / 32 := by
  obtain ⟨N₁, h₁⟩ := exists_width (κ := atail) (δ := min (1/(8*Ct)) (1/(4*Ccut*Ct))) hat
    (lt_min (by positivity) (by positivity))
  obtain ⟨N₂, h₂⟩ := exists_width (κ := agr) (δ := 1/(96*(L+1)^2)) hagr (by positivity)
  refine ⟨max N₁ N₂, fun C₀ hC a eps acc w n ha heps heps1 hacc hacc1 hw hn hna => ⟨?_, ?_⟩⟩
  · have h := h₁ C₀ ((le_max_left _ _).trans hC) a eps acc w ha heps heps1.le hacc hacc1.le hw
    exact small_disc hCt hCcut heps heps1 hacc hacc1 hn (Real.exp_pos _).le
      ((mul_le_mul_of_nonneg_right hna (Real.exp_pos _).le).trans h)
  · have h := h₂ C₀ ((le_max_right _ _).trans hC) a eps acc w ha heps heps1.le hacc hacc1.le hw
    have h1 := (mul_le_mul_of_nonneg_right hna (Real.exp_pos (-agr * w)).le).trans h
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 3 * (L+1)^2 by positivity)
    have h3 : 3 * (L+1)^2 * (1/(96*(L+1)^2) * eps * acc) = eps * acc / 32 := by
      field_simp
      ring
    have h4 : eps * acc ≤ eps := mul_le_of_le_one_right heps.le hacc1.le
    rw [h3] at h2
    rw [mul_assoc (3 * (L+1)^2)]
    linarith

/-- The two exponential bounds of the bad event, at the common rate. -/
theorem bad_numeric {NF B Ct L ct cm c₁ b v vmin : ℝ} (hNF : 0 ≤ NF) (hB : 0 ≤ B)
    (hCt : 0 ≤ Ct) (hct : 0 ≤ ct) (hb : 0 ≤ b) (hv0 : 0 ≤ vmin) (hv : vmin ≤ v)
    (h1 : c₁ ≤ cm) (h2 : c₁ ≤ ct * vmin^2 / 16) :
    NF * (B * Real.exp (-cm * b)) + NF * (L+1)^2 * (Ct * Real.exp (-ct * b * (v/4)^2)) ≤
      (NF * B + NF * (L+1)^2 * Ct + 1) * Real.exp (-c₁ * b) := by
  have e1 : Real.exp (-cm * b) ≤ Real.exp (-c₁ * b) := by
    rw [Real.exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right h1 hb
  have e2 : Real.exp (-ct * b * (v/4)^2) ≤ Real.exp (-c₁ * b) := by
    rw [Real.exp_le_exp, show -ct * b * (v/4)^2 = -(ct * v^2/16 * b) by ring,
      neg_mul, neg_le_neg_iff]
    refine mul_le_mul_of_nonneg_right (h2.trans ?_) hb
    have h3 : vmin^2 ≤ v^2 := pow_le_pow_left₀ hv0 hv 2
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hct) (by norm_num)
  have h3 := mul_le_mul_of_nonneg_left e1 (mul_nonneg hNF hB)
  have h4 := mul_le_mul_of_nonneg_left e2 (show 0 ≤ NF * (L+1)^2 * Ct by positivity)
  have h5 := (Real.exp_pos (-c₁ * b)).le
  linear_combination h3 + h4 + h5

theorem mass_half {C c b : ℝ} (hc : 0 < c) (hb : 2*C/c ≤ b) :
    C * Real.exp (-c * b) ≤ 1/2 := by
  have h1 : c*b ≤ Real.exp (c*b) := by linarith [Real.add_one_le_exp (c*b)]
  have h2 : 2*C ≤ c*b := by rw [div_le_iff₀ hc] at hb; linarith
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

end DelReverseDensity

open DelReverseDensity in
theorem DelReverseDensity.proof : DelReverseDensity.Stmt := by
  intro L hL tests ht c B a csp M' power Cc ac Ch ch vh agr Cmove cDrop cPath αHist Ctail ctail
    atail M Ader j s₀ Pmove hc hB ha hcsp hac hch hvh hagr hCm hcD hcP hα hCt hct hat
  obtain ⟨Bm, cm, bm, hBm, hcm, hbm, hmom⟩ := HistoryMoments.proof 3 le_rfl αHist hα Cmove Pmove
    cDrop cPath s₀ hCm hcD hcP 1 le_rfl
  obtain ⟨E, hE1, hE⟩ := CompactLocalCentres.exp_siteDist_sum (a := 2*csp) (by linarith)
  set K : ℝ := 4 * (B*E + 2*|M 4|) * ((L:ℝ)+1)^2 + 16 with hK
  have hE0 : 0 ≤ E := by linarith
  have hK0 : 0 < K := by positivity
  obtain ⟨N₀, hN₀⟩ := widths (L := (L:ℝ)) (Ccut := 32*K) hat hagr hCt (by positivity)
    (Nat.cast_nonneg _)
  set C₀ : ℝ := max N₀ (max (s₀:ℝ) (2*(j:ℝ)+3)) with hC₀
  have hC₀3 : (3:ℝ) ≤ C₀ := by
    refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
    have : (0:ℝ) ≤ j := Nat.cast_nonneg _
    linarith
  have hτ : 0 < tests.τ := ht.2.2.2.2.1
  have hτ1 : tests.τ < 1 := ht.2.2.2.2.2.1
  have hσ : 0 < tests.σ := ht.2.2.2.2.2.2.2.2.2.2.1
  have hkδ : 0 < tests.kpen * tests.δ := mul_pos ht.2.1 ht.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  set rr := Real.sqrt (tests.kpen * tests.δ) with hrr
  have hrr0 : 0 < rr := Real.sqrt_pos.2 hkδ
  set t₀ := min (tests.τ/200) (min (tests.σ/4) (rr/4)) with ht₀
  have ht₀0 : 0 < t₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have ht₀τ : t₀ ≤ tests.τ/200 := min_le_left _ _
  have ht₀σ : t₀ ≤ tests.σ/4 := (min_le_right _ _).trans (min_le_left _ _)
  have ht₀r : t₀ ≤ rr/4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨C₀, 32*K, t₀, (le_max_left _ _).trans (le_max_right _ _), by linarith,
    by positivity, ht₀0, by linarith, ?_⟩
  intro χ eps acc heps heps1 hacc hacct radius
  have hacc1 : acc < 1 := by linarith
  have hea : 0 < eps*acc := mul_pos heps hacc
  have heac : eps*acc ≤ 1 := by
    have := mul_le_mul heps1.le hacc1.le hacc.le zero_le_one
    linarith
  have hlog : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.log ((2+x)/(eps*acc)) := by
    intro x hx
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hea]
    linarith
  set Na : ℕ := (2*radius+1)^2 with hNa
  set wmax : ℕ := ⌈C₀ * (1 + Real.log ((2 + (Na:ℝ))/(eps*acc)))⌉₊ with hwmax
  set N1 : ℕ := Na*(4*wmax+1)^2 with hN1
  have hNa0 : 0 < Na := by positivity
  have hN10 : (0:ℝ) < N1 := by
    have : 0 < N1 := Nat.mul_pos hNa0 (pow_pos (Nat.succ_pos _) 2)
    exact_mod_cast this
  set vmin := min (acc/2) (eps/(32*K*N1)) with hvmin
  have hvmin0 : 0 < vmin := lt_min (by positivity) (by positivity)
  set NF : ℝ := (N1:ℝ) + Na with hNF
  set c₁ := min cm (ctail*vmin^2/16) with hc₁
  have hc₁0 : 0 < c₁ := lt_min hcm (by positivity)
  set Cf := NF*Bm + NF*((L:ℝ)+1)^2*Ctail + 1 with hCf
  have hNF0 : 0 ≤ NF := by positivity
  have hCf0 : 0 < Cf := by positivity
  refine ⟨Cf, c₁, max (max 1 bm) (2*Cf/c₁), hCf0, hc₁0,
    (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  intro g hg _ D p θ alloc hDt hDb hH hcf hcc hin hinc hZ hR hS hIn hstep halloc hθ hθ' Sstar
    hcen hres o A W hoA hAW w P₀ P₁ F v
  subst hg
  have hb1 : 1 ≤ D.b := (le_max_left _ _).trans ((le_max_left _ _).trans hH)
  have hbbm : bm ≤ p.b := hDb ▸ (le_max_right _ _).trans ((le_max_left _ _).trans hH)
  have hbc : 2*Cf/c₁ ≤ D.b := (le_max_right _ _).trans hH
  -- the width
  have hwlog : C₀ * (1 + Real.log ((2 + (A.card:ℝ))/(eps*acc))) ≤ (w:ℝ) := Nat.le_ceil _
  have hwC : C₀ ≤ (w:ℝ) := by
    refine le_trans ?_ hwlog
    have := hlog (A.card:ℝ) (Nat.cast_nonneg _)
    exact le_mul_of_one_le_right (by linarith) (by linarith)
  have hw3 : 3 ≤ w := by exact_mod_cast hC₀3.trans hwC
  have hsw : s₀ ≤ w := by
    exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hwC
  have hjw : 2*j+3 ≤ w := by
    have h : ((2*j+3 : ℕ) : ℝ) ≤ (w:ℝ) := by
      push_cast
      exact ((le_max_right _ _).trans (le_max_right _ _)).trans hwC
    exact_mod_cast h
  -- the sets
  have hA : A ⊆ Compact.ball o radius := Finset.subset_union_left.trans hAW
  have hWb : W ⊆ Compact.ball o radius := Finset.subset_union_right.trans hAW
  have hAne : A.Nonempty := ⟨o, hoA⟩
  have hAc : A.card ≤ Na :=
    (Finset.card_le_card hA).trans (DelPairedReverse.card_ball o radius)
  have hA1 : (1:ℝ) ≤ A.card := by exact_mod_cast Finset.card_pos.2 hAne
  have hwm : w ≤ wmax := by
    refine Nat.ceil_mono (mul_le_mul_of_nonneg_left ?_ (by linarith))
    have h1 : (A.card:ℝ) ≤ Na := by exact_mod_cast hAc
    have h2 := Real.log_le_log (x := (2+(A.card:ℝ))/(eps*acc)) (y := (2+(Na:ℝ))/(eps*acc))
      (by positivity) (by gcongr)
    linarith
  have hP1c : P₁.card ≤ A.card * (4*w+1)^2 := by
    refine (card_nbhd_le A (2*w)).trans_eq ?_
    rw [show 2*(2*w)+1 = 4*w+1 by ring]
  have hP1N : P₁.card ≤ N1 :=
    hP1c.trans (Nat.mul_le_mul hAc (Nat.pow_le_pow_left (by omega) 2))
  have hP11 : (1:ℝ) ≤ P₁.card := by
    exact_mod_cast Finset.card_pos.2 ⟨o, DelPairedReverse.self_nbhd A (2*w) hoA⟩
  have hvdef : v = min (acc/2) (eps/(32*K*P₁.card)) := rfl
  have hP10 : (0:ℝ) < P₁.card := by linarith
  have hv0 : 0 < v := lt_min (by positivity) (by positivity)
  have hvacc : v ≤ acc/2 := min_le_left _ _
  have hvv : vmin ≤ v := by
    have h : (P₁.card:ℝ) ≤ N1 := by exact_mod_cast hP1N
    exact min_le_min le_rfl (by gcongr)
  have hvol : (P₁.card:ℝ) ≤ (A.card:ℝ) * (4*(w:ℝ)+1)^2 := by exact_mod_cast hP1c
  obtain ⟨hdisc, hagrw⟩ := hN₀ C₀ (le_max_left _ _) (A.card:ℝ) eps acc (w:ℝ) (P₁.card:ℝ)
    hA1 heps heps1 hacc hacc1 hwlog hP11 hvol
  -- the setting on the grid
  subst hDt
  have H : Setting D p Sstar Cmove Pmove cDrop cPath θ alloc j Ctail ctail atail :=
    setting_of_input hL hCm hcD hcP hin hDb hcf hcc hZ hR hS hstep hθ hθ' hcen hres
  obtain ⟨I, Iφ, IU, Iτ, Is, Ia, IS, IM⟩ := incrementData_of_input (g := g) hL (E := E)
    hB.le hcsp (fun x => hE g.fine x) hτ1 hin hinc hstep
  refine ⟨fun V V' => rotEquiv (matchRot D.tests.τ Sstar P₀ V V'),
    measurable_matchRot H.continuousOn_minima P₀, ?_⟩
  intro V V' hV hV' hag
  have P : PairFacts D p Sstar V V' P₀ F v (matchRot D.tests.τ Sstar P₀ V V') Cmove Pmove
      cDrop cPath θ alloc :=
    H.pairFacts (W := W) hw3 (by omega) hv0 (by rw [← hrr]; linarith) (by linarith) hV hV' hag
  refine ⟨H.restricted (A := A) (W := W) hw3 P I Iφ IU Iτ (Is ▸ hsw) (by linarith) (K := K)
    (by rw [Ia]; exact hagrw) (by rw [IS, IM]) (by rw [IS, IM]; positivity)
    (small_osc hK0 hP10 hvdef), ?_⟩
  have hfine : ((Finset.univ.filter fun x => g.index x ∈ F).card : ℝ) ≤
      NF * ((g.L:ℝ)+1)^2 ∧ (F.card:ℝ) ≤ NF := by
    have h1 : F.card ≤ N1 + Na := (Finset.card_union_le _ _).trans
      (Nat.add_le_add hP1N ((Finset.card_le_card hWb).trans
        (DelPairedReverse.card_ball o radius)))
    have h2 : (F.card:ℝ) ≤ NF := by rw [hNF]; exact_mod_cast h1
    have h3 : ((Finset.univ.filter fun x => g.index x ∈ F).card : ℝ) ≤
        (F.card:ℝ) * ((g.L:ℝ)+1)^2 := by exact_mod_cast card_fineSites_le H.legal F
    exact ⟨h3.trans (mul_le_mul_of_nonneg_right h2 (by positivity)), h2⟩
  have hbad : ∀ U : Config g.Y 3, Ecut D.tests.rate U < 8 * D.tests.T →
      (DelJointDraw D p U).real (badDraw p F (Sstar U) (v/4)) ≤
        Cf * Real.exp (-c₁*D.b) := by
    intro U hU
    have h := bad_small D p H.finite H.weight (S := Sstar) (Ct := Ctail) (ct := ctail)
      (atail := atail) (B := Bm * Real.exp (-cm * p.b)) hCt.le
      (mul_nonneg hBm.le (Real.exp_pos _).le) H.tail
      (fun r hr => by rw [hstep.2.2.2.1]; exact hr) H.prob
      (fun r hr o => hmom g.coarse H.legal.1 g.X g.Y g.TestLabel p hbbm hR hS hIn ∅
        MeasurableSet.empty r hr o)
      U hU F (u := v/4) (by positivity) hfine.2 hfine.1
    refine h.trans ?_
    rw [← hDb]
    exact bad_numeric hNF0 hBm.le hCt.le hct.le (by linarith) hvmin0.le hvv (min_le_left _ _)
      (min_le_right _ _)
  have hdec : ∀ x, g.index x ∉ P₀ → dist (Sstar V x) (Sstar V' x) ≤
      Ctail * Real.exp (-atail * w) :=
    fun x hx => H.minima_decay hCt.le hat.le hAne hV hV' hag w x hx
  exact Setting.mass_accuracy H (W := W) P Finset.subset_union_right
    (mul_nonneg hCt.le (Real.exp_pos _).le) hdisc hvacc (mass_half hc₁0 hbc) hdec hbad χ

end SigmaModel
