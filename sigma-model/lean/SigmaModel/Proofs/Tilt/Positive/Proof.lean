module

public import SigmaModel.Proofs.Tilt.Positive.Estimate
public import SigmaModel.Proofs.Tilt.Positive.Thresholds
public import SigmaModel.Proofs.Cal.TiltProjection.Proof
public import SigmaModel.Statements.Tilt.LargeRules

/-!
# TiltPositive (P2:L5335–5379)

The reference singleton MGF and spin-flip symmetry control the high reference moment.
Uniformity in the square origin transfers the trimmed estimate to the full square.
-/

public section

open Finset MeasureTheory InformationTheory
open scoped ENNReal

namespace SigmaModel

open Compact Stiff Cal Tilt

/-- The positive part estimate using the rectangle moments and the two MGF bounds. -/
theorem TiltPositive.proof_of (rectangles : TiltRectangleMoments.Stmt)
    (localization : TiltRectangleLocalization.Stmt) (upper : TiltUpper.Stmt) :
    TiltPositive.Stmt := by
  classical
  unfold TiltRectangleMoments.Stmt at rectangles
  unfold TiltRectangleLocalization.Stmt at localization
  unfold TiltUpper.Stmt at upper
  refine forLargeRules_mono (fun r hr h => ?_)
    (forLargeRules_and rectangles (forLargeRules_and localization upper))
  obtain ⟨⟨HM, hHM₁, hM⟩, ⟨HL, hHL₁, hL⟩, ⟨HU, hHU₁, hU⟩⟩ := h
  obtain ⟨HI, hHI₁, hI⟩ := CalSamplingIncrements.proof r hr
  let H₀ := max (max HM HL) (max HU HI)
  refine ⟨H₀, hHM₁.trans (by dsimp [H₀]; exact le_max_of_le_left (le_max_left _ _)), ?_⟩
  intro H hH m hm hind j A hA u hu δ hδ
  have hHM : HM ≤ H := (le_max_left _ _).trans ((le_max_left _ _).trans hH)
  have hHL : HL ≤ H := (le_max_right _ _).trans ((le_max_left _ _).trans hH)
  have hHU : HU ≤ H := (le_max_left _ _).trans ((le_max_right _ _).trans hH)
  have hHI : HI ≤ H := (le_max_right _ _).trans ((le_max_right _ _).trans hH)
  obtain ⟨Cr, hCr, hrect⟩ := hM H hHM m hm hind j A hA u hu
  obtain ⟨Cu, cu, hCu, hcu, hupper⟩ := hU H hHU j A hA u hu m (by omega)
  obtain ⟨Cs, cs, hCs, hcs, hsingle⟩ := hU H hHU j A hA u hu 1 (by decide)
  obtain ⟨C, hC, hcmp⟩ := conditional_cumulant_compare.{0} m hm
  let B := 2 * ((2*m+2 : ℕ).factorial : ℝ) * Real.exp (2*Cs)
  let Q := 1+(Cr+1)+B
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  let δ₁ := δ/9
  obtain ⟨t, ht, ht₁, htBudget⟩ :=
    choose_taylor_parameter m (C := Cu+C*Q) (δ := δ₁) (by positivity) (by positivity)
  let w := t^m/(m.factorial : ℝ)
  let budget := w*δ₁/8
  have hw : 0 < w := by dsimp [w]; positivity
  have hbudget : 0 < budget := by dsimp [budget]; positivity
  let η := budget/(Q+1)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨K, hK, hcmp⟩ := hcmp η hη
  let εm := min 1 (budget/(K*m+w+1))
  have hεm : 0 < εm := lt_min zero_lt_one (by positivity)
  have hεm₁ : εm ≤ 1 := min_le_left _ _
  have hηQ : η*Q ≤ budget := by
    have h := (div_mul_cancel₀ budget (show Q+1 ≠ 0 by positivity))
    change η*(Q+1) = budget at h
    nlinarith only [h, hη.le]
  have hεmK : (K*m+w)*εm ≤ budget := by
    have h := (le_div_iff₀ (by positivity : 0 < K*(m:ℝ)+w+1)).mp (min_le_right
      (1:ℝ) (budget/(K*m+w+1)))
    change εm*(K*m+w+1) ≤ budget at h
    nlinarith only [h, hεm.le]
  obtain ⟨k, hjk, hk⟩ := hrect εm hεm
  obtain ⟨b₀, hb₀, hbrec⟩ := hk k le_rfl
  obtain ⟨Cl, cl, hCl, hcl, hlocal⟩ := hL H hHL j k hjk A hA u
  obtain ⟨Ci, ci, hCi, hci, hinc⟩ := hI H hHI k
  let d := min (ci/2) (1/2)
  have hd : 0 < d := lt_min (half_pos hci) (by norm_num)
  have hd₁ : d < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hdc : 2*d ≤ ci := by
    have := min_le_left (ci/2) (1/2 : ℝ)
    change d ≤ ci/2 at this
    linarith
  let P := Ci * ((r.L^k : ℕ) : ℝ)^2 * (4/d)^2
  have hmesh : 2 ≤ r.t.mesh := hr.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp : 0 < d / (r.t.mesh : ℝ) := div_pos hd (by exact_mod_cast (by omega : 0 < r.t.mesh))
  obtain ⟨b₁, hb₁, hsmall⟩ :=
    eventual_rectangle_errors Cu cu Cl cl P (d/r.t.mesh) hcu hcl hp hbudget
  let b := max b₀ b₁
  have hb : 100 ≤ b := hb₁.trans (le_max_right _ _)
  have hsmall := hsmall b (le_max_right _ _)
  obtain ⟨h₀, β₀, ε₀, hh₀, hβ₀, hε₀, hrun⟩ := hbrec b (le_max_left _ _)
  obtain ⟨β₁, hdepth⟩ := large_depth r.n r.L H (r.C₁+2) k hr.1 (by have := hr.2.1; omega)
  let ε := min ε₀ (budget/(4*(b : ℝ)^2))
  have hε : 0 < ε := lt_min hε₀ (by positivity)
  refine ⟨max h₀ b, max β₀ β₁, ε, lt_max_of_lt_left hh₀,
    hβ₀.trans (le_max_left _ _), hε, ?_⟩
  intro s hs D hsH hβ hj E hE hO o h hh hR T hT hKL
  have hbh : b ≤ h := (le_max_right _ _).trans hh
  have hkJ : k ≤ s.J := by
    unfold Schedule.J
    rw [hE.1.1, hE.1.2.1, hE.1.2.2.2.1, hsH]
    exact hdepth s.β ((le_max_right _ _).trans hβ)
  let i := levelAt s k hkJ
  have hi : depth i = k := depth_levelAt k hkJ
  have hnz : NeZero (s.sideAt true i / s.mesh) := by
    refine ⟨Nat.ne_of_gt ((show 0 < 3 by decide).trans_le ?_)⟩
    rw [hE.1.2.2.1]
    exact hE.1.2.2.2.2.2.1 true i (Nat.le_of_lt_succ i.isLt)
  have hP := hE.2.2.2.1.1
  have hTP : T ≪ E.P := (klDiv_ne_top_iff.mp (hKL.trans_lt ENNReal.ofReal_lt_top).ne).1
  obtain ⟨hT₀, _, _, _, _, _, _, hproj, _⟩ := CalTiltProjection.proof r s hs D E hE T hT hTP i
  let ρT := (E.T0 T).map (Run.ωApp i)
  let ρ := E.P.map (Run.ωApp i)
  have hkl : klDiv ρT ρ ≤ ENNReal.ofReal (ε*(h : ℝ)^2) :=
    (klDiv_map_le (E.T0 T) E.P (TiltRectangleMoments.measurable_omegaApp i)).trans (hproj.trans hKL)
  have hklfin : klDiv ρT ρ ≠ ∞ := (hkl.trans_lt ENNReal.ofReal_lt_top).ne
  have hklb : (klDiv ρT ρ).toReal ≤ Fintype.card (Tile h b)*budget :=
    entropy_allowance (by omega) hbh hbudget.le
      (ENNReal.toReal_le_of_le_ofReal (by positivity) hkl) (min_le_right _ _)
  have hKL₀ : klDiv T E.P ≤ ENNReal.ofReal (ε₀*(h : ℝ)^2) := hKL.trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))
  obtain ⟨hUm, hUi⟩ := hinc s hs D hsH true E hE i hi
  let Z := runTest hs j hj A (u s.n)
  have href (x : s.LevelSite true (Fin.last s.J)) : moment E.P (Z x) (2*m+2) ≤ B := by
    have h := hsingle s hs D hsH E hE hj {x} 0 1 le_rfl one_pos le_rfl
      (by simp)
    simp only [Icc_self, sum_singleton, card_singleton, Nat.cast_one, Nat.factorial_one,
      div_one, one_mul, mul_zero, Real.exp_zero, mul_one, one_pow] at h
    rw [jointCumulant_one_real, runTest_mean_zero hE, zero_add] at h
    have hbnd := abs_runTest_moment_le hE j hj A (u s.n) x (2*m+2)
      (C := 2*Cs) (h.trans_eq (by ring))
    have he (z : Run s true) : |Z x z| ^ (2*m+2) = Z x z ^ (2*m+2) := by
      rw [← abs_pow, abs_of_nonneg ((show Even (2*m+2) from ⟨m+1, by omega⟩).pow_nonneg _)]
    change (∫ z, |Z x z| ^ (2*m+2) ∂E.P) ≤ B at hbnd
    simpa only [moment, he] using hbnd
  let g := Cu*(t^(m+1)+Real.exp (-cu*Real.sqrt b))
  let ℓ := Cl*Real.exp (-cl*Real.sqrt b)
  let a := P*(b : ℝ)^2*Real.exp (-(d/r.t.mesh)*Real.sqrt b)
  have hnum : g+budget+a+ℓ+(η+C*t^(m+1))*Q+(K*m+w)*εm ≤ w*δ₁ := by
    dsimp only [g, ℓ, a]
    change (Cu+C*Q)*t^(m+1) ≤ budget at htBudget
    have he : (8:ℝ)*budget = w*δ₁ := by dsimp [budget]; ring
    nlinarith only [he, hbudget.le, hsmall, htBudget, hηQ, hεmK]
  have htrims (o' : s.LevelSite true (Fin.last s.J)) :
      (∑ l : Tile h b, ∑ x ∈ trimmed o' l 2, max (moment (E.T0 T) (Z x) m -
        moment E.P (Z x) m) 0) ≤ (Fintype.card (Tile h b) : ℝ)*(b-4*collar b : ℕ)^2*δ₁ := by
    obtain ⟨fixed, -⟩ := nonempty_of_measure_ne_zero (μ := ρT) (s := Set.univ) (by
      have : IsProbabilityMeasure ρT :=
        (Measure.isProbabilityMeasure_map_iff
          (TiltRectangleMoments.measurable_omegaApp i).aemeasurable).mpr hT₀
      simp)
    obtain ⟨hBound, hdom⟩ := rectangle_product_comparison hE k hi hCi hci hd hd₁ hdc hUm hUi
      (by omega) hbh hR o' fixed
    have hmom := hrun s hs D hsH ((le_max_left _ _).trans hβ) hkJ E hE hO o' h
      ((le_max_left _ _).trans hh) hR T hKL₀ hj (by omega) hbh fixed
    obtain ⟨_, hlower, hhigh, htop⟩ := hmom
    have hloc := hlocal s hs D hsH E hE hO hkJ hj o' h b (by omega) hbh hR
    have hU' (J : Finset (s.LevelSite true (Fin.last s.J))) (hsep :
        ∀ x ∈ J, ∀ y ∈ J, x ≠ y → Real.sqrt b ≤ siteDist x y) :
        logMGF E.P (fun z => ∑ x ∈ J, Z x z) t ≤
          (∑ x ∈ J, cumulantSum E.P (Z x) m t) + J.card*g := by
      have h := hupper s hs D hsH E hE hj J (Real.sqrt b) t (Real.sqrt_nonneg _) ht ht₁ hsep
      change Real.log (∫ z, Real.exp (t * ∑ x ∈ J, Z x z) ∂E.P) ≤
        (∑ x ∈ J, cumulantSum E.P (Z x) m t) + Cu * J.card *
          (t^(m+1)+Real.exp (-cu*Real.sqrt b)) at h
      unfold logMGF g
      convert h using 1
      ring
    have h := estimate_trims (o := o') (m := m) (u := u s.n) hE
      (levelAt_le hjk.le hj hkJ) hbh hb hR (E.T0 T) fixed ht ht₁ hcmp hC.le hη.le hK
      hUm hBound (show 0 ≤ ℓ by dsimp [ℓ]; positivity) (show 0 ≤ g by dsimp [g]; positivity) hεm.le
      hklfin hklb (fun l x hx => (hloc l x hx).2.2) hdom hU' href hlower
      (fun z => (hhigh z).trans (add_le_add_right hεm₁ _)) htop
    exact le_of_mul_le_mul_left (h.trans (mul_le_mul_of_nonneg_left hnum (by positivity)
      |>.trans_eq (by ring))) hw
  have h := square_sum_le_of_trimmed o hb hbh (by simpa only [Fin.val_last] using hR)
    (fun x => max (moment (E.T0 T) (Z x) m - moment E.P (Z x) m) 0)
    (fun _ => le_max_right _ _) (by dsimp [δ₁]; positivity) htrims
  exact h.trans_eq (by dsimp [δ₁]; ring)

end SigmaModel
