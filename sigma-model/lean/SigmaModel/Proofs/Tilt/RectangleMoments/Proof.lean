module

public import SigmaModel.Proofs.Tilt.RectangleMoments.Application
public import SigmaModel.Statements.Tilt.LargeRules

/-! TiltRectangleMoments, P2:L5325–5351. -/

public section

open MeasureTheory InformationTheory Filter
open scoped ENNReal NNReal

namespace SigmaModel

open Compact Stiff Cal Tilt
open TiltRectangleMoments

private theorem cal_to_tilt {P : Cal.Rules → Prop} (h : Cal.ForLargeRules P) :
    Tilt.ForLargeRules P :=
  Tilt.calRules_mono (fun _ _ hP _ => hP) h

private theorem power_budget {a p : ℕ} (ha : a ≤ p) {B C c : ℝ} (hB : 1 ≤ B) (hC : 0 ≤ C)
    {b : ℕ} {e : ℝ} (he : (p : ℝ) * B ^ p * C * Real.exp (-c * Real.sqrt b) ≤ e) :
    (a : ℝ) * B ^ (a-1) * (C * Real.exp (-c * Real.sqrt b)) ≤ e := by
  calc
    _ ≤ (p : ℝ) * B ^ p * (C * Real.exp (-c * Real.sqrt b)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (by exact_mod_cast ha) (pow_le_pow_right₀ hB (by omega))
          (pow_nonneg (zero_le_one.trans hB) _) (Nat.cast_nonneg _)) (by positivity)
    _ ≤ _ := by simpa only [mul_assoc] using he

/-- Conditional rectangle moments with the open calibration and localization inputs. -/
theorem TiltRectangleMoments.proof_of
    (localize : TiltRectangleLocalization.Stmt)
    (testLimit : CalTestsLimit.Stmt) (testLocal : CalTestsLocal.Stmt)
    (scalar : CalScalarMoments.Stmt) : TiltRectangleMoments.Stmt := by
  classical
  apply Tilt.forLargeRules_mono _ (Tilt.forLargeRules_and localize
    (Tilt.forLargeRules_and (cal_to_tilt (tests_from_cal testLimit))
      (Tilt.forLargeRules_and (cal_to_tilt testLocal) (cal_to_tilt scalar))))
  intro r hr ⟨hloc, hlimit, htests, hscalar⟩
  obtain ⟨H₁, hH₁, hloc⟩ := hloc
  obtain ⟨H₂, -, hlimit⟩ := hlimit
  obtain ⟨CY, _, _, hCY, _, H₃, -, htests⟩ := htests
  obtain ⟨H₄, -, hscalar⟩ := hscalar
  obtain ⟨H₅, -, hincrements⟩ := CalSamplingIncrements.proof r hr
  let H₀ := max H₁ (max H₂ (max H₃ (max H₄ H₅)))
  refine ⟨H₀, hH₁.trans (le_max_left _ _), ?_⟩
  intro H hH m hm hind j A hA u _
  obtain ⟨hh₁, hh₂, hh₃, hh₄, hh₅⟩ :
      H₁ ≤ H ∧ H₂ ≤ H ∧ H₃ ≤ H ∧ H₄ ≤ H ∧ H₅ ≤ H := by
    simpa only [H₀, max_le_iff] using hH
  have hCL : 0 < r.CL := by unfold Cal.Rules.Valid at hr; tauto
  have hkmesh : 0 < r.t.mesh := by
    have h : 2 ≤ r.t.mesh := by unfold Cal.Rules.Valid at hr; tauto
    omega
  let p := 2*m+2
  have hp : 0 < p := by dsimp [p]; omega
  obtain ⟨CM, hCM, hscalar⟩ := hscalar p (by exact_mod_cast hp)
  let F : ℝ := CM * (r.CL * (H + j)) ^ spinNu r.n 1
  let C : ℝ := (max 1 ((∑ a, |u r.n a|) * F)) ^ p
  have hC : 0 < C := by
    dsimp [C]
    exact pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _
  refine ⟨C, hC, fun δ hδ => ?_⟩
  let e := δ / 4
  have he : 0 < e := by dsimp [e]; positivity
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hlow (a : Fin m) := hind a a.isLt j A hA (fun n => linearPower (u n) (a : ℕ))
    (fun n => linearPower_homogeneous (u n) _) e he
  unfold UniformTilts at hlow
  choose nL βL ηL hnL hβL hηL hlow using hlow
  have hpost (a : Fin (p+1)) : ∀ᶠ k : ℕ in atTop, TestComparison r H j A u a k e := by
    obtain ⟨k₀, h₀⟩ := hlimit H hh₂ j A u a e he
    exact eventually_atTop.mpr ⟨k₀, h₀⟩
  obtain ⟨kT, hkT⟩ := eventually_atTop.mp (eventually_all.mpr hpost)
  refine ⟨max (j+1) kT, by omega, ?_⟩
  intro k hk
  have hjk : j < k := (Nat.lt_succ_self j).trans_le ((le_max_left _ _).trans hk)
  have hpost := hkT k ((le_max_right _ _).trans hk)
  unfold TestComparison at hpost
  choose nP βP ηP hnP hβP hηP hpost using hpost
  let N := max (Finset.univ.sup nL) (Finset.univ.sup nP)
  let β₀ := max (Finset.univ.sup' Finset.univ_nonempty βL)
    (Finset.univ.sup' Finset.univ_nonempty βP)
  let η := min (Finset.univ.inf' Finset.univ_nonempty ηL)
    (Finset.univ.inf' Finset.univ_nonempty ηP)
  have hη : 0 < η := lt_min
    ((Finset.lt_inf'_iff _).mpr fun a _ => hηL a)
    ((Finset.lt_inf'_iff _).mpr fun a _ => hηP a)
  have hηl (a : Fin m) : η ≤ ηL a :=
    (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ a))
  have hηp (a : Fin (p+1)) : η ≤ ηP a :=
    (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ a))
  have hβ₀ : H ≤ β₀ := (hβL ⟨0, hm⟩).trans
    ((Finset.le_sup' βL (Finset.mem_univ ⟨0, hm⟩)).trans (le_max_left _ _))
  obtain ⟨CLoc, cLoc, hCLoc, hcLoc, hloc⟩ := hloc H hh₁ j k hjk A hA u
  obtain ⟨CE, cE, hCE, hcE, hincrements⟩ := hincrements H hh₅ k
  let B : ℝ := max 1 ((∑ a, |u r.n a|) * (CY * (r.CL * (H + k)) ^ spinNu r.n 1))
  have hB : 1 ≤ B := le_max_left _ _
  let γ := (e / (2 * B ^ m)) ^ 2
  have hγ : 0 < γ := by
    have : 0 < B := zero_lt_one.trans_le hB
    positivity
  have hsmall : 2 * B ^ m * Real.sqrt γ ≤ e := by
    rw [show γ = (e / (2 * B ^ m)) ^ 2 from rfl, Real.sqrt_sq (by
      exact div_nonneg he.le (mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans hB) _))),
      mul_div_cancel₀]
    exact (mul_pos (by norm_num) (pow_pos (zero_lt_one.trans_le hB) _)).ne'
  let aE := min (cE/2) (1/2)
  have haE : 0 < aE := lt_min (by positivity) (by norm_num)
  have haE₁ : aE < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have haEc : 2 * aE ≤ cE := by
    have : aE ≤ cE/2 := min_le_left _ _
    linarith
  let a := aE / (r.t.mesh : ℝ)
  have ha : 0 < a := div_pos haE (by exact_mod_cast hkmesh)
  let K : ℝ := CE * ((r.L ^ k : ℕ) : ℝ)^2 * (4/aE)^2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨b₀, hb₀, hbdata⟩ := rectangle_side_threshold ha hcLoc he hη hγ hK
    (P := (p : ℝ) * B^p * CLoc) N
  refine ⟨b₀, by omega, fun b hb => ?_⟩
  obtain ⟨hb100, hbN, haBound, hγBound, hlocBudget⟩ := hbdata b hb
  have hbN₂ : N ≤ (b - 4 * collar b)^2 := hbN.trans (Nat.le_pow (by decide))
  let ε := min (η / 16) (γ / (4 * (b : ℝ)^2))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  refine ⟨b, β₀, ε, by omega, hβ₀, hε, ?_⟩
  intro s hs D hsH hβ hkJ E hE hSupport o h hfit hR T _ hEnt hj _ _
  dsimp only
  intro inst
  let ik := Cal.levelAt s k hkJ
  let ij := Cal.levelAt s j hj
  have hik : Cal.depth ik = k := depth_levelAt s k hkJ
  have hij : Cal.depth ij = j := depth_levelAt s j hj
  obtain ⟨hn, hL, hmesh, -⟩ := hE.1
  have hYs (x : s.LevelSite true ij) :
      Measurable (fun V => E.Y ik ij V x) ∧
      (∀ V ∈ outputSupport s true ik r.a₂ r.cut,
        ‖E.Y ik ij V x‖ ≤ CY * (r.CL * (H + k)) ^ spinNu r.n 1) := by
    have hki : ik ≤ ij := by
      change s.J - k ≤ s.J - j
      omega
    obtain ⟨h, hh, -⟩ := htests s hs D (by linarith) E hE ik ij hki x
    exact ⟨h, fun V hV => (hh V hV).trans (mul_le_mul_of_nonneg_left
      (by simpa only [hn] using strength_rpow_le hE hik hsH) hCY.le)⟩
  have htests' := vertex_tests_bounded (A := A) (u := u s.n) (hj := hj) (k := ik)
    hE _ hYs hSupport
  obtain ⟨hmE, hinc⟩ := hincrements s hs D hsH true E hE ik hik
  have hinc' := energy_increments hE hmE hinc
  let L : LocalData E r ik j hj A (u s.n) o h b :=
    ⟨hE, hmE, ⟨CE, hinc'.1⟩, (fun x => (htests' x).1), B, hB,
      (fun x q => ((htests' x).2 q).trans (by rw [hn]; exact le_max_right _ _)),
      CLoc * Real.exp (-cLoc * Real.sqrt b),
      (fun i x hx q => (hloc s hs D hsH E hE hSupport hkJ hj o h b
        (by omega) hfit hR i x hx).2.2 q)⟩
  have stats : L.StatisticalBounds m C e η := by
    constructor
    · intro d hd W hW S hS hSP hSKL
      let q : Fin (p+1) := ⟨d, by dsimp [p]; omega⟩
      have hNW : nP q ≤ W.card := (Finset.le_sup (f := nP) (Finset.mem_univ q)).trans
        ((le_max_right _ _).trans (hbN₂.trans hW))
      have hβP' := (Finset.le_sup' βP (Finset.mem_univ q)).trans
        ((le_max_right _ _).trans hβ)
      exact hpost q s hs D hsH hβP' E hE hj hkJ W hNW S hS hSP
        (hSKL.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (hηp q) (Nat.cast_nonneg _))))
    · intro d hd i S hS hSP hSKL
      let q : Fin m := ⟨d, hd⟩
      have hnl : nL q ≤ L.coreSide :=
        (Finset.le_sup (f := nL) (Finset.mem_univ q)).trans ((le_max_left _ _).trans hbN)
      have hβL' := (Finset.le_sup' βL (Finset.mem_univ q)).trans
        ((le_max_left _ _).trans hβ)
      have hi := hlow q s hs D hsH hβL' hj E hE hSupport (trimOrigin o i 2) L.coreSide
        hnl (by
          change 2 * (b - 4 * collar b) ≤ s.sideAt true s.J
          have := Nat.sub_le b (4*collar b)
          omega) S
        (hSKL.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hηl q) (sq_nonneg _))))
      have hcard : 0 < ((L.core i).card : ℝ) := by
        rw [L.core_card (by omega) i, Nat.cast_pow]
        have hnS : 0 < L.coreSide := hnl.trans_lt' (hnL q)
        exact pow_pos (by exact_mod_cast hnS) _
      dsimp only at hi
      rw [show square (trimOrigin o i 2) L.coreSide = L.core i from
        (trimmed_eq_square o i 2).symm, meanGap] at hi
      simpa only [eval_linearPower, LocalData.runMean, runTest, q] using (div_le_iff₀ hcard).mp hi
    · intro S hS hSP x
      have hpEven : Even p := ⟨m+1, by dsimp [p]; omega⟩
      have hHpos : 0 ≤ H := by linarith [hH₁.trans hh₁]
      exact restart_scalar_bound hE hsH hHpos hj hp hpEven u hCM.le hCL
        (fun V hV => hscalar s hs D (by linarith) E hE (Fin.last s.J) V hV ij) S hSP x
    · intro d hd
      exact power_budget (by simpa [p] using hd) hB hCLoc.le hlocBudget
  intro fixed
  refine L.normalize_moments he.le (by dsimp [e]; linarith) hη.le hγ.le stats
    hb100 hfit hR T hEnt hsmall fixed hCE hcE hinc' ?_ ?_
  · intro i
    refine (rectangle_exterior_cost hs ik o hs.2.2.2.1 (by omega) i hCE.le haE haE₁ haEc).trans ?_
    rw [hik, hL, hmesh]
    have heq : -aE * ((collar b : ℝ) / r.t.mesh) = -a * collar b := by dsimp [a]; ring
    rw [heq]
    exact haBound
  · intro i
    refine (rectangle_other_cost hs ik o hs.2.2.2.1 hfit hR i hCE.le haE haE₁ haEc).trans ?_
    rw [hik, hL, hmesh]
    have heq : -aE * ((collar b : ℝ) / r.t.mesh) = -a * collar b := by dsimp [a]; ring
    rw [heq]
    exact (by dsimp [K]; ring : _ = K * (b : ℝ)^2 * Real.exp (-a * collar b)).le.trans hγBound

end SigmaModel
