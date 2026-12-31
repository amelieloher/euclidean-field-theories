module

public import SigmaModel.Defs.Pred.Matrix
public import SigmaModel.Proofs.Stiff.HistoryInput.Local
public import SigmaModel.Proofs.Ends.ChordSearch.TorusExpSum

/-!
# The incoming energy for `CompactHistoryInput` (P2:L2440–2463)

The regularity of a finite step bounds the remainder of the incoming energy.
The spin quadratic form has its own jets, which live on at most two sites. The
bounds are uniform in the side of the torus.
-/

public section

namespace SigmaModel.CompactHistoryInput

open Compact LiftFlatScore

variable {n R : ℕ} [NeZero R]

/-- The two spins of a pair of sites. -/
private noncomputable def pairMap (x y : Site R R) : (Site R R → Amb n) →L[ℝ] Amb n × Amb n :=
  (ContinuousLinearMap.proj x).prod (ContinuousLinearMap.proj y)

private noncomputable def pairTerm (x y : Site R R) : (Site R R → Amb n) → ℝ :=
  angle id ∘ pairMap x y

private theorem pairTerm_contDiffAt (x y : Site R R) {w : Site R R → Amb n}
    (hw : ∀ z, w z ≠ 0) : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (pairTerm x y) w :=
  (angle_contDiffAt contDiff_id (z := pairMap x y w) (hw _) (hw _)).comp w
    (pairMap (n := n) x y).contDiff.contDiffAt

/-- The jet of one pair at a configuration. -/
private noncomputable def pairJet (q : Config (Site R R) n) {m : ℕ} (I : Fin m → Site R R)
    (v : Fin m → Amb n) (x y : Site R R) : ℝ :=
  iteratedFDeriv ℝ m (pairTerm x y) (fun z => (q z : Amb n)) (dirs I v)

omit [NeZero R] in
private theorem spin_ne (q : Config (Site R R) n) (z : Site R R) : (q z : Amb n) ≠ 0 :=
  CompactMinimumTools.spin_ne_zero _

private theorem pairJet_eq (q : Config (Site R R) n) {m : ℕ} (I : Fin m → Site R R)
    (v : Fin m → Amb n) (x y : Site R R) :
    pairJet q I v x y = iteratedFDeriv ℝ m (angle id) ((q x : Amb n), (q y : Amb n))
      (fun j => (dirs I v j x, dirs I v j y)) :=
  angle_linear (w := fun z => (q z : Amb n)) contDiff_id (pairMap x y) (spin_ne q x)
    (spin_ne q y) m (dirs I v)

private theorem pairJet_bound (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (R : ℕ) [NeZero R] (q : Config (Site R R) n) (m : ℕ) (I : Fin m → Site R R)
      (v : Fin m → Amb n), m ≤ 9 → (∀ j, ‖v j‖ ≤ 1) → ∀ x y, |pairJet q I v x y| ≤ C := by
  obtain ⟨C, hC, h⟩ := angle_jets (q := id) contDiff_id n
  refine ⟨C, zero_le_one.trans hC, fun R _ q m I v hm hv x y => ?_⟩
  have hx : ‖(q x : Amb n)‖ = 1 := CompactMinimumTools.norm_unitSpin _
  have hy : ‖(q y : Amb n)‖ = 1 := CompactMinimumTools.norm_unitSpin _
  have hj := h ((q x : Amb n), (q y : Amb n)) hx (by rw [hy]; norm_num) hy.le
  rw [pairJet_eq]
  refine abs_apply_le hj hm _ fun j => ?_
  exact max_le ((norm_le_pi_norm (dirs I v j) x).trans (norm_dirs I hv j))
    ((norm_le_pi_norm (dirs I v j) y).trans (norm_dirs I hv j))

private theorem pairJet_support (q : Config (Site R R) n) {m : ℕ} (I : Fin m → Site R R)
    (v : Fin m → Amb n) (x y : Site R R) (h : pairJet q I v x y ≠ 0) (j : Fin m) :
    I j = x ∨ I j = y := by
  by_contra hc
  rw [not_or] at hc
  refine h ?_
  rw [pairJet_eq]
  refine (iteratedFDeriv ℝ m _ _).map_coord_zero j ?_
  exact Prod.ext (Pi.single_eq_of_ne (Ne.symm hc.1) _) (Pi.single_eq_of_ne (Ne.symm hc.2) _)

private theorem pairJet_congr {q q' : Config (Site R R) n} {m : ℕ} (I : Fin m → Site R R)
    (v : Fin m → Amb n) {x y : Site R R} (hx : q x = q' x) (hy : q y = q' y) :
    pairJet q I v x y = pairJet q' I v x y := by
  rw [pairJet_eq, pairJet_eq, hx, hy]

private theorem extension_spinQuadratic (K : Matrix (Site R R) (Site R R) ℝ)
    {w : Site R R → Amb n} (hw : ∀ z, w z ≠ 0) :
    normalizedExtension (spinQuadratic K) w =
      ∑ x, ∑ y, (K x y / 2) * pairTerm x y w := by
  rw [CompactMinimumTools.normalizedExtension_apply _ w hw, spinQuadratic, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  change K x y * inner ℝ (hat (w x)) (hat (w y)) / 2 = K x y / 2 * inner ℝ (hat (w x)) (hat (w y))
  ring

private theorem eventually_ne (q : Config (Site R R) n) :
    ∀ᶠ w : Site R R → Amb n in nhds (fun z => (q z : Amb n)), ∀ z, w z ≠ 0 :=
  Filter.eventually_all.mpr fun z => (continuous_apply z).continuousAt.eventually_ne (spin_ne q z)

private theorem spinQuadratic_smooth (K : Matrix (Site R R) (Site R R) ℝ)
    (q : Config (Site R R) n) (m : ℕ) :
    ContDiffAt ℝ m (normalizedExtension (spinQuadratic K)) (fun z => (q z : Amb n)) ∧
      iteratedFDeriv ℝ m (normalizedExtension (spinQuadratic K)) (fun z => (q z : Amb n)) =
        ∑ x, ∑ y, (K x y / 2) • iteratedFDeriv ℝ m (pairTerm x y) (fun z => (q z : Amb n)) := by
  have hm := natCast_le_smooth m
  have hp (x y : Site R R) : ContDiffAt ℝ m (pairTerm x y) (fun z => (q z : Amb n)) :=
    (pairTerm_contDiffAt x y (spin_ne q)).of_le hm
  have he : normalizedExtension (spinQuadratic K) =ᶠ[nhds fun z => (q z : Amb n)]
      ∑ x, ∑ y, (K x y / 2) • pairTerm x y := by
    filter_upwards [eventually_ne q] with w hw
    simp only [extension_spinQuadratic K hw, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have ht (x y : Site R R) : ContDiffAt ℝ m ((K x y / 2) • pairTerm x y)
      (fun z => (q z : Amb n)) := (hp x y).const_smul (K x y / 2)
  have hs (x : Site R R) : ContDiffAt ℝ m (∑ y, (K x y / 2) • pairTerm x y)
      (fun z => (q z : Amb n)) := by
    rw [Finset.sum_fn]
    exact ContDiffAt.sum fun y _ => ht x y
  constructor
  · refine ContDiffAt.congr_of_eventuallyEq ?_ he
    rw [Finset.sum_fn]
    exact ContDiffAt.sum fun x _ => hs x
  · rw [(he.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_sum_apply
      (f := fun x => ∑ y, (K x y / 2) • pairTerm x y) (u := Finset.univ) fun x _ => hs x]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [iteratedFDeriv_sum_apply (f := fun y => (K x y / 2) • pairTerm x y) (u := Finset.univ)
      fun y _ => ht x y]
    exact Finset.sum_congr rfl fun y _ => iteratedFDeriv_const_smul_apply (hp x y)

private theorem jet_spinQuadratic (K : Matrix (Site R R) (Site R R) ℝ)
    (q : Config (Site R R) n) {m : ℕ} (I : Fin m → Site R R) (v : Fin m → Amb n) :
    jet (spinQuadratic K) q I v = ∑ x, ∑ y, (K x y / 2) * pairJet q I v x y := by
  rw [jet, (spinQuadratic_smooth K q m).2]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  rfl

/-- Jets of the quadratic form of an exponentially decaying matrix. -/
private theorem quadratic_jets (n : ℕ) {csp B : ℝ} (hcsp : 0 < csp) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℕ) [NeZero R] (K : Matrix (Site R R) (Site R R) ℝ),
      (∀ x y, |K x y| ≤ B * Real.exp (-2 * csp * siteDist x y)) →
      ∀ (q : Config (Site R R) n) (m : ℕ) (I : Fin m → Site R R) (v : Fin m → Amb n),
        1 ≤ m → m ≤ 9 → (∀ j, ‖v j‖ ≤ 1) →
        |jet (spinQuadratic K) q I v| ≤ C * Real.exp (-csp * diameter I) ∧
        ∀ (q' : Config (Site R R) n) (j : Fin m) (l : ℕ),
          (∀ x, siteDist x (I j) ≤ l → q x = q' x) →
          |jet (spinQuadratic K) q I v - jet (spinQuadratic K) q' I v| ≤
            C * Real.exp (-csp * l) := by
  obtain ⟨T, hT, hbound⟩ := pairJet_bound n
  let a : ℝ := min csp (1 / 2)
  have ha : 0 < a := lt_min hcsp (by norm_num)
  have ha1 : a < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let S : ℝ := (4 / a) ^ 2
  refine ⟨2 * T * B * S, by positivity, fun R _ K hK q m I v hm1 hm hv => ?_⟩
  have hS (z : Site R R) : ∑ y : Site R R, Real.exp (-csp * siteDist z y) ≤ S := by
    refine (Finset.sum_le_sum fun y _ => ?_).trans
      (CompactBondWeightSum.sum_exp_siteDist_le ha ha1 z)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _))
      (Nat.cast_nonneg _))
  have hsplit (d : ℕ) : Real.exp (-2 * csp * d) =
      Real.exp (-csp * d) * Real.exp (-csp * d) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsym (A : ℝ) (x y : Site R R) :
      A * Real.exp (-csp * siteDist x y) = A * Real.exp (-csp * siteDist y x) := by
    rw [siteDist_comm]
  have hsum (z : Site R R) {A : ℝ} (hA : 0 ≤ A) :
      2 * ∑ y : Site R R, A * Real.exp (-csp * siteDist z y) ≤ 2 * A * S := by
    rw [← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hS z) hA) zero_le_two
  let j₀ : Fin m := ⟨0, hm1⟩
  constructor
  · let A := B * T * Real.exp (-csp * diameter I)
    have hA : 0 ≤ A := by positivity
    have h : |jet (spinQuadratic K) q I v| ≤
        2 * ∑ y, A * Real.exp (-csp * siteDist (I j₀) y) := by
      rw [jet_spinQuadratic]
      refine abs_pair_sum_le (I j₀) _ _ (fun x y h => ?_) (fun x y => ?_)
        (fun x y => by positivity) (hsym A)
      · exact (pairJet_support q I v x y (right_ne_zero_of_mul h) j₀).imp Eq.symm Eq.symm
      by_cases h0 : pairJet q I v x y = 0
      · rw [h0, mul_zero, abs_zero]; positivity
      have hd : diameter I ≤ siteDist x y := by
        refine ciSup_le' fun j => ciSup_le' fun k => ?_
        rcases pairJet_support q I v x y h0 j with e | e <;>
          rcases pairJet_support q I v x y h0 k with e' | e' <;> rw [e, e']
        · simp [siteDist]
        · rw [siteDist_comm]
        · simp [siteDist]
      have he : Real.exp (-csp * siteDist x y) ≤ Real.exp (-csp * diameter I) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by exact_mod_cast hd) (by linarith))
      have hK' : |K x y / 2| ≤ B * (Real.exp (-csp * diameter I) *
          Real.exp (-csp * siteDist x y)) := by
        rw [abs_div, abs_two]
        refine (half_le_self (abs_nonneg _)).trans ((hK x y).trans ?_)
        rw [hsplit]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le) hB
      rw [abs_mul]
      exact (mul_le_mul hK' (hbound R q m I v hm hv x y) (abs_nonneg _)
        (by positivity)).trans_eq (by simp only [A]; ring)
    refine (h.trans (hsum _ hA)).trans_eq ?_
    simp only [A]; ring
  · intro q' i l hq
    let A := B * T * Real.exp (-csp * l)
    have hA : 0 ≤ A := by positivity
    have h : |jet (spinQuadratic K) q I v - jet (spinQuadratic K) q' I v| ≤
        2 * ∑ y, A * Real.exp (-csp * siteDist (I j₀) y) := by
      rw [jet_spinQuadratic, jet_spinQuadratic]
      simp only [← Finset.sum_sub_distrib, ← mul_sub]
      refine abs_pair_sum_le (I j₀) _ _ (fun x y h => ?_) (fun x y => ?_)
        (fun x y => by positivity) (hsym A)
      · have h' := right_ne_zero_of_mul h
        by_cases h0 : pairJet q I v x y = 0
        · exact (pairJet_support q' I v x y (fun h2 => h' (by rw [h0, h2, sub_zero]))
            j₀).imp Eq.symm Eq.symm
        · exact (pairJet_support q I v x y h0 j₀).imp Eq.symm Eq.symm
      by_cases h0 : pairJet q I v x y - pairJet q' I v x y = 0
      · rw [h0, mul_zero, abs_zero]; positivity
      have hi : I i = x ∨ I i = y := by
        by_cases h1 : pairJet q I v x y = 0
        · exact pairJet_support q' I v x y (fun h2 => h0 (by rw [h1, h2, sub_zero])) i
        · exact pairJet_support q I v x y h1 i
      have hd : l ≤ siteDist x y := by
        by_contra hlt
        have hxy : siteDist x (I i) ≤ l ∧ siteDist y (I i) ≤ l := by
          rcases hi with e | e <;> rw [e]
          · rw [siteDist_comm y x]
            exact ⟨by simp [siteDist], by omega⟩
          · exact ⟨by omega, by simp [siteDist]⟩
        exact h0 (sub_eq_zero.mpr (pairJet_congr I v (hq x hxy.1) (hq y hxy.2)))
      have he : Real.exp (-csp * siteDist x y) ≤ Real.exp (-csp * l) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by exact_mod_cast hd) (by linarith))
      have hK' : |K x y / 2| ≤ B * (Real.exp (-csp * l) *
          Real.exp (-csp * siteDist x y)) / 2 := by
        rw [abs_div, abs_two]
        refine div_le_div_of_nonneg_right ((hK x y).trans ?_) zero_le_two
        rw [hsplit]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le) hB
      have hdiff : |pairJet q I v x y - pairJet q' I v x y| ≤ 2 * T := by
        rw [two_mul]
        exact (abs_sub _ _).trans (add_le_add (hbound R q m I v hm hv x y)
          (hbound R q' m I v hm hv x y))
      rw [abs_mul]
      exact (mul_le_mul hK' hdiff (abs_nonneg _) (by positivity)).trans_eq
        (by simp only [A]; ring)
    refine (h.trans (hsum _ hA)).trans_eq ?_
    simp only [A]; ring

/-- The jets of the incoming energy, and their dependence on the far spins, uniformly in
the side of the torus and in the budget. -/
theorem reference_jets (n : ℕ) {csp B : ℝ} (hcsp : 0 < csp) (hB : 0 ≤ B) (M : ℕ → ℝ) {M' : ℝ}
    (hM' : 0 < M') (p : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℕ) [NeZero R] (τ b : ℝ) (U : Config (Site R R) n → ℝ)
      (K : Matrix (Site R R) (Site R R) ℝ), 1 ≤ b → Pred.StepRegular τ csp b M M' p U K →
      (∀ x y, |K x y| ≤ B * Real.exp (-2 * csp * siteDist x y)) →
      ∀ q ∈ chart τ, ∀ (m : ℕ) (I : Fin m → Site R R) (v : Fin m → Amb n),
        1 ≤ m → m ≤ 8 → (∀ j, ‖v j‖ ≤ 1) →
        |jet U q I v| ≤ C * Real.exp (-csp * diameter I) ∧
        ∀ q' ∈ chart τ, ∀ (j : Fin m) (l : ℕ), (∀ x, siteDist x (I j) ≤ l → q x = q' x) →
          |jet U q I v - jet U q' I v| ≤ C * b ^ ⌈p⌉₊ * Real.exp (-csp * l) := by
  obtain ⟨Q, hQ, hquad⟩ := quadratic_jets n hcsp hB
  let Mb : ℝ := ∑ k ∈ Finset.range 9, |M k|
  have hMb : 0 ≤ Mb := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨Mb + Q + (M' + 1), by positivity, fun R _ τ b U K hb hreg hK q hq m I v h1 h8 hv => ?_⟩
  obtain ⟨hsmooth, -, -, hrem⟩ := hreg
  have h9 : m ≤ 9 := by omega
  have hquad' := hquad R K hK q m I v h1 h9 hv
  -- the energy is the remainder plus the quadratic form
  have hsplit (q : Config (Site R R) n) (hq : q ∈ chart τ) :
      jet U q I v = jet (remainder K U) q I v + jet (spinQuadratic K) q I v := by
    have hm := natCast_le_smooth m
    have hopen := CompactLocalCentres.isOpen_ambientChart (n := n) _
      (CompactLocalCentres.isOpen_chart (n := n) (R := R) τ)
    have hmem : (fun z => (q z : Amb n)) ∈ ambientChart (chart τ) := by
      refine ⟨spin_ne q, ?_⟩
      have he : (fun x => unitSpin (q x : Amb n) (spin_ne q x)) = q :=
        funext fun x => CompactLocalCentres.unitSpin_coe _ _
      rw [he]; exact hq
    have hU : ContDiffAt ℝ m (normalizedExtension U) (fun z => (q z : Amb n)) :=
      (hsmooth.contDiffAt (hopen.mem_nhds hmem)).of_le hm
    have hQ := (spinQuadratic_smooth K q m).1
    have he : normalizedExtension (remainder K U) =
        normalizedExtension U - normalizedExtension (spinQuadratic K) := by
      funext w
      by_cases hw : ∀ z, w z ≠ 0
      · rw [Pi.sub_apply, CompactMinimumTools.normalizedExtension_apply _ w hw,
          CompactMinimumTools.normalizedExtension_apply _ w hw,
          CompactMinimumTools.normalizedExtension_apply _ w hw, remainder]
      · classical
        rw [Pi.sub_apply]
        unfold normalizedExtension
        rw [dite_eq_right hw, dite_eq_right hw, dite_eq_right hw, sub_zero]
    have hR : ContDiffAt ℝ m (normalizedExtension (remainder K U)) (fun z => (q z : Amb n)) := by
      rw [he]; exact hU.sub hQ
    have hadd : normalizedExtension U =
        normalizedExtension (remainder K U) + normalizedExtension (spinQuadratic K) := by
      rw [he, sub_add_cancel]
    simp only [jet]
    rw [hadd, iteratedFDeriv_add_apply hR hQ, add_apply]
  have hM : M (max 4 m) ≤ Mb := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun k => |M k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega)))
  have hb1 : 1 ≤ b ^ ⌈p⌉₊ := one_le_pow₀ hb
  have hbp : b ^ p ≤ b ^ ⌈p⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hb (Nat.le_ceil p)
  constructor
  · rw [hsplit q hq]
    refine (abs_add_le _ _).trans ?_
    have h := ((hrem m h1 h8 I v hv q hq).1).trans
      (mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le)
    refine (add_le_add h hquad'.1).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.exp_pos _).le
  · intro q' hq' j l hag
    rw [hsplit q hq, hsplit q' hq', add_sub_add_comm]
    refine (abs_add_le _ _).trans ?_
    have h := (hrem m h1 h8 I v hv q hq).2 q' hq' j l hag
    have hfac : (if m < 8 then M' else b ^ p) ≤ (M' + 1) * b ^ ⌈p⌉₊ := by
      split_ifs
      · exact (le_add_of_nonneg_right zero_le_one).trans
          (le_mul_of_one_le_right (by positivity) hb1)
      · exact hbp.trans (le_mul_of_one_le_left (by positivity) (by linarith))
    have hr : |jet (remainder K U) q I v - jet (remainder K U) q' I v| ≤
        (M' + 1) * b ^ ⌈p⌉₊ * Real.exp (-csp * l) := by
      refine h.trans ?_
      rw [mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le
    have hs : |jet (spinQuadratic K) q I v - jet (spinQuadratic K) q' I v| ≤
        Q * b ^ ⌈p⌉₊ * Real.exp (-csp * l) :=
      (hquad'.2 q' j l hag).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hQ hb1) (Real.exp_pos _).le)
    refine (add_le_add hr hs).trans ?_
    rw [← add_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (Real.exp_pos _).le
    linarith

end SigmaModel.CompactHistoryInput
