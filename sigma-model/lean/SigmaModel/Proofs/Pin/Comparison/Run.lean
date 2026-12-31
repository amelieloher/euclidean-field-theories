module

public import SigmaModel.Proofs.Pin.Comparison.History

/-! Apply the one-site estimates to the pin recursion, L4653–L4659. -/

@[expose] public section

namespace SigmaModel.PinComparisonAux

open MeasureTheory
open scoped ENNReal Matrix

noncomputable section

variable {n L J : ℕ} [NeZero L] {X : TorusChain} {R : PinRun n L} {k : Fin (J + 1)}
  {A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ}

def errorScale (R : PinRun n L) (i : ℕ) : ℝ :=
  spinNoise (R.strength i) * Real.log (R.strength i)

def cutPred (R : PinRun n L) (X : TorusChain) (i : ℕ) :=
  foldKernel (X.per i).lift (X.per (i + 1)).proj
    (liftTruncatedPred (R.lift i).grid (R.lift i).covariance (Real.log (R.lift i).strength))

def fullPred (R : PinRun n L) (X : TorusChain) (i : ℕ) :=
  X.liftPred R.grid (fun l => (R.lift l).covariance) i 1

/-- Data for one step, independent of the initial rotation array. -/
structure RunStep (R : PinRun n L) (X : TorusChain) (i : ℕ) (rate B ρ : ℝ) : Prop where
  strength_eq : (R.lift i).strength = R.strength i
  strength : Real.exp 1 ≤ R.strength i
  ratio : R.strength i / 2 ≤ R.strength (i + 1)
  small : errorScale R i ≤ 1
  vertical : PinTransportMajorized (R.lift i) R.order X i R.transport rate B
  row : ∀ x, ∑ y, |cutPred R X i x y| ≤ B
  tail : ∀ x, ∑ y, |cutPred R X i x y - fullPred R X i x y| ≤ errorScale R i ^ 2
  gradient : ∃ W : EdgeOf (X.Grp i) → EdgeOf (X.Grp (i + 1)) → ℝ,
    (∀ e f, 0 ≤ W e f) ∧ (∀ e, ∑ f, W e f ≤ ρ) ∧
    ∀ h : X.Grp (i + 1) → Planes n, ∀ e,
      ‖(∑ y, fullPred R X i (e.1 + (X.per i).step e.2) y • h y) -
        ∑ y, fullPred R X i e.1 y • h y‖ ≤
          ∑ f, W e f * ‖h (f.1 + (X.per (i + 1)).step f.2) - h f.1‖

/-- The first difference and square constants specified by the finite row proof. -/
def firstCost (B : ℝ) : ℝ := B * (1 + B) + B + 1

def squareCost (B : ℝ) : ℝ := B * (1 + B) * (4 * B + B * (1 + B)) + B + 1

theorem RunStep.error_nonneg {i : ℕ} {rate B ρ : ℝ} (S : RunStep R X i rate B ρ) :
    0 ≤ errorScale R i := by
  have hb := (Real.exp_pos 1).trans_le S.strength
  have hl := (Real.le_log_iff_exp_le hb).mpr S.strength
  unfold errorScale spinNoise
  positivity

private theorem conditional_smooth (Hs : PinInputs.SmoothData (X := X) R k) (i : Fin J)
    (V : Config (X.Grp (i.val + 1)) n) :
    PinSmooth (X.pinConditionalAction R.grid R.strength R.beta i V) := by
  obtain ⟨F,hF,he⟩ := Hs.conditional i
  refine ⟨fun q => F (q, Bg.ambientConfig V), hF.comp (contDiff_id.prodMk contDiff_const), ?_⟩
  exact fun q => he q V

theorem site_rows (Hs : PinInputs.SmoothData (X := X) R k)
    (hA : ∀ a, PinSmooth (fun q => A (X.pinHistory q) a))
    {rate B ρ : ℝ} (i : Fin J) (hi : i.val < k.val) (S : RunStep R X i rate B ρ)
    (x : X.Grp i) :
    SiteRows (field R X k A (i.val + 1))
      (liftSpatialGrad (X.per (i.val + 1)).step (field R X k A (i.val + 1)))
      (mixedField R X k A (i.val + 1)) (field R X k A i x)
      (transportField R X k A i x) (cutPred R X i x) (fullPred R X i x)
      B (errorScale R i) := by
  obtain ⟨W,W₁,W₂,hW,hW₁,hW₂,hm⟩ := S.vertical
  let D := R.lift i
  let h (q : X.LocHistory J n) := R.atLevel X k A (i.val + 1) q
  have ha (q : X.LocHistory J n) : PinAlternating (h q).2 :=
    (PinInputs.atLevel_smooth A Hs hA (i.val + 1)).2.2 (X.pinConfig q)
  have hData (q : X.LocHistory J n) :=
    hm (q i.castSucc) (q i.succ) (X.pinConditionalAction R.grid R.strength R.beta i (q i.succ))
      (h q) (conditional_smooth Hs i (q i.succ)) (ha q) x
  have hb := (Real.exp_pos 1).trans_le S.strength
  have hs : 1 ≤ Real.log (R.strength i) := (Real.le_log_iff_exp_le hb).mpr S.strength
  have hg : 0 ≤ spinNoise D.strength := by unfold spinNoise; positivity
  have hZ (q : X.LocHistory J n) :
      let Z := min (Real.log D.strength)
        (X.liftChordWeight D.grid D.strength D.nextStrength rate i x
          (q i.castSucc) (q i.succ))
      0 ≤ Z ∧ Z ≤ Real.log D.strength := by
    dsimp only
    refine ⟨le_min ?_ ?_, min_le_left _ _⟩
    · rw [S.strength_eq]
      linarith
    · unfold TorusChain.liftChordWeight TorusChain.liftFineChord TorusChain.liftParentChord
      positivity
  have hε (q : X.LocHistory J n) :
      let Z := min (Real.log D.strength)
        (X.liftChordWeight D.grid D.strength D.nextStrength rate i x
          (q i.castSucc) (q i.succ))
      spinNoise D.strength * Z ≤ errorScale R i ∧
        spinNoise D.strength ^ 2 * Z ^ 2 ≤ errorScale R i ^ 2 := by
    dsimp only
    have hh := mul_le_mul_of_nonneg_left (hZ q).2 hg
    have heq : spinNoise D.strength * Real.log D.strength = errorScale R i := by
      unfold errorScale
      rw [S.strength_eq]
    rw [heq] at hh
    refine ⟨hh, ?_⟩
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hg (hZ q).1) hh 2
  refine ⟨S.row x,S.tail x,?_,?_,?_⟩
  · refine ⟨fun y => W x y, fun _ => NNReal.coe_nonneg _, hW x, fun q => ?_⟩
    exact (hData q).1.trans (mul_le_mul_of_nonneg_right (hε q).1
      (Finset.sum_nonneg fun _ _ => by positivity))
  · refine ⟨fun y => W x y,fun z => W₂ x z.1 z.2,fun _ => NNReal.coe_nonneg _,
      fun _ => NNReal.coe_nonneg _,hW x,?_,fun q => ?_⟩
    · simpa only [Fintype.sum_prod_type] using hW₂ x
    · unfold field
      rw [R.atLevel_step X k A i hi q]
      rw [Fintype.sum_prod_type]
      exact (hData q).2.1.trans (add_le_add_left
        (mul_le_mul_of_nonneg_right (hε q).2 (Finset.sum_nonneg fun _ _ => by positivity)) _)
  · refine ⟨fun y => W x y,fun z => W₁ x z,fun _ => NNReal.coe_nonneg _,
      fun _ => NNReal.coe_nonneg _,hW x,hW₁ x,fun q => ?_⟩
    exact (hData q).2.2.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (hε q).2 (Finset.sum_nonneg fun _ _ => by positivity)) _)

private theorem site_moments (Hs : PinInputs.SmoothData (X := X) R k)
    (hA : ∀ a, PinSmooth (fun q => A (X.pinHistory q) a)) (p B : ℝ)
    (i : Fin J) (hi : i.val < k.val)
    (hm : pinSup (R.law X J) p (mixedField R X k A (i.val + 1)) ≤
      ENNReal.ofReal B * ENNReal.ofReal (errorScale R i) ^ 2 * peak R X k A p (i.val + 1))
    (x : X.Grp i) :
    SiteMoments (R.law X J) p (field R X k A (i.val + 1))
      (liftSpatialGrad (X.per (i.val + 1)).step (field R X k A (i.val + 1)))
      (mixedField R X k A (i.val + 1)) (field R X k A i x)
      (transportField R X k A i x) B (errorScale R i) (peak R X k A p (i.val + 1))
      (pinSup (R.law X J) p
        (liftSpatialGrad (X.per (i.val + 1)).step (field R X k A (i.val + 1)))) := by
  refine ⟨(field_continuous Hs hA i x).aestronglyMeasurable,
    (transport_continuous Hs hA i hi x).aestronglyMeasurable,
    fun y => (field_continuous Hs hA _ y).aestronglyMeasurable,
    fun e => ((field_continuous Hs hA _ _).sub
      (field_continuous Hs hA _ e.1)).aestronglyMeasurable,
    fun e => (mixed_continuous Hs hA _ e).aestronglyMeasurable,
    fun y => field_le_peak p _ (by omega) y,
    fun e => entry_le_sup _ e, fun e => (entry_le_sup _ e).trans hm⟩

omit [NeZero L] in
theorem gradient_error (p : ℝ) (hp : 1 ≤ p) (i : ℕ)
    (f : X.Grp i → X.LocHistory J n → Planes n) :
    pinSup (R.law X J) p (liftSpatialGrad (X.per i).step f) ≤
      2 * pinSup (R.law X J) p f := by
  unfold pinSup
  apply Finset.sup_le
  intro e _
  change eLpNorm (fun q => f (e.1 + (X.per i).step e.2) q - f e.1 q)
    (ENNReal.ofReal p) (R.law X J) ≤ _
  rw [two_mul]
  exact (eLpNorm_sub_le (ENNReal.one_le_ofReal.mpr hp)).trans
    (add_le_add (entry_le_sup f _) (entry_le_sup f _))

private theorem pred_gradient (Hs : PinInputs.SmoothData (X := X) R k)
    (hA : ∀ a, PinSmooth (fun q => A (X.pinHistory q) a))
    (p : ℝ) (hp : 1 ≤ p) {i : ℕ} {rate B ρ : ℝ} (S : RunStep R X i rate B ρ) :
    pinSup (R.law X J) p (liftSpatialGrad (X.per i).step
      (fun x q => ∑ y, fullPred R X i x y • field R X k A (i + 1) y q)) ≤
      ENNReal.ofReal ρ * pinSup (R.law X J) p
        (liftSpatialGrad (X.per (i + 1)).step (field R X k A (i + 1))) := by
  obtain ⟨W,hw,hws,hW⟩ := S.gradient
  unfold pinSup
  apply Finset.sup_le
  intro e _
  let f := field R X k A (i + 1)
  let g := liftSpatialGrad (X.per (i + 1)).step f
  let pF (x : X.Grp i) (q : X.LocHistory J n) := ∑ y, fullPred R X i x y • f y q
  have hc (x : X.Grp i) : Continuous (pF x) :=
    continuous_finsetSum _ fun y _ => by
      exact (continuous_const_smul (fullPred R X i x y)).comp
        (field_continuous Hs hA (i + 1) y)
  exact row_moment hp ((hc (e.1 + (X.per i).step e.2)).sub (hc e.1)).aestronglyMeasurable
    (h := g) (fun z => ((field_continuous Hs hA _ _).sub
      (field_continuous Hs hA _ z.1)).aestronglyMeasurable) (hw e) (hws e)
    (fun z => entry_le_sup g z) (fun q => hW (fun y => f y q) e)

/-- The full square-step inequalities, on a single regular history. -/
theorem run_comparison (Hs : PinInputs.SmoothData (X := X) R k)
    (hA : ∀ a, PinSmooth (fun q => A (X.pinHistory q) a))
    (p Cp B rate ρ Cmix : ℝ) (hp : 2 ≤ p) (hCm : 0 ≤ Cmix) (hB : 2 * Cmix ≤ B)
    (hfirst : 2 * firstCost B ≤ Cp) (hsquare : squareCost B ≤ Cp)
    (hρ : ρ ≤ 1 - Cp⁻¹)
    (hsteps : ∀ i : Fin J, i.val < k.val → RunStep R X i.val rate B ρ)
    (hmix : ∀ j : Fin J, j.val < k.val →
      ENNReal.ofReal (R.strength j) * pinSup (R.law X J) p (mixedField R X k A j.val) ≤
        ENNReal.ofReal Cmix * peak R X k A p (j.val + 1)) :
    PinSquareStepAt R X (fun i => (R.lift i).covariance) k A p Cp (1 - Cp⁻¹)
      (errorScale R) := by
  intro i hi
  let μ := R.law X J
  let S := hsteps i hi
  let H := peak R X k A p (i.val + 1)
  let D := pinSup μ p (liftSpatialGrad (X.per (i.val + 1)).step
    (field R X k A (i.val + 1)))
  let P := fullPred R X i
  let f := field R X k A (i.val + 1)
  let a := field R X k A i
  let ε := errorScale R i
  let pred (x : X.Grp i) (q : X.LocHistory J n) := ∑ y, P x y • f y q
  let e (x : X.Grp i) (q : X.LocHistory J n) := a x q - pred x q
  let e₂ (x : X.Grp i) (q : X.LocHistory J n) := ‖a x q‖ ^ 2 - ∑ y, P x y * ‖f y q‖ ^ 2
  have hε : 0 ≤ ε := S.error_nonneg
  have hB₀ : 0 ≤ B := by linarith
  have hfc : 0 ≤ firstCost B := by unfold firstCost; positivity
  have hsc : 0 ≤ squareCost B := by unfold squareCost; positivity
  have hmix' := next_mixed_bound p Cmix B hCm hB i hi S.strength S.ratio hmix
  have hrows x := site_rows Hs hA i hi S x
  have hm x := site_moments Hs hA p B i hi hmix' x
  have hfirst' : pinSup μ p e ≤ ENNReal.ofReal (firstCost B) * ENNReal.ofReal ε * H := by
    unfold pinSup
    apply Finset.sup_le
    intro x _
    have h := first_difference hp hε S.small (hrows x) (hm x)
    simpa only [firstCost, ENNReal.ofReal_add (by positivity : 0 ≤ B * (1 + B) + B)
      (by positivity : 0 ≤ (1 : ℝ)), ENNReal.ofReal_add (by positivity : 0 ≤ B * (1 + B)) hB₀,
      ENNReal.ofReal_mul hB₀, ENNReal.ofReal_add zero_le_one hB₀,
      ENNReal.ofReal_one] using h
  have hsquare' : pinSup μ (p / 2) e₂ ≤ ENNReal.ofReal (squareCost B) *
      (D ^ 2 + (ENNReal.ofReal ε * H) ^ 2) := by
    unfold pinSup
    apply Finset.sup_le
    intro x _
    have h := square_difference hp hε S.small (hrows x) (hm x)
    dsimp only at h
    have he : ENNReal.ofReal (squareCost B) =
        ENNReal.ofReal B * (1 + ENNReal.ofReal B) *
          (4 * ENNReal.ofReal B + ENNReal.ofReal B * (1 + ENNReal.ofReal B)) +
          ENNReal.ofReal B + 1 := by
      unfold squareCost
      rw [ENNReal.ofReal_add (by positivity) zero_le_one,
        ENNReal.ofReal_add (by positivity) hB₀, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add zero_le_one hB₀, ENNReal.ofReal_one]
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    rwa [he]
  have hgrad : pinSup μ p (liftSpatialGrad (X.per i.val).step a) ≤
      ENNReal.ofReal ρ * D + 2 * pinSup μ p e := by
    have he : liftSpatialGrad (X.per i.val).step a =
        fun x q => liftSpatialGrad (X.per i.val).step pred x q +
          liftSpatialGrad (X.per i.val).step e x q := by
      funext x q
      simp only [liftSpatialGrad, e]
      abel
    rw [he]
    refine (pinSup_add_le μ p (by linarith) _ _).trans
      (add_le_add (pred_gradient Hs hA p (by linarith) S) (gradient_error p (by linarith) i e))
  change pinSup μ p e ≤ ENNReal.ofReal (Cp * ε) * H ∧
    pinSup μ p (liftSpatialGrad (X.per i.val).step a) ≤
      ENNReal.ofReal (1 - Cp⁻¹) * D + ENNReal.ofReal (Cp * ε) * H ∧
    pinSup μ (p / 2) e₂ ≤ ENNReal.ofReal Cp * (D ^ 2 + (ENNReal.ofReal ε * H) ^ 2)
  have hCp : 0 ≤ Cp := by linarith
  have hbudget : 2 * ENNReal.ofReal (firstCost B) ≤ ENNReal.ofReal Cp := by
    calc
      _ = ENNReal.ofReal (2 * firstCost B) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      _ ≤ _ := ENNReal.ofReal_le_ofReal hfirst
  rw [ENNReal.ofReal_mul hCp]
  refine ⟨hfirst'.trans ?_, hgrad.trans ?_, hsquare'.trans ?_⟩
  · exact mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _) _
  · refine add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal hρ) _) ?_
    calc
      _ ≤ 2 * (ENNReal.ofReal (firstCost B) * ENNReal.ofReal ε * H) :=
        mul_le_mul_right hfirst' _
      _ = (2 * ENNReal.ofReal (firstCost B)) * ENNReal.ofReal ε * H := by ring
      _ ≤ _ := by gcongr
  · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hsquare) _

end

end SigmaModel.PinComparisonAux
