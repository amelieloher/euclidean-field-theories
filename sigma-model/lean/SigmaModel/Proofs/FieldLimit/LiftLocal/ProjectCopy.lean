module

public import SigmaModel.Proofs.FieldLimit.LiftLocal.Prefix
public import SigmaModel.Proofs.FieldLimit.LiftLocal.Geometry

/-! FieldLiftLocal, L8004–L8012: the Point copy bound in absolute label coordinates. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldLiftLocalAux

open FormCalc CostLiftOne

variable {n J : ℕ} {T : ℕ → ℕ} [∀ i, NeZero (T i)]

local notation "X" => rectChain T T
local notation "Hist" => TorusChain.LocHistory (rectChain T T) J n

/-- Transfer the point-copy bound from its depth-indexed coordinates to the
absolute-level coordinates of the lift telescope. -/
theorem projected_copy_bound {L : ℕ} (g : ℕ → StepGrid)
    (b : ℕ → ℝ) (β p q C : ℝ) (i j : ℕ) (a : Site (T 0) (T 0))
    (hpoint : ∀ (F : Hist → LiftLabel ((X).Grp (0+i)) n → ℝ),
      (X).IsLocFuture i F →
      (∀ d, MemLp (fun h => F h d) (ENNReal.ofReal q) ((X).locHistoryLaw g b β J)) →
      (∀ d h, F h d ≠ 0 → (X).liftResamplingSites g i {d.1} ⊆
        square (a+(((10*L^i : ℕ) : ZMod (T 0)), ((10*L^i : ℕ) : ZMod (T 0))))
          (L^j-2*(10*L^i))) →
      eLpNorm (pointProjectionNorm β (square a (L^j))
        (fun η I => (X).liftHat g b (fun h => costOneAction ((X).liftCopy g 0 i) (F h)
          (h 0) I) η)) (ENNReal.ofReal p) (torusLaw β (T 0) (T 0) n) ≤
        ENNReal.ofReal (C * Bg.MixedNorm.squareNorm ((X).locHistoryLaw g b β J) q
          (fun d h => F h d)))
    (F : LiftLabel ((X).Grp i) n → Hist → ℝ)
    (hf : ∀ d, (X).IsLocFuture i (F d))
    (hm : ∀ d, MemLp (F d) (ENNReal.ofReal q) ((X).locHistoryLaw g b β J))
    (hs : ∀ h d y, F d h ≠ 0 →
      cast (congrArg (X).Grp (Nat.zero_add i)) ((X).liftAncestor g 0 i y) = d.1 →
      y ∈ square (a+(((10*L^i : ℕ) : ZMod (T 0)), ((10*L^i : ℕ) : ZMod (T 0))))
        (L^j-2*(10*L^i))) :
    eLpNorm (pointProjectionNorm β (square a (L^j)) (copyHat g b i F))
      (ENNReal.ofReal p) (torusLaw β (T 0) (T 0) n) ≤
      ENNReal.ofReal (C * Bg.MixedNorm.squareNorm ((X).locHistoryLaw g b β J) q F) := by
  let e : LiftLabel ((X).Grp (0+i)) n ≃ LiftLabel ((X).Grp i) n :=
    Equiv.prodCongr (Equiv.cast (congrArg (X).Grp (Nat.zero_add i))) (Equiv.refl _)
  let F' : Hist → LiftLabel ((X).Grp (0+i)) n → ℝ := fun h d => F (e d) h
  have hf' : (X).IsLocFuture i F' := by
    refine ⟨Measurable.of_eval fun d => (hf (e d)).1, ?_⟩
    intro h h' he
    funext d
    exact (hf (e d)).2 he
  have hs' : ∀ d h, F' h d ≠ 0 → (X).liftResamplingSites g i {d.1} ⊆
      square (a+(((10*L^i : ℕ) : ZMod (T 0)), ((10*L^i : ℕ) : ZMod (T 0))))
        (L^j-2*(10*L^i)) := by
    intro d h hd y hy
    apply hs h (e d) y hd
    have hy' : (X).liftAncestor g 0 i y = d.1 := by
      simpa [TorusChain.liftResamplingSites] using hy
    rw [hy']
    rfl
  have h := hpoint F' hf' (fun d => hm (e d)) hs'
  rw [show (fun d h => F' h d) = fun d h => F (e d) h from rfl,
    squareNorm_equiv _ q e F] at h
  rw [copyHat_eq]
  exact h

/-- Continuous arrays have continuous copied microscopic generator components. -/
theorem copyForm_continuous (g : ℕ → StepGrid) (i : ℕ)
    (F : LiftLabel ((X).Grp i) n → Hist → ℝ) (hF : ∀ d, Continuous (F d))
    (I : Idx (Site (T 0) (T 0)) n 1) :
    Continuous (fun h => copyForm g i F h I) := by
  unfold copyForm
  exact pinOne_continuous _ (fun d => hF _) I

/-- A continuous microscopic history test has a bounded, measurable forward hat. -/
theorem hat_bounded (hn : 2 ≤ n) (g : ℕ → StepGrid) (b Ag : ℕ → ℝ) (β : ℝ)
    (hr : ∀ j < J, (g j).IsRegular Ag ∧ 0 < b j) (f : Hist → ℝ)
    (hf : Continuous f) :
    Measurable ((X).liftHat g b f) ∧ ∃ C : ℝ, ∀ q, ‖(X).liftHat g b f q‖ ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨hm,hb⟩ := forwardMean_bounded g b Ag β hn hr f hf.measurable
    C (fun q => hC q trivial)
  exact ⟨hm, C, hb⟩

/-- Forward hats of continuous one-form coordinates have square-integrable
restrictions on every conditional box. -/
theorem hat_box_class (hn : 2 ≤ n) (g : ℕ → StepGrid) (b Ag : ℕ → ℝ) (β : ℝ)
    (hr : ∀ j < J, (g j).IsRegular Ag ∧ 0 < b j)
    (f : Idx (Site (T 0) (T 0)) n 1 → Hist → ℝ)
    (hf : ∀ I, Continuous (f I)) (Q : Finset (Site (T 0) (T 0))) :
    let U := fun q I => (X).liftHat g b (f I) q
    Measurable U ∧ ∀ η, MemLp (fun q => arr (boxArr Q U η q)) 2 (condLaw β Q η) := by
  intro U
  have h I := hat_bounded hn g b Ag β hr (f I) (hf I)
  refine ⟨Measurable.of_eval fun I => (h I).1, ?_⟩
  intro η
  let : IsProbabilityMeasure (condLaw β Q η) := isProbabilityMeasure_condLaw (by omega) β Q η
  apply MemLp.of_eval_piLp
  intro I
  let a : Idx (Site (T 0) (T 0)) n 1 := fun k => ((I k).1.val,(I k).2)
  obtain ⟨C,hC⟩ := (h a).2
  have hm : MemLp (fun q => (X).liftHat g b (f a) (glue Q q η)) 2 (condLaw β Q η) :=
    MemLp.of_bound ((h a).1.comp (continuous_glue Q η).measurable).aestronglyMeasurable
      C (.of_forall fun q => hC (glue Q q η))
  simpa [arr,boxArr,U,a] using hm

/-- Copying commutes with subtraction of continuous terminal fields. -/
theorem copyHat_sub (hn : 2 ≤ n) (g : ℕ → StepGrid) (b Ag : ℕ → ℝ)
    (hr : ∀ j < J, (g j).IsRegular Ag ∧ 0 < b j) (i : ℕ)
    (F G : LiftLabel ((X).Grp i) n → Hist → ℝ)
    (hF : ∀ d, Continuous (F d)) (hG : ∀ d, Continuous (G d)) :
    copyHat g b i F - copyHat g b i G = copyHat g b i (fun d h => F d h - G d h) := by
  funext q I
  let ν := (X).liftFutureLaw (J := J) g b q
  let : IsProbabilityMeasure ν := Tools.liftFutureLaw_probability X g b Ag hn hr q
  have hcase : Continuous (fun V => (Fin.cases q V : Hist)) := by
    apply continuous_pi
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact continuous_const
    · exact continuous_apply i
  have hInt H (hH : ∀ d, Continuous (H d)) :
      Integrable (fun V => copyForm g i H (Fin.cases q V) I) ν :=
    ((copyForm_continuous g i H hH I).comp hcase).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he h : copyForm g i (fun d h => F d h - G d h) h I =
      copyForm g i F h I - copyForm g i G h I := by
    simp only [copyForm,pinOne,oneArr,liftGenerator,readCopy,sub_smul,
      Finset.sum_sub_distrib, sum_apply, smul_apply, PiLp.sub_apply]
  change (∫ V, copyForm g i F (Fin.cases q V) I ∂ν) -
    (∫ V, copyForm g i G (Fin.cases q V) I ∂ν) =
      ∫ V, copyForm g i (fun d h => F d h - G d h) (Fin.cases q V) I ∂ν
  simp_rw [he]
  exact (integral_sub (hInt F hF) (hInt G hG)).symm

end SigmaModel.FieldLiftLocalAux
