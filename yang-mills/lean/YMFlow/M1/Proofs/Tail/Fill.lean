module

public import YMFlow.M1.Statements.Large
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Defs.Lemmas
public import Mathlib.Probability.Independence.Integration
import YMFlow.Lib.Misc.Misc02
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc08

/-!
# The variables attached to a set of points, given `U_0` (helper of Tail, Step 2)

`fill S U j y` keeps the noise variables of `y` attached to points of `S`, sets the others to fixed
values and the field `U_0` to `U`. It is measurable for the σ-algebra `sigIn S j` of the coordinates
attached to `S`, and it agrees with `y` on the variables attached to `S` when `U_0(y) = U`. Hence, under
`chainFrom j U`, functions of the variables attached to pairwise disjoint sets are independent
(`lintegral_prod_chainFrom`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace YMFlow.M1.Tail

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} (F : Flow K)

/-- The point of `Λ_0` to which a coordinate is attached (`none` for `U_0`). -/
def attIdx {j : ℕ} : F.ChainIdx j → Option (Pt (Torus (F.side 0)))
  | none => none
  | some ⟨i, Sum.inl e⟩ => some (F.attachPt (i.1 + 1) e.1)
  | some ⟨i, Sum.inr z⟩ => some (F.attachPt (i.1 + 1) z.base)

/-- The coordinates attached to points of `S`. -/
def idxIn (S : Set (Pt (Torus (F.side 0)))) (j : ℕ) : Set (F.ChainIdx j) :=
  {k | ∃ z ∈ S, attIdx F k = some z}

/-- The σ-algebra of the coordinates attached to `S`. -/
abbrev sigIn (S : Set (Pt (Torus (F.side 0)))) (j : ℕ) : MeasurableSpace (F.chainSpace j) :=
  ⨆ k ∈ idxIn F S j, MeasurableSpace.comap (F.chainCoord j k) inferInstance

open Classical in
/-- Keep the variables attached to `S`, set the others to `1` or `0`, and `U_0` to `U`. -/
def fill (S : Set (Pt (Torus (F.side 0)))) (U : Field (Torus (F.side 0)) (SU N)) :
    (j : ℕ) → F.chainSpace j → F.chainSpace j
  | 0, _ => U
  | j + 1, y => (fill S U j y.1,
      (fun e => if F.attachPt (j + 1) e.1 ∈ S then y.2.1 e else 1,
       fun z => if F.attachPt (j + 1) z.base ∈ S then y.2.2 z else 0))

theorem idxIn_disjoint {S S' : Set (Pt (Torus (F.side 0)))} (h : Disjoint S S') (j : ℕ) :
    Disjoint (idxIn F S j) (idxIn F S' j) := by
  rw [Set.disjoint_left]
  rintro k ⟨z, hz, hk⟩ ⟨z', hz', hk'⟩
  rw [hk] at hk'
  cases hk'
  exact Set.disjoint_left.mp h hz hz'

theorem chainAgree_fill (S : Set (Pt (Torus (F.side 0)))) (U : Field (Torus (F.side 0)) (SU N)) :
    ∀ (j : ℕ) (y : F.chainSpace j), F.chainBase j y = U → F.chainAgree S j y (fill F S U j y)
  | 0, y, hy => fun e _ => by rw [← hy]; rfl
  | j + 1, y, hy =>
      ⟨chainAgree_fill S U j y.1 hy, fun e he => by simp [fill, he],
        fun z hz => by simp [fill, hz]⟩

theorem comap_fst_le (S : Set (Pt (Torus (F.side 0)))) (j : ℕ) :
    (sigIn F S j).comap Prod.fst ≤ sigIn F S (j + 1) := by
  unfold sigIn
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun k => ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun hk => ?_
  rw [MeasurableSpace.comap_comp]
  obtain ⟨z, hz, hkz⟩ := hk
  rcases k with _ | ⟨i, c | c⟩
  · simp [attIdx] at hkz
  · have e : F.chainCoord j (some ⟨i, Sum.inl c⟩) ∘ Prod.fst =
        F.chainCoord (j + 1) (some ⟨i.castSucc, Sum.inl c⟩) := by
      funext x; simp [Flow.chainCoord, Flow.levelVars]
    rw [e]
    exact le_iSup₂ (f := fun k (_ : k ∈ idxIn F S (j + 1)) =>
      MeasurableSpace.comap (F.chainCoord (j + 1) k) inferInstance)
      (some ⟨i.castSucc, Sum.inl c⟩) ⟨z, hz, hkz⟩
  · have e : F.chainCoord j (some ⟨i, Sum.inr c⟩) ∘ Prod.fst =
        F.chainCoord (j + 1) (some ⟨i.castSucc, Sum.inr c⟩) := by
      funext x; simp [Flow.chainCoord, Flow.levelVars]
    rw [e]
    exact le_iSup₂ (f := fun k (_ : k ∈ idxIn F S (j + 1)) =>
      MeasurableSpace.comap (F.chainCoord (j + 1) k) inferInstance)
      (some ⟨i.castSucc, Sum.inr c⟩) ⟨z, hz, hkz⟩

open Classical in
theorem measurable_fill (S : Set (Pt (Torus (F.side 0)))) (U : Field (Torus (F.side 0)) (SU N)) :
    ∀ j : ℕ, Measurable[sigIn F S j] (fill F S U j)
  | 0 => measurable_const
  | j + 1 => by
      have h1 : Measurable[sigIn F S (j + 1), sigIn F S j] (Prod.fst :
          F.chainSpace (j + 1) → F.chainSpace j) :=
        measurable_iff_comap_le.mpr (comap_fst_le F S j)
      have hA := (measurable_fill S U j).comp h1
      have hB : Measurable[sigIn F S (j + 1)] fun y : F.chainSpace (j + 1) =>
          fun e : Link (Torus (F.side (j + 1))) =>
            if F.attachPt (j + 1) e.1 ∈ S then y.2.1 e else (1 : SU N) := by
        refine Lib.Misc.meas_pi_of _ _ fun e => ?_
        by_cases he : F.attachPt (j + 1) e.1 ∈ S
        · simp only [he, if_true]
          have : (fun y : F.chainSpace (j + 1) => y.2.1 e) =
              F.chainCoord (j + 1) (some ⟨Fin.last j, Sum.inl e⟩) := by
            funext y; simp [Flow.chainCoord, Flow.levelVars]
          rw [this]
          exact (comap_measurable _).mono (le_iSup₂ (f := fun k (_ : k ∈ idxIn F S (j + 1)) =>
            MeasurableSpace.comap (F.chainCoord (j + 1) k) inferInstance) _ ⟨_, he, rfl⟩) le_rfl
        · simp only [he, if_false]; exact measurable_const
      have hC : Measurable[sigIn F S (j + 1)] fun y : F.chainSpace (j + 1) =>
          fun z : Site (F.side (j + 1)) =>
            if F.attachPt (j + 1) z.base ∈ S then y.2.2 z else (0 : unitInterval) := by
        refine Lib.Misc.meas_pi_of _ _ fun z => ?_
        by_cases hz : F.attachPt (j + 1) z.base ∈ S
        · simp only [hz, if_true]
          have : (fun y : F.chainSpace (j + 1) => y.2.2 z) =
              F.chainCoord (j + 1) (some ⟨Fin.last j, Sum.inr z⟩) := by
            funext y; simp [Flow.chainCoord, Flow.levelVars]
          rw [this]
          exact (comap_measurable _).mono (le_iSup₂ (f := fun k (_ : k ∈ idxIn F S (j + 1)) =>
            MeasurableSpace.comap (F.chainCoord (j + 1) k) inferInstance) _ ⟨_, hz, rfl⟩) le_rfl
        · simp only [hz, if_false]; exact measurable_const
      exact hA.prodMk (hB.prodMk hC)

/-- Given `U_0 = U`, functions of the variables attached to pairwise disjoint sets are independent. -/
theorem lintegral_prod_chainFrom (j : ℕ) (U : Field (Torus (F.side 0)) (SU N))
    [IsProbabilityMeasure (F.chainFrom j U)]
    (hind : _root_.YMFlow.Joint.Indep F j (F.chainFrom j U) (Measure.dirac U)) {ι : Type*}
    (S : ι → Set (Pt (Torus (F.side 0)))) (Φ : ι → F.chainSpace j → ℝ≥0∞)
    (hΦm : ∀ x, Measurable (Φ x))
    (hΦ : ∀ x y y', F.chainAgree (S x) j y y' → Φ x y = Φ x y') (s : Finset ι)
    (hS : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (S a) (S b)) :
    ∫⁻ y, ∏ x ∈ s, Φ x y ∂(F.chainFrom j U) = ∏ x ∈ s, ∫⁻ y, Φ x y ∂(F.chainFrom j U) := by
  set P := F.chainFrom j U with hP
  have hae : ∀ᵐ y ∂P, F.chainBase j y = U := by
    have h1 := hind.2.1
    have h2 : ∀ᵐ v ∂(P.map (F.chainCoord j none)), v = U := by
      rw [h1]
      exact (ae_dirac_iff (measurableSet_eq_fun measurable_id measurable_const)).mpr rfl
    exact ae_of_ae_map (Lib.Misc.measurable_chainCoord F j none).aemeasurable h2
  have hfill : ∀ x, ∀ᵐ y ∂P, Φ x y = Φ x (fill F (S x) U j y) := fun x => by
    filter_upwards [hae] with y hy using hΦ x _ _ (chainAgree_fill F (S x) U j y hy)
  have hiI : iIndep (fun k => MeasurableSpace.comap (F.chainCoord j k) inferInstance) P :=
    (iIndepFun_iff_iIndep _ _ _).mp hind.1
  calc ∫⁻ y, ∏ x ∈ s, Φ x y ∂P = ∫⁻ y, ∏ x ∈ s, Φ x (fill F (S x) U j y) ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with y hy
        exact Finset.prod_congr rfl fun x _ => hΦ x _ _ (chainAgree_fill F (S x) U j y hy)
    _ = ∏ x ∈ s, ∫⁻ y, Φ x (fill F (S x) U j y) ∂P :=
        Lib.Misc.lintegral_prod_iSup (fun k => (Lib.Misc.measurable_chainCoord F j k).comap_le) hiI
          (fun x => idxIn F (S x) j) (fun x y => Φ x (fill F (S x) U j y))
          (fun x => (hΦm x).comp (measurable_fill F (S x) U j)) s
          (fun a ha b hb hab => idxIn_disjoint F (hS a ha b hb hab) j)
    _ = ∏ x ∈ s, ∫⁻ y, Φ x y ∂P :=
        Finset.prod_congr rfl fun x _ => lintegral_congr_ae ((hfill x).mono fun y hy => hy.symm)

end YMFlow.M1.Tail
