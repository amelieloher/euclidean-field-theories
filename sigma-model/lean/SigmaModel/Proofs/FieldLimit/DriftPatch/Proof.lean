module

public import SigmaModel.Proofs.FieldLimit.DriftPatch.Comparison
public import SigmaModel.Proofs.FieldLimit.DriftPatch.PlaneDual
public import SigmaModel.Proofs.FieldLimit.DriftPatch.Cylinder
public import SigmaModel.Proofs.FieldLimit.Coupling.Range
public import SigmaModel.Proofs.Point.Predict.DualPatch
public import SigmaModel.Proofs.Mob.Radial.TorusTranslation

/-! # FieldDriftPatch (L7906–L7911, L7971–L7975, L8077–L8082). -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.FieldDriftPatchAux

open Bg PointLimit SpinSmoothing FieldCouplingProof

noncomputable section

private theorem shifted_square_image (R s : ℕ) (a : Site 0 0) (b : Site R R) :
    (square a s).image (fun x => b + toTorus R x) =
      square (b + toTorus R a) s := by
  rw [show (square a s).image (fun x => b + toTorus R x) =
    ((square a s).image (toTorus R)).image (fun x => b + x) by
      rw [Finset.image_image]; rfl]
  rw [square_image]
  unfold square
  rw [Finset.image_image]
  apply Finset.image_congr
  intro x _
  simp [Function.comp_apply, add_assoc]

/-- The common real test on the enlarged square gives the conditional norm
in any embedding of the field, with the full torus generator. -/
theorem common_read {n R s : ℕ} [NeZero R] (hR : s + 2 ≤ R)
    (β r : ℝ) (hβ : 0 < β) (hr : 0 < r) (a : Site 0 0) (b : Site R R)
    (Y : (E2 → ℝ) → (square a s → Amb n) → Amb n)
    (hY : ∀ f, ContDiff ℝ (⊤ : ℕ∞) (Y f)) (f : E2 → ℝ)
    (F : Config (square (a - (1, 1)) (s + 2)) n → ℝ)
    (hF : ∀ η : Config (Site 0 0) n,
      ENNReal.ofReal (F ((square (a - (1, 1)) (s + 2)).restrict η)) =
        pointDual β r (square a s) (planeSource β r (square a s) Y f) η ∧
      0 ≤ F ((square (a - (1, 1)) (s + 2)).restrict η))
    (Ytor : (E2 → ℝ) → (Site R R → Amb n) → Amb n)
    (hYtor : ∀ e : square a s ↪ Site R R, (∀ x : square a s, e x = b + toTorus R x) →
      (fun f v => Y f (patchRestriction e v)) = Ytor)
    (q : Config (Site R R) n) :
    ENNReal.ofReal (F (fun x => q (b + toTorus R x))) =
      pointDual β r (square (b + toTorus R a) s)
        (fieldDriftSource β r (torusPotential β R n) Ytor f) q ∧
      0 ≤ F (fun x => q (b + toTorus R x)) := by
  let Q := square a s
  let g := fun x => b + toTorus R x
  have hinj : Set.InjOn g ((Q : Set (Site 0 0)) ∪ exteriorNeighbours Q) := by
    intro x hx y hy he
    apply square_proj_inj (a - (1, 1)) hR (square_collar a s hx) (square_collar a s hy)
    exact add_left_cancel he
  let e : Q ↪ Site R R := ⟨fun x => g x, fun x y h =>
    Subtype.ext (hinj (Or.inl x.2) (Or.inl y.2) h)⟩
  have he (x : Q) : e x = g x := rfl
  have hp (x : Site 0 0) (i : Fin 2) : g (x + step 0 0 i) = g x + step R R i := by
    simp [g, toTorus_add, toTorus_step, add_assoc]
  have hm (x : Site 0 0) (i : Fin 2) : g (x - step 0 0 i) = g x - step R R i := by
    simp [g, toTorus_sub, toTorus_step, add_sub_assoc]
  have h := planeDual_transport β r hβ hr Q g hinj hp hm Y hY f e he q
  rw [hYtor e he, shifted_square_image] at h
  exact ⟨(hF (fun x => q (g x))).1.trans h.symm, (hF (fun x => q (g x))).2⟩

end

end SigmaModel.FieldDriftPatchAux

namespace SigmaModel

open FieldDriftPatchAux FieldCouplingProof PointLimit SpinSmoothing

theorem FieldDriftPatch.proof_of (hD : FieldDyadicDrift.Stmt) : FieldDriftPatch.Stmt := by
  intro n hn
  obtain ⟨L₀, hL₀, hd⟩ := dyadic_supplied hD n hn
  refine ⟨L₀, hL₀, ?_⟩
  intro L _ hL hdy a ha
  have hL4 : 4 ≤ L := hL₀.trans hL
  obtain ⟨β₀, c₀, hβ₀, hc₀, hd⟩ := hd L hL hdy a ha
  refine ⟨β₀, c₀, hβ₀, hc₀, ?_⟩
  intro c hc ρ ζ h hρ hζ hh
  obtain ⟨C, M, hC, hM, hd⟩ := hd c hc ρ ζ h hρ hζ hh
  obtain ⟨M', hM', hg⟩ := field_range_geometry n L hn hL4 FieldScale.proof
    c 2 (hc₀.trans_le hc) (by norm_num) ρ hρ
  refine ⟨C, max M M', hC, hM.trans (le_max_left _ _), ?_⟩
  intro β R _ r B hrange S hS k m T μ Y f hf hjet
  have hβ : 0 < β := hβ₀.trans_le hrange.1
  have hr : 0 < r := zero_lt_one.trans_le
    (hM.trans ((le_max_left _ _).trans hrange.2.2.2.1))
  obtain ⟨S', hS', hm, hsmooth⟩ := hg β r B
    ((le_max_right _ _).trans hrange.2.2.2.1)
    ((le_max_right _ _).trans hrange.2.2.2.2.1) hrange.2.2.2.2.2
  have hDir := FieldValueProof.mobDirection_prefix (n := n) (L := L) ρ c k
    (fun i hi => isRemaining_unique hn (hS' i hi) (hS i hi))
  rw [hDir] at hsmooth
  obtain ⟨_, P, hP, hP3, hPdy, hPl, hPu, J, o, hsize, hcells, hbound⟩ :=
    hd β R r B (fieldRange_mono le_rfl (le_max_left _ _) hrange) S hS
  let b := fieldCorner 0 0 (L ^ k) o
  let A := square (-b - (1, 1)) (L ^ J + 2)
  let Q₀ := square (-b) (L ^ J)
  have hPR : L ^ J + 2 ≤ P := by
    have hsq : Real.sqrt (2 : ℝ) ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have hRP : (R : ℝ) ≤ 2 * P :=
      ((div_le_iff₀ (by positivity : 0 < Real.sqrt 2)).mp hPl).trans
        (by nlinarith [Nat.cast_nonneg (α := ℝ) P])
    exact_mod_cast (show ((L ^ J + 2 : ℕ) : ℝ) ≤ P by
      have h := (Nat.cast_le (α := ℝ)).mpr hsize; push_cast at h; push_cast; linarith)
  obtain ⟨Y₀, hY₀, hYtor⟩ := cylinder_field (n := n) (L := L) (k := k) hm ρ c S ζ h
    hζ hh hsmooth Q₀ (translated_cells o hcells)
  obtain ⟨F, hF, hread⟩ := planeDual_test (by omega : 0 < n) β r hβ hr Q₀ A
    (square_collar (-b) (L ^ J)) Y₀ hY₀ f
  let YR := fieldSmoothAmbient (t := R) (w := R) (n := n) (L := L) ρ c S k m ζ h
  let YP := fun f (v : Site P P → Amb n) =>
    fieldSmoothAmbient (n := n) (L := L) ρ c S k m ζ h f
      (fun x => v (fieldCorner P P (L ^ k) o + x))
  have hYR (e : Q₀ ↪ Site R R) (he : ∀ x : Q₀, e x = toTorus R x) :
      (fun f v => Y₀ f (patchRestriction e v)) = YR := by
    simpa [YR] using hYtor R 0 e (fun x => by simp [he])
  have hYP (e : Q₀ ↪ Site P P)
      (he : ∀ x : Q₀, e x = fieldCorner P P (L ^ k) o + toTorus P x) :
      (fun f v => Y₀ f (patchRestriction e v)) = YP := hYtor P _ e he
  let QR := square (toTorus R (-b)) (L ^ J)
  let UR := fieldDriftSource β r (torusPotential β R n) YR f
  have hYRsm (f : E2 → ℝ) : ContDiff ℝ (⊤ : ℕ∞) (YR f) :=
    fieldSmoothAmbient_smooth hζ hh (by linarith) hsmooth f
  obtain ⟨y, g, d, hy, hg, hd, hU, hULp, hres⟩ :=
    source_representatives (by omega : 0 < n) β r YR hYRsm f
  have hF_R (q : Config (Site R R) n) :
      ENNReal.ofReal (massRead Subtype.val F q) = pointDual β r QR UR q ∧
      0 ≤ massRead Subtype.val F q := by
    simpa [QR, UR, massRead, toTorus] using
      common_read (R := R) (by omega : L ^ J + 2 ≤ R) β r hβ hr (-b) 0 Y₀ hY₀ f F
        hread YR (fun e he => hYR e (fun x => by simpa using he x)) q
  have hF_P (q : Config (Site P P) n) :
      ENNReal.ofReal (F (fun x => q (fieldCorner P P (L ^ k) o + toTorus P x))) =
        pointDual β r (square (0 : Site P P) (L ^ J))
          (fieldDriftSource β r (torusPotential β P n) YP f) q ∧
      0 ≤ F (fun x => q (fieldCorner P P (L ^ k) o + toTorus P x)) := by
    have ho : fieldCorner P P (L ^ k) o + toTorus P (-b) = 0 := by
      rw [show -b = 0 - b by simp, toTorus_sub]
      rw [show toTorus P 0 = 0 from Prod.ext Int.cast_zero Int.cast_zero, zero_sub,
        show toTorus P b = _ from rfl]
      exact add_neg_cancel _
    simpa only [ho] using common_read hPR β r hβ hr (-b)
      (fieldCorner P P (L ^ k) o) Y₀ hY₀ f F hread YP hYP q
  obtain ⟨_, _, hDual⟩ := PointDual.proof n R R (by omega) (Fin n) β r hβ hr QR
  refine ⟨y, g, d, QR, UR, hy, hg, hd, hU.measurable, hULp, hres,
    (hDual UR hU.measurable).1, P, hP, hP3, hPdy, hPl, hPu,
    -b - (1, 1), L ^ J + 2, F, hsize, hF, ?_, ?_⟩
  · intro q
    rw [Real.enorm_eq_ofReal (hF_R q).2, (hF_R q).1, enorm_eq_self]
  · have hmF := measurable_massRead (t := P) (w := P) (F := F) Subtype.val hF
    let τ := fun q : Config (Site P P) n => q ∘ Equiv.addLeft (fieldCorner P P (L ^ k) o)
    have hτ := MobRadialBounds.torusLaw_translate (n := n) (by omega) β
      (fieldCorner P P (L ^ k) o)
    have he := PointPredictAux.dual_patch_norm (μ := torusLaw β P P n)
      ((hmF.comp hτ.measurable) : Measurable (massRead Subtype.val F ∘ τ))
      (fun q => (hF_P q).1) (fun q => (hF_P q).2) (by norm_num : 0 < (8 : ℝ))
    rw [eLpNorm_comp_measurePreserving hmF.aestronglyMeasurable hτ] at he
    simp only [ENNReal.ofReal_ofNat] at he
    rw [← he]
    simpa only [ENNReal.ofReal_ofNat] using hbound (torusPotential β P n)
      (torusPotential_smooth β P n) (torusPotential_eq β) f hf hjet

end SigmaModel
