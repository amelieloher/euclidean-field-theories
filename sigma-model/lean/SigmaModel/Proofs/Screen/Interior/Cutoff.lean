module

public import SigmaModel.Proofs.Screen.Interior.Labels
public import SigmaModel.Proofs.Screen.Interior.Energy
public import SigmaModel.Proofs.Screen.Interior.Boundary
public import SigmaModel.Proofs.Screen.Interior.Geometry
import SigmaModel.Proofs.Bg.Forms.Laws.LawInstances
import Mathlib.Tactic.FunProp

/-!
# The conditional cutoff identity for ScreenInterior

The conditional law and the vanishing boundary score in L6010–L6022.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.ScreenInterior

open FormCalc Bg

noncomputable section

private theorem smooth_potential {ι : Type} [Fintype ι] {n : ℕ}
    (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n) (k : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u => pairPotential β c g u + k) := by
  have hb (x y : ι) : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u : ι → Amb n => ⟪u x, u y⟫_ℝ) :=
    (contDiff_apply ℝ (Amb n) x).inner ℝ (contDiff_apply ℝ (Amb n) y)
  have hg (x : ι) : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u : ι → Amb n => ⟪g x, u x⟫_ℝ) :=
    contDiff_const.inner ℝ (contDiff_apply ℝ (Amb n) x)
  unfold pairPotential
  fun_prop

private theorem cutoff_expLaw (hlocal : LocalisationPair.Stmt) (hrot : RotationDivergence.Stmt)
    {ι : Type} [Fintype ι] {n : ℕ} (hn : 2 ≤ n)
    (β d : ℝ) (hd : d ≠ 0) (c : ι → ι → ℝ) (g : ι → Amb n) (k : ℝ)
    (hc : ∀ x y, c x y = c y x) (χ : ι → ℝ) (hχ : ∀ x, χ x ≠ 0 → g x = 0)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    (ν : Measure (Config ι n)) (hν : ν = scoreLaw β c g (fun _ => k)) [IsFiniteMeasure ν]
    (hRmem : MemLp (fun q => arr (rotArr (𝕜 := ℝ) (fun _ : ι => 1) (fun _ => A) q)) 2 ν) :
    let u := cls ν (rotArr (𝕜 := ℝ) (fun _ => 1) (fun _ => A))
    let P := minPair (extGraph ℝ ν (fun _ => d) 1) u
    ∀ (Y' : FormSp ℝ ν 1) (D : PairSp ℝ ν 0),
      IsLabelMul (fun l => χ (l 0)) P.fst Y' →
      WithLp.toLp 2 (Y', D) ∈ hodgeGraph ℝ ν (fun _ => d) 0 →
      ‖Y'‖ ^ 2 + ‖D‖ ^ 2 =
        ⟪cls ν (rotArr (fun x => χ x ^ 2) (fun _ => A)), P.fst⟫_ℝ +
          cutoffError β c (fun _ => d) (fun l => χ (l 0)) P.fst := by
  subst ν
  intro u P Y' D hY' hD
  let ν := scoreLaw β c g (fun _ => k)
  let s : ι → ℝ := fun _ => d
  obtain ⟨f, df, hδ, hf, hdf⟩ := rotation_boundary_graph hrot β d k hd c g hc A hA
  obtain ⟨Y₂, hY₂⟩ := exists_labelMul (fun x => χ x ^ 2) P.fst
  have hz : ⟪Y₂, df⟫_ℝ = 0 := label_pair_zero χ P.fst Y₂ df hY₂ (by
    filter_upwards [hdf] with q hq
    exact fun I hI => hq I (hχ _ hI))
  have hE := localized_identity hlocal hn β c g (fun _ => k) d hc contDiff_const
    (fun _ _ => rfl) hd χ (smooth_potential β c g k) u f df Y' Y₂ D hδ hf hz hY' hY₂ hD
  let R := rotArr (𝕜 := ℝ) (fun _ : ι => 1) (fun _ => A)
  have hpair := label_pair (fun x => χ x ^ 2) P.fst Y₂ hY₂ R hRmem
  have hR : (fun q I => χ (I 0).1 ^ 2 * R q I) = rotArr (fun x => χ x ^ 2) (fun _ => A) := by
    funext q I
    simp only [R, rotArr, oneArr, one_mul]
  rw [hR] at hpair
  exact hE.trans (congrArg (fun x => x + cutoffError β c s (fun l => χ (l 0)) P.fst) hpair)

/-- On each conditional fibre the localized energy is the squared-cutoff pairing plus IMS error. -/
theorem cutoff_fibre (hlocal : LocalisationPair.Stmt) (hrot : RotationDivergence.Stmt)
    {n t w : ℕ} (hn : 2 ≤ n) (β h : ℝ) (hh : 1 ≤ h) (hβ : 0 < β)
    (X : Finset (Site t w)) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    (η : Config (Site t w) n) :
    let ν := condLaw β X η
    let χ := screenInteriorCutoff X h
    let P := boxPair β h X (rotArr (𝕜 := ℝ) (fun _ => 1) (fun _ => A)) η
    ∀ (Y' : FormSp ℝ ν 1) (D : PairSp ℝ ν 0),
      IsLabelMul (fun l : Fin 1 → X => χ (l 0)) P.fst Y' →
      WithLp.toLp 2 (Y', D) ∈ hodgeGraph ℝ ν (fun _ => h / √β) 0 →
      ‖Y'‖ ^ 2 + ‖D‖ ^ 2 =
        ⟪boxCls β X (rotArr (fun x => χ x ^ 2) (fun _ => A)) η, P.fst⟫_ℝ +
          cutoffError β (bondCount Subtype.val) (fun _ => h / √β)
            (fun l : Fin 1 → X => χ (l 0)) P.fst := by
  intro ν χ P Y' D hY' hD
  have hn' : 0 < n := by omega
  obtain ⟨k, hk⟩ := (LawInstances.proof n t w hn' β).1 X η
  have hν : ν = scoreLaw β (bondCount Subtype.val) (exteriorField X η) (fun _ => k) := by
    simpa [scoreLaw] using hk (fun _ => 0) continuous_const
  have : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw hn' β X η
  have hd : h / √β ≠ 0 := (div_pos (by linarith) (Real.sqrt_pos.2 hβ)).ne'
  have hArr (f : Site t w → ℝ) :
      boxArr X (rotArr f (fun _ => A)) η = rotArr (fun x : X => f x) (fun _ => A) := by
    funext q I
    simp only [boxArr, rotArr, oneArr, glue_of_mem q η (I 0).1.property]
  have hR (f : Site t w → ℝ) :
      boxCls β X (rotArr f (fun _ => A)) η = cls ν (rotArr (fun x : X => f x) (fun _ => A)) := by
    unfold boxCls
    rw [hArr]
  have hP : P = minPair (extGraph ℝ ν (fun _ => h / √β) 1)
      (cls ν (rotArr (𝕜 := ℝ) (fun _ => 1) (fun _ => A))) := by
    unfold P boxPair
    rw [hR]
  rw [hP] at hY' ⊢
  rw [hR]
  have hRmem : MemLp (fun q => arr (rotArr (𝕜 := ℝ) (fun _ : X => 1) (fun _ => A) q)) 2 ν := by
    rw [← hArr (fun _ => 1)]
    exact ((continuous_rotation_box X A (fun _ => 1)).comp
      (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  exact cutoff_expLaw hlocal hrot hn β (h / √β) hd _ _ k boxBond_symm
    (fun x : X => χ x) (fun x hx => exteriorField_zero hh η x hx) A hA ν hν hRmem Y' D hY' hD

end

end SigmaModel.ScreenInterior
