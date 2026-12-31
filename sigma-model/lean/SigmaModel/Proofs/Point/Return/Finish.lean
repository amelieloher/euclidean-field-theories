module

public import SigmaModel.Proofs.Point.Return.Case
public import SigmaModel.Proofs.Point.Return.ErrorColumns
public import SigmaModel.Proofs.Point.Return.HistoryReturn
public import SigmaModel.Proofs.Point.Return.Scales

/-! # The fixed-history assembly of l.point.return, L7522–L7594. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.PointReturn

open Bg FormCalc CostLiftOne Classical

variable {n L J i : ℕ} [NeZero L] {t : ℕ → ℕ} [∀ k, NeZero (t k)]
local notation "X" => rectChain t t
local notation "Ξ" => TorusChain.LocHistory (rectChain t t) J n
local notation "G" => Site (t 0) (t 0)
local notation "Ω" => Config (Site (t 0) (t 0)) n

private theorem errorBudget_le {i : ℕ} (B : ℕ → ℝ) (M Kerr Csum card U₁ : ℝ)
    (hKerr : 0 ≤ Kerr) (hcard : 0 ≤ card) (hU : 0 ≤ U₁)
    (hSum : ∑ h : Fin i, B h ^ (-(M+2)) ≤ Csum * B i ^ (-M)) :
    card*U₁*(∑ h : Fin i, Kerr * B h ^ (-(M+2))) ≤
      Kerr*card*Csum*B i^(-M)*U₁ := by
  rw [← Finset.mul_sum]
  calc
    _ ≤ card*U₁*(Kerr*(Csum*B i^(-M))) := by gcongr
    _ = _ := by ring

/-- Finish the score bound using the sum over steps, then over rotation labels. -/
theorem accumulated_score (hn : 3 ≤ n) {β p M : ℝ} (hp : 2 < p)
    (g : ℕ → StepGrid) (Ag : ℕ → ℝ) (b B : ℕ → ℝ) (hi : i ≤ J)
    (hr : ∀ k < J, (g k).IsRegular Ag ∧ 0 < b k)
    (D : ℕ → LiftStepData n L) (hs : ∀ k < i, LiftSmoothKernel ((D k).kernel X k))
    (A : Ξ → LiftLabel ((X).Grp i) n → ℝ) (hA : Measurable A)
    (u : (X).Grp i → ℝ) (hu : ∀ q a, ‖A q a‖ ≤ u a.1)
    (Kerr Csum : ℝ) (hKerr : 0 ≤ Kerr) (hB : ∀ k ≤ i, 0 < B k)
    (hSum : ∑ h : Fin i, B h ^ (-(M+2)) ≤ Csum * B i ^ (-M))
    (hcol : ∀ (h : Fin i) (a : LiftLabel ((X).Grp i) n),
      MemLp (columnScore D g b β hi h a) (ENNReal.ofReal p) ((X).locHistoryLaw g b β J) ∧
        eLpNorm (columnScore D g b β hi h a) (ENNReal.ofReal p)
          ((X).locHistoryLaw g b β J) ≤ ENNReal.ofReal (Kerr * B h ^ (-(M+2)))) :
    let E := (X).pointLiftErrors g b β D i hi A
    Measurable E ∧ MemLp E (ENNReal.ofReal p) ((X).locHistoryLaw g b β J) ∧
      eLpNorm E (ENNReal.ofReal p) ((X).locHistoryLaw g b β J) ≤
        ENNReal.ofReal (Kerr * (Fintype.card (RotPlane n) : ℝ) * Csum *
          B i ^ (-M) * (∑ y, |u y|)) := by
  let ν := (X).locHistoryLaw (n := n) g b β J
  have hc (h : Fin i) : 0 ≤ Kerr * B h ^ (-(M+2)) :=
    mul_nonneg hKerr (Real.rpow_nonneg (hB h h.isLt.le).le _)
  have h := @score_moments (rectChain t t) n L J i _
    D g Ag b β hi (by omega) hr hs A hA u hu p
    (by linarith) ν (fun h => Kerr * B h ^ (-(M+2))) hc hcol
  have hbound := errorBudget_le B M Kerr Csum (Fintype.card (RotPlane n))
    (∑ y, |u y|) hKerr (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _) hSum
  refine ⟨h.1, h.2.1, ?_⟩
  exact h.2.2.trans (ENNReal.ofReal_le_ofReal hbound)

/-- At a fixed lifted history, use the available one-label bound and the column estimates. -/
theorem finish_case (hn : 3 ≤ n) (ht : 3 ≤ t 0) (hL : 2 ≤ L)
    {φ : ℝ → ℝ} {β p M q : ℝ} (hβ : 0 < β) (hp : 2 < p) (hq : 2 ≤ q)
    (g : ℕ → StepGrid) (Ag : ℕ → ℝ) (b B : ℕ → ℝ) (hi : i ≤ J)
    (hg : g = fun _ => ordinaryGrid φ L)
    (hc : (X).IsCompatible g J) (hr : ∀ k < J, (g k).IsRegular Ag ∧ 0 < b k)
    (D : ℕ → LiftStepData n L) (hs : ∀ k < i, LiftSmoothKernel ((D k).kernel X k))
    (hk : ∀ k < i, ∀ (z : Ξ) a a', (X).liftHistoryStep D z k a a' ≠ 0 →
      (X).liftParentDist (ordinaryGrid φ L) k a.1 a'.1 ≤ Real.log (b k)^18)
    (U : Ξ → (X).Grp i → Amb n) (f : Ξ → ℝ) (u : (X).Grp i → ℝ)
    (hU : (X).IsLocFuture i U) (hf : (X).IsLocFuture i f)
    (hfL : MemLp f 2 ((X).locHistoryLaw g b β J)) (hu : ∀ h y, ‖U h y‖ ≤ u y)
    (hdiv : 4 ∣ L^J)
    (huSupp : ∀ y, u y ≠ 0 → ∃ z ∈ pointMiddle (0 : G) (L^J), siteMaxDist
      ((X).per 0 |>.proj ((L^i : ℤ) • ((X).per i).lift y)) z ≤
        11 * L^i * spinRadius 1 (b i))
    (hw : ∀ᵐ h ∂(X).locHistoryLaw g b β J,
      SpinWeakDivergence (pointInputLaw X g b β i h)
        (fun q => U (Function.update h ⟨i, by omega⟩ q))
        (fun q => f (Function.update h ⟨i, by omega⟩ q)))
    (Cproj Csupp Ccol Kerr Csum : ℝ)
    (hCproj : 0 < Cproj)
    (hKerr : 0 < Kerr) (hCsum : 0 < Csum) (hB : ∀ k ≤ i, 1 ≤ B k)
    (hSum : ∑ h : Fin i, B h ^ (-(M+2)) ≤ Csum * B i ^ (-M))
    (hgeom : (⌈max Csupp Ccol * (L:ℝ)^i * (1+Real.log (B i))^18⌉₊ : ℝ) +
      22 * (L:ℝ)^i * spinRadius 1 (b i) + 2*(L:ℝ)^i ≤ (L:ℝ)^J/4)
    (hcollar : ∑ k ∈ Finset.range i, (L:ℝ)^k * (L+Real.log (b k)^18) ≤
      Ccol * (L:ℝ)^i * (1+Real.log (B i))^18)
    (hcol : ∀ (h : Fin i) (a : LiftLabel ((X).Grp i) n),
      MemLp (columnScore D g b β hi h a) (ENNReal.ofReal p) ((X).locHistoryLaw g b β J) ∧
        eLpNorm (columnScore D g b β hi h a) (ENNReal.ofReal p)
          ((X).locHistoryLaw g b β J) ≤ ENNReal.ofReal (Kerr * B h ^ (-(M+2))))
    (hproject : ∀ A : Ξ → LiftLabel ((X).Grp (0+i)) n → ℝ, (X).IsLocFuture i A →
      (∀ a, MemLp (fun h => A h a) (ENNReal.ofReal q) ((X).locHistoryLaw g b β J)) →
      (let wp := ⌈Csupp*(L:ℝ)^i*(1+Real.log (B i))^18⌉₊
       ∀ a h, A h a ≠ 0 → (X).liftResamplingSites g i {a.1} ⊆
          square ((wp : ZMod (t 0)), (wp : ZMod (t 0))) (L^J-2*wp)) →
      let W := fun η I => (X).liftHat g b
        (fun h => costOneAction ((X).liftHistoryProduct D 0 i h) (A h) (h 0) I) η
      Measurable W ∧ MemLp W 2 (torusLaw β (t 0) (t 0) n) ∧
        eLpNorm (pointProjectionNorm β (square (0 : G) (L^J)) W)
          (ENNReal.ofReal p) (torusLaw β (t 0) (t 0) n) ≤ ENNReal.ofReal
            (Cproj * (L:ℝ)^i * (B i/β).sqrt *
                Bg.MixedNorm.squareNorm ((X).locHistoryLaw g b β J) q (fun a h => A h a))) :
    ∀ s > 0, eLpNorm (pointDual β s (square (0 : G) (L^J))
      (fun q => (WithLp.toLp 2 fun _ : Unit => ((X).liftHat g b f q : ℂ) :
        EuclideanSpace ℂ Unit))) (ENNReal.ofReal p) (torusLaw β (t 0) (t 0) n) ≤
          ENNReal.ofReal ((1+Cproj*(Fintype.card (RotPlane n) : ℝ).sqrt+
            Kerr*(Fintype.card (RotPlane n) : ℝ)*Csum) *
            ((L:ℝ)^i * (B i).sqrt / s * (∑ y, (u y)^2).sqrt + B i^(-M)*∑ y, |u y|)) := by
  let ν := (X).locHistoryLaw (n := n) g b β J
  let μ := torusLaw β (t 0) (t 0) n
  let Q := square (0 : G) (L^J)
  have : IsProbabilityMeasure ν := (LocHistoryMarginals.proof n hn g Ag b β J X hc hr).1
  have hc' : (X).IsCompatible (fun _ => ordinaryGrid φ L) J := hg ▸ hc
  let A := rotation hi U
  have hrot := rotation_future hi U hU
  obtain ⟨hmom, hsq⟩ := rotation_moments hi U hU u hu ν q
  have hAL : MemLp A 2 ν := MemLp.of_eval fun a =>
    (hmom a).mono_exponent (by exact_mod_cast ENNReal.ofReal_le_ofReal hq)
  let w := ⌈max Csupp Ccol*(L:ℝ)^i*(1+Real.log (B i))^18⌉₊
  let wp := ⌈Csupp*(L:ℝ)^i*(1+Real.log (B i))^18⌉₊
  have hwp : wp ≤ w := Nat.ceil_mono (by gcongr; exact le_max_left _ _)
  have hSupp := rotation_collar (by omega : 0 < L) hc' hi U u b hu hdiv huSupp w hgeom
  have hSuppP := rotation_collar (by omega : 0 < L) hc' hi U u b hu hdiv
    huSupp wp (by linarith [show (wp:ℝ) ≤ w by exact_mod_cast hwp])
  have hpSupp := input_support A wp hSuppP
  obtain ⟨hmW, hLW, hpW⟩ := hproject (inputArray A) (inputArray_future A hrot)
    (fun a => by unfold inputArray; exact hmom _) (by rw [hg]; exact hpSupp)
  let W := fun η I => (X).liftHat g b
    (fun h => costOneAction ((X).liftHistoryProduct D 0 i h) (inputArray A h) (h 0) I) η
  obtain ⟨hmV, hLV⟩ := field_measurable_memLp D g b β A W rfl hmW hLW
  have hroom : ∑ k ∈ Finset.range i, (L:ℝ)^k * (L+Real.log (b k)^18) ≤ w :=
    hcollar.trans ((show Ccol*(L:ℝ)^i*(1+Real.log (B i))^18 ≤
      max Csupp Ccol*(L:ℝ)^i*(1+Real.log (B i))^18 by
        gcongr; exact le_max_right _ _).trans (Nat.le_ceil _))
  have hVs := field_support D b hi (by omega : 0 < L) hc' A
    (fun k => Real.log (b k)^18) hk (L^J) w hroom hSupp
  let Vl := (X).pointLifted g b (fun h => (X).pointLiftedArray D h 0 i (Nat.zero_le _)) A
  have hVs' : ∀ q x, x ∉ Q → Vl q x = 0 := by
    dsimp only [Vl]
    rw [hg]
    exact hVs
  let Kproj := Cproj*(L:ℝ)^i*(B i/β).sqrt*(Fintype.card (RotPlane n) : ℝ).sqrt*
    (∑ y, (u y)^2).sqrt
  let KE := Kerr*(Fintype.card (RotPlane n) : ℝ)*Csum*B i^(-M)*(∑ y, |u y|)
  have hprojBound : eLpNorm (pointProjectionNorm β Q W) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal Kproj := by
    rw [inputArray_norm] at hpW
    refine hpW.trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp only [Kproj]
    rw [mul_assoc (Cproj*(L:ℝ)^i*(B i/β).sqrt)]
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have hE := accumulated_score hn hp g Ag b B hi hr D hs A hrot.1 u
    (fun q a => (rotation_bound hi U q a).trans (hu q a.1)) Kerr Csum hKerr.le
    (fun k hk => zero_lt_one.trans_le (hB k hk)) hSum hcol
  have hw' : ∀ᵐ h ∂ν, SpinWeakDivergence (pointInputLaw X g b β i h)
      (fun q x => liftGenerator (A (Function.update h ⟨i, by omega⟩ q)) x (q x))
      (fun q => f (Function.update h ⟨i, by omega⟩ q)) := by
    filter_upwards [hw] with h hh using rotation_divergence hi U h _ _ hh
  intro s hs'
  have hfinal := historyReturn hn ht hβ hp g Ag b hi hc hr D hs A f hrot hf hAL hfL hw' Q
    KE Kproj (by dsimp [KE]; have := hB i le_rfl; positivity) (by positivity)
    hE ⟨hmV, hLV, hVs', by simpa only [field_eq] using hprojBound⟩ s hs'
  refine hfinal.trans (ENNReal.ofReal_le_ofReal ?_)
  exact combine_output hβ (zero_lt_one.trans_le (hB i le_rfl)) hs' hCproj.le hKerr.le
    hCsum.le _ _ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Real.sqrt_nonneg _)

end SigmaModel.PointReturn
