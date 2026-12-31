module

public import SigmaModel.Proofs.Cost.ExteriorTwo.GraphLocalisation
public import SigmaModel.Proofs.Cost.ExteriorTwo.ConditionalPairing
public import SigmaModel.Proofs.Cost.ExteriorTwo.DualEnergy
import Mathlib.Tactic.Positivity

/-! The joint energy controls the summed conditional pairings, L4832–L4840 and L4860. -/

public section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace SigmaModel.CostExteriorTwo

open Bg FormCalc

variable {𝕜 : Type} [RCLike 𝕜] {n t w p : ℕ}

noncomputable section

/-- Restrict a cutoff test to a smaller conditional law and apply a local dual bound. -/
theorem localised_pair_bound (hrest : HodgeRestrict.Stmt) (hn : 2 ≤ n)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) {X Y : Finset (Site t w)} (hYX : Y ⊆ X)
    (η : Config (Site t w) n) (χ : (Fin (p + 1) → Site t w) → ℝ)
    (hsym : ∀ l (σ : Equiv.Perm (Fin (p + 1))), χ (l ∘ σ) = χ l)
    (hχ : ∀ l, (∃ k, l k ∉ Y) → χ l = 0)
    (F : Config (Site t w) n → Idx (Site t w) n (p + 1) → 𝕜) (hF : Measurable F)
    (hFX : IsClass (boxCls β X F η) (boxArr X F η))
    (hFY : ∀ ξ, IsClass (boxCls β Y F ξ) (boxArr Y F ξ))
    (g : Config (Site t w) n → ℝ) (hg : ∀ ξ, 0 ≤ g ξ)
    (hgi : Integrable (fun q => g (glue X q η)) (condLaw β X η))
    (hdual : ∀ ξ (U : Config (Site t w) n → Idx (Site t w) n (p + 1) → 𝕜),
      Measurable U → (∀ q I, χ (labels I) = 0 → U q I = 0) →
      (∀ q, arr (boxArr Y U ξ q) ∈ fibre 𝕜 q (p + 1)) →
      hodgeEnergy (fun _ => h / Real.sqrt β) (boxCls β Y U ξ) ≠ ⊤ →
      ENNReal.ofReal (‖⟪boxCls β Y F ξ, boxCls β Y U ξ⟫_𝕜‖ ^ 2) ≤
        ENNReal.ofReal (g ξ) * hodgeEnergy (fun _ => h / Real.sqrt β) (boxCls β Y U ξ))
    (P : FormSp 𝕜 (condLaw β X η) (p + 1))
    (Z : WithLp 2 (FormSp 𝕜 (condLaw β X η) (p + 1) × PairSp 𝕜 (condLaw β X η) p))
    (hZ : Z ∈ hodgeGraph 𝕜 (condLaw β X η) (fun _ => h / Real.sqrt β) p)
    (hZmul : IsLabelMul (fun l => χ (Subtype.val ∘ l)) P Z.fst) :
    ‖⟪boxCls β X F η, Z.fst⟫_𝕜‖ ≤
      Real.sqrt (∫ q, g (glue X q η) ∂condLaw β X η) * ‖Z‖ := by
  obtain ⟨U, hU, hUχ, hUs, hUm, hUc, hUf⟩ :=
    represent_label_cutoff hYX η χ hsym hχ P Z.fst hZmul
  have hXU := (FieldClass.proof 𝕜 X n (p + 1) (condLaw β X η)).1 _ hUm
    (by filter_upwards [hUc, Z.fst.property] with q he hq using he ▸ hq)
  have hZeq : boxCls β X U η = Z.fst := Subtype.ext (Lp.ext (hXU.trans hUc.symm))
  have hpair := pair_restrict (by omega) hYX η F U hF hU hUs hFX hFY hUf hXU hUm
  rw [← hZeq, hpair.2]
  let s : Site t w → ℝ := fun _ => h / Real.sqrt β
  have hs : ∀ x, s x ≠ 0 := fun _ => by dsimp [s]; positivity
  have he := hrest 𝕜 n p t w hn β Y X hYX η s hs U hU hUs hUm hXU
  rw [← Real.sqrt_sq (norm_nonneg Z)]
  refine average_dual hgi (fun _ => hg _) he.1 hpair.1 (sq_nonneg _) ?_ ?_
  · refine he.2.trans ?_
    rw [hZeq]
    exact iInf_le_of_le Z (iInf_le_of_le hZ (iInf_le _ rfl))
  · exact Filter.Eventually.of_forall fun q => hdual (glue X q η) U hU hUχ (hUf _)

/-- A family of localized dual estimates controls its sum against the original joint test. -/
theorem sum_localised_pair_bound (hcut : CutoffFamily.Stmt) (hrest : HodgeRestrict.Stmt)
    (hn : 2 ≤ n) {β h r M D : ℝ} (hβ : 0 < β) (hh : 0 < h) (hhr : h ≤ r)
    (hM : 0 ≤ M) (X : Finset (Site t w)) (η : Config (Site t w) n)
    {J : Type} [Fintype J] (Y : J → Finset (Site t w)) (hY : ∀ i, Y i ⊆ X)
    (χ : J → (Fin (p + 1) → Site t w) → ℝ)
    (hsym : ∀ i (σ : Equiv.Perm (Fin (p + 1))) l, χ i (l ∘ σ) = χ i l)
    (hsupp : ∀ i l, (∃ k, l k ∉ Y i) → χ i l = 0)
    (hsq : ∀ l, ∑ i, (χ i l) ^ 2 ≤ M)
    (hdiff : ∀ x y, siteDist x y = 1 → ∀ l : Fin p → Site t w,
      ∑ i, (χ i (Fin.cons x l) - χ i (Fin.cons y l)) ^ 2 ≤ D ^ 2)
    (F : J → Config (Site t w) n → Idx (Site t w) n (p + 1) → 𝕜)
    (hF : ∀ i, Measurable (F i))
    (hFX : ∀ i, IsClass (boxCls β X (F i) η) (boxArr X (F i) η))
    (hFY : ∀ i ξ, IsClass (boxCls β (Y i) (F i) ξ) (boxArr (Y i) (F i) ξ))
    (hFS : IsClass (boxCls β X (fun q I => ∑ i, F i q I) η)
      (boxArr X (fun q I => ∑ i, F i q I) η))
    (hFχ : ∀ i q I, F i q I ≠ 0 → χ i (labels I) = 1)
    (g : J → Config (Site t w) n → ℝ) (hg : ∀ i ξ, 0 ≤ g i ξ)
    (hgi : ∀ i, Integrable (fun q => g i (glue X q η)) (condLaw β X η))
    (hdual : ∀ i ξ (U : Config (Site t w) n → Idx (Site t w) n (p + 1) → 𝕜),
      Measurable U → (∀ q I, χ i (labels I) = 0 → U q I = 0) →
      (∀ q, arr (boxArr (Y i) U ξ q) ∈ fibre 𝕜 q (p + 1)) →
      hodgeEnergy (fun _ => h / Real.sqrt β) (boxCls β (Y i) U ξ) ≠ ⊤ →
      ENNReal.ofReal (‖⟪boxCls β (Y i) (F i) ξ, boxCls β (Y i) U ξ⟫_𝕜‖ ^ 2) ≤
        ENNReal.ofReal (g i ξ) * hodgeEnergy (fun _ => h / Real.sqrt β) (boxCls β (Y i) U ξ))
    (P : FormSp 𝕜 (condLaw β X η) (p + 1))
    (hP : hodgeEnergy (fun _ => r / Real.sqrt β) P ≠ ⊤) :
    ENNReal.ofReal (‖⟪boxCls β X (fun q I => ∑ i, F i q I) η, P⟫_𝕜‖ ^ 2) ≤
      ENNReal.ofReal ((2 * M + 4 * (p + 1 : ℕ) * h ^ 2 * D ^ 2) *
        ∑ i, ∫ q, g i (glue X q η) ∂condLaw β X η) *
      hodgeEnergy (fun _ => r / Real.sqrt β) P := by
  let C : ℝ := 2 * M + 4 * (p + 1 : ℕ) * h ^ 2 * D ^ 2
  let a (i : J) := ∫ q, g i (glue X q η) ∂condLaw β X η
  let K : ℝ := C * ∑ i, a i
  have ha (i : J) : 0 ≤ a i := integral_nonneg fun _ => hg _ _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hK : 0 ≤ K := mul_nonneg hC (Finset.sum_nonneg fun i _ => ha i)
  have hr : 0 < r := hh.trans_le hhr
  let G := hodgeGraph 𝕜 (condLaw β X η) (fun _ => r / Real.sqrt β) p
  let Fsum := fun q I => ∑ i, F i q I
  have hpoint (T : WithLp 2 (FormSp 𝕜 (condLaw β X η) (p + 1) ×
      PairSp 𝕜 (condLaw β X η) p)) (hT : T ∈ G) (hTP : T.fst = P) :
      ‖⟪boxCls β X Fsum η, P⟫_𝕜‖ ^ 2 ≤ K * ‖T‖ ^ 2 := by
    obtain ⟨T', hT', hTT', hTN⟩ := graph_decrease (h / r) (r / Real.sqrt β)
      (by positivity) ((div_le_one hr).mpr hhr) T hT
    have hspeed : h / r * (r / Real.sqrt β) = h / Real.sqrt β := by field_simp
    rw [hspeed] at hT'
    obtain ⟨Z, hZ, hZN⟩ := conditional_cutoffs hcut hn hβ hh hM X η χ hsym hsq hdiff T' hT'
    have hlocal (i : J) := localised_pair_bound hrest hn hβ hh (hY i) η (χ i)
      (fun l σ => hsym i σ l) (hsupp i) (F i) (hF i) (hFX i) (hFY i) (g i) (hg i)
      (hgi i) (hdual i) T'.fst (Z i) (hZ i).1 (hZ i).2
    have hpair (i : J) := pairing_cutoff_eq X η (F i) (hFX i) (χ i) (hFχ i)
      T'.fst (Z i).fst (hZ i).2
    have hnrm : ‖⟪boxCls β X Fsum η, P⟫_𝕜‖ ≤ Real.sqrt (∑ i, a i) *
        Real.sqrt (C * ‖T‖ ^ 2) := by
      rw [← hTP, ← hTT', pairing_sum X η F hFX hFS]
      simp_rw [hpair]
      calc
        _ ≤ ∑ i, ‖⟪boxCls β X (F i) η, (Z i).fst⟫_𝕜‖ := norm_sum_le _ _
        _ ≤ ∑ i, Real.sqrt (a i) * ‖Z i‖ := Finset.sum_le_sum fun i _ => hlocal i
        _ ≤ Real.sqrt (∑ i, a i) * Real.sqrt (∑ i, ‖Z i‖ ^ 2) := by
          simpa only [Real.sq_sqrt (ha _)] using
            Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => Real.sqrt (a i)) (fun i => ‖Z i‖)
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
          (hZN.trans (mul_le_mul_of_nonneg_left hTN hC))) (Real.sqrt_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) hnrm 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => ha i), Real.sq_sqrt (by positivity)]
    dsimp [K]
    ring
  exact le_mul_hodgeEnergy _ P hP hK hpoint

end

end SigmaModel.CostExteriorTwo
