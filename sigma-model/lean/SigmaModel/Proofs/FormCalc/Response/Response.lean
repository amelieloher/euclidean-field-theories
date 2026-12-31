module

public import SigmaModel.Statements.FormCalc.CostForms
import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphComplex
import SigmaModel.Proofs.Bg.Forms.HilbertMiddle.HodgeResolventParts
import SigmaModel.Proofs.Bg.Forms.Penalty.ConstantSpeed
import SigmaModel.Proofs.Bg.Forms.Penalty.LinkGradient
import SigmaModel.Proofs.Bg.Forms.Penalty.MinPairResidual
import SigmaModel.Proofs.Bg.Oper.Spectrum.GraphResolvent
import SigmaModel.Proofs.Model.Response.ResponseDual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The response minimum and its reciprocal

Proofs of `FormCalc.ResponseForms` and `FormCalc.ResponseReciprocal` at
L419–L423 and L4725–L4729, L4741–L4745.
-/

public section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace SigmaModel

open FormCalc Bg

namespace FormCalc.Response

section Representatives

variable {ι : Type*} {n : ℕ} {ν : Measure (Config ι n)}

private theorem integral_norm_sub {u : FunL2 ν} (v : FunL2 ν) {X : Config ι n → ℂ}
    (hX : u =ᵐ[ν] X) :
    (∫ q, ‖X q - v q‖ ^ 2 ∂ν) = ‖u - v‖ ^ 2 := by
  let f := u - v
  calc
    _ = ∫ q, (⟪f q, f q⟫_ℂ).re ∂ν := by
      apply integral_congr_ae
      filter_upwards [hX, Lp.coeFn_sub u v] with q hq hsub
      change f q = u q - v q at hsub
      simp [hsub, hq, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
    _ = (∫ q, ⟪f q, f q⟫_ℂ ∂ν).re :=
      Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) f f)
    _ = _ := by
      rw [← L2.inner_def]
      simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, f]

private theorem integral_orthogonality {u : FunL2 ν} (v : FunL2 ν) {X : Config ι n → ℂ}
    (hX : u =ᵐ[ν] X) :
    (∫ q, conj (X q) * (v q - X q) ∂ν) = ⟪u, v - u⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hX, Lp.coeFn_sub v u] with q hq hsub
  rw [hsub, Pi.sub_apply, hq, RCLike.inner_apply, mul_comm]

end Representatives


private theorem minPair_smul {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (G : Submodule ℂ (WithLp 2 (E × F))) [G.HasOrthogonalProjection] (c : ℂ) (u : E) :
    minPair G (c • u) = c • minPair G u := by
  have hp : WithLp.toLp 2 (c • u, (0 : F)) = c • WithLp.toLp 2 (u, (0 : F)) := by
    apply WithLp.ofLp_injective
    change (c • u, (0 : F)) = (c • u, c • (0 : F))
    rw [smul_zero]
  unfold minPair
  rw [hp, map_smul]

private theorem exact_minPair_norm {E F H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (G₀ : Submodule ℂ (WithLp 2 (E × F))) (G₁ : Submodule ℂ (WithLp 2 (F × H)))
    [G₀.HasOrthogonalProjection] [(jointGraph ℂ G₀ G₁).HasOrthogonalProjection]
    (hcomplex : ∀ u v, WithLp.toLp 2 (u, v) ∈ G₀ → WithLp.toLp 2 (v, (0 : H)) ∈ G₁)
    {u : E} {v : F} (huv : WithLp.toLp 2 (u, v) ∈ G₀) :
    ‖minPair (F := WithLp 2 (E × H)) (jointGraph ℂ G₀ G₁) v‖ ^ 2 =
      ‖(minPair G₀ u).snd‖ ^ 2 + ‖u - (minPair G₀ u).fst‖ ^ 2 := by
  let G := jointGraph ℂ G₀ G₁
  let m := minPair G₀ u
  let P : WithLp 2 (F × WithLp 2 (E × H)) :=
    WithLp.toLp 2 (m.snd, WithLp.toLp 2 (u - m.fst, 0))
  have hlift : SolvesGraphForm (E := F) (F := WithLp 2 (E × H)) G 1 v P :=
    HilbertMiddle.lift_unit_solution hcomplex huv (HilbertMiddle.minPair_solves G₀ u)
  have hm := HilbertMiddle.minPair_solves (E := F) (F := WithLp 2 (E × H)) G v
  have he : minPair (E := F) (F := WithLp 2 (E × H)) G v = P :=
    Spectrum.solvesGraphForm_unique (E := F) (F := WithLp 2 (E × H)) one_pos hm hlift
  calc
    _ = ‖P‖ ^ 2 := congrArg (fun W : WithLp 2 (F × WithLp 2 (E × H)) => ‖W‖ ^ 2) he
    _ = ‖m.snd‖ ^ 2 + ‖WithLp.toLp 2 (u - m.fst, (0 : H))‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 P
    _ = _ := by rw [WithLp.norm_toLp_fst]

section Finite

variable {ι : Type} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)}

private theorem function_class_eq (J : FunL2 ν ≃ₗᵢ[ℂ] FormSp ℂ ν 0)
    (u : FunL2 ν) {X : Config ι n → ℂ} (hX : u =ᵐ[ν] X)
    (hJ : ∀ᵐ q ∂ν, ∀ I, (J u : Config ι n → Arr ℂ ι n 0) q I = u q) :
    J u = funCls ν X := by
  have hval : ⇑(J u).val =ᵐ[ν] fun q => arr (funArr (X q)) := by
    filter_upwards [hJ, hX] with q hq hx
    ext I
    change (J u : Config ι n → Arr ℂ ι n 0) q I = _
    rw [hq, hx]
    simp [arr, funArr]
  have hmem₀ : MemLp (⇑(J u).val) 2 ν := Lp.memLp _
  have hmem := MemLp.ae_eq hval hmem₀
  have hLp : hmem.toLp _ = (J u).val := Lp.ext (hmem.coeFn_toLp.trans hval.symm)
  unfold funCls cls
  rw [dite_eq_left hmem, hLp, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]


private theorem weighted_distance (X F : FormSp ℂ ν 0) (D : FormSp ℂ ν 1)
    {s z : ℝ} (hs : 0 < s) (hsz : s ^ 2 = z) :
    ‖D‖ ^ 2 + z * ‖X - F‖ ^ 2 =
      z * dist (WithLp.toLp 2 (X, 0)) (WithLp.toLp 2 (F, ((s⁻¹ : ℝ) : ℂ) • D)) ^ 2 := by
  rw [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
  change ‖D‖ ^ 2 + z * ‖X - F‖ ^ 2 =
    z * (‖X - F‖ ^ 2 + ‖(0 : FormSp ℂ ν 1) - ((s⁻¹ : ℝ) : ℂ) • D‖ ^ 2)
  rw [zero_sub, norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hs), mul_pow, inv_pow, ← hsz]
  rw [mul_add, ← mul_assoc (s ^ 2), mul_inv_cancel₀ (pow_ne_zero 2 hs.ne'), one_mul, add_comm]

private theorem response_at_projection [MeasurableSpace ι] [IsFiniteMeasure ν] (X : Config ι n → ℂ)
    (u : FunL2 ν) (hX : u =ᵐ[ν] X)
    (J₀ : FunL2 ν ≃ₗᵢ[ℂ] FormSp ℂ ν 0) (J₁ : FormSp ℂ ν 1 →ₗᵢ[ℂ] FormL2 ν)
    (hgraph : ∀ F d, WithLp.toLp 2 (F, d) ∈ gradGraph ν ↔
      ∃ T, d = J₁ T ∧ WithLp.toLp 2 (J₀ F, T) ∈ extGraph ℂ ν (fun _ => 1) 0)
    {s z : ℝ} (hs : 0 < s) (hsz : s ^ 2 = z) :
    let m := minPair (extGraph ℂ ν (fun _ => s⁻¹) 0) (J₀ u)
    let D := (s : ℂ) • m.snd
    WithLp.toLp 2 (m.fst, D) ∈ extGraph ℂ ν (fun _ => 1) 0 ∧
      responseMin ν X z = ‖D‖ ^ 2 + z * ‖J₀ u - m.fst‖ ^ 2 := by
  intro m D
  let G := extGraph ℂ ν (fun _ => s⁻¹) 0
  have hscale : ((s⁻¹ : ℝ) : ℂ) • D = m.snd := by
    dsimp only [D]
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hs.ne', Complex.ofReal_one, one_smul]
  have hm : m ∈ G := (HilbertMiddle.minPair_solves G (J₀ u)).1
  have hmem : WithLp.toLp 2 (m.fst, D) ∈ extGraph ℂ ν (fun _ => 1) 0 := by
    apply (Penalty.constSpeed_mem_iff s⁻¹ (inv_ne_zero hs.ne') m.fst D).2
    change WithLp.toLp 2 (m.fst, ((s⁻¹ : ℝ) : ℂ) • D) ∈ G
    rw [hscale]
    exact hm
  refine ⟨hmem, ?_⟩
  let F := J₀.symm m.fst
  have hF : J₀ F = m.fst := J₀.apply_symm_apply _
  have hnorm (v : FunL2 ν) : ‖u - v‖ = ‖J₀ u - J₀ v‖ := by
    rw [← map_sub, J₀.norm_map]
  unfold responseMin
  apply IsLeast.csInf_eq
  constructor
  · have htrial : WithLp.toLp 2 (F, J₁ D) ∈ gradGraph ν :=
      (hgraph F (J₁ D)).2 ⟨D, rfl, by simpa only [hF] using hmem⟩
    refine ⟨WithLp.toLp 2 (F, J₁ D), htrial, ?_⟩
    change _ = ‖J₁ D‖ ^ 2 + z * ∫ q, ‖X q - F q‖ ^ 2 ∂ν
    rw [J₁.norm_map, integral_norm_sub F hX, hnorm, hF]
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨T, hT, hmem⟩ := (hgraph v.fst v.snd).1 hv
    rw [hT, J₁.norm_map, integral_norm_sub v.fst hX, hnorm]
    rw [weighted_distance (J₀ u) m.fst D hs hsz, weighted_distance (J₀ u) (J₀ v.fst) T hs hsz,
      hscale]
    apply mul_le_mul_of_nonneg_left _ (hsz ▸ sq_nonneg s)
    apply pow_le_pow_left₀ dist_nonneg _ 2
    have ht := (Penalty.constSpeed_mem_iff s⁻¹ (inv_ne_zero hs.ne') (J₀ v.fst) T).1 hmem
    change dist (WithLp.toLp 2 (J₀ u, 0)) (G.starProjection (WithLp.toLp 2 (J₀ u, 0))) ≤ _
    rw [G.dist_starProjection_eq_infDist]
    exact Metric.infDist_le_dist_of_mem ht

private theorem response_pairing [IsFiniteMeasure ν] (U : FormSp ℂ ν 0)
    {s z : ℝ} (hs : 0 < s) (hsz : s ^ 2 = z) :
    let m := minPair (extGraph ℂ ν (fun _ => s⁻¹) 0) U
    ‖(s : ℂ) • m.snd‖ ^ 2 + z * ‖U - m.fst‖ ^ 2 =
      z * RCLike.re ⟪U, U - m.fst⟫_ℂ := by
  intro m
  have hv := (MinPairResidual.proof ℂ _ _ (extGraph ℂ ν (fun _ => s⁻¹) 0) U).2.2.2
  change ‖m‖ ^ 2 = RCLike.re ⟪U, m.fst⟫_ℂ at hv
  rw [WithLp.prod_norm_sq_eq_of_L2] at hv
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, mul_pow, hsz,
    norm_sub_sq (𝕜 := ℂ), inner_sub_right, map_sub, inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [← hv]
  ring

private theorem rescaled_exact_minPair_norm {E F H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (G₀ : Submodule ℂ (WithLp 2 (E × F))) (G₁ : Submodule ℂ (WithLp 2 (F × H)))
    (K : Submodule ℂ (WithLp 2 (F × WithLp 2 (E × H))))
    [G₀.HasOrthogonalProjection] [K.HasOrthogonalProjection] (hK : K = jointGraph ℂ G₀ G₁)
    (hcomplex : ∀ u v, WithLp.toLp 2 (u, v) ∈ G₀ → WithLp.toLp 2 (v, (0 : H)) ∈ G₁)
    {u : E} {v : F} {s : ℝ} (hs : 0 < s)
    (huv : WithLp.toLp 2 (u, ((s⁻¹ : ℝ) : ℂ) • v) ∈ G₀) :
    let m := minPair G₀ u
    ‖(s : ℂ) • m.snd‖ ^ 2 + s ^ 2 * ‖u - m.fst‖ ^ 2 =
      ‖minPair (F := WithLp 2 (E × H)) K v‖ ^ 2 := by
  subst K
  intro m
  let G := jointGraph ℂ G₀ G₁
  let a := ((s⁻¹ : ℝ) : ℂ) • v
  have ht : (s : ℂ) • a = v := by
    dsimp only [a]
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne', Complex.ofReal_one, one_smul]
  have hl := minPair_smul (E := F) (F := WithLp 2 (E × H)) G (s : ℂ) a
  rw [ht] at hl
  have he : ‖minPair (F := WithLp 2 (E × H)) G a‖ ^ 2 =
      ‖m.snd‖ ^ 2 + ‖u - m.fst‖ ^ 2 :=
    exact_minPair_norm G₀ G₁ hcomplex huv
  have hn : ‖(s : ℂ)‖ ^ 2 = s ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  change _ = ‖minPair (F := WithLp 2 (E × H)) G v‖ ^ 2
  rw [hl]
  simp only [norm_smul, mul_pow, hn, he, mul_add]

private theorem response_hodge_value [IsFiniteMeasure ν] {p : ℕ}
    (U : FormSp ℂ ν p) (T : FormSp ℂ ν (p + 1))
    (hT : WithLp.toLp 2 (U, T) ∈ extGraph ℂ ν (fun _ => 1) p)
    {s z : ℝ} (hs : 0 < s) (hsz : s ^ 2 = z) :
    let m := minPair (extGraph ℂ ν (fun _ => s⁻¹) p) U
    ‖(s : ℂ) • m.snd‖ ^ 2 + z * ‖U - m.fst‖ ^ 2 =
      ‖minPair (F := PairSp ℂ ν p) (hodgeGraph ℂ ν (fun _ => s⁻¹) p) T‖ ^ 2 := by
  subst z
  let : InnerProductSpace ℂ (PairSp ℂ ν p) := WithLp.instProdInnerProductSpace
  let : InnerProductSpace ℂ (WithLp 2 (FormSp ℂ ν (p + 1) × PairSp ℂ ν p)) :=
    WithLp.instProdInnerProductSpace
  let G₀ := extGraph ℂ ν (fun _ => s⁻¹) p
  let G₁ := extGraph ℂ ν (fun _ => s⁻¹) (p + 1)
  let K := hodgeGraph ℂ ν (fun _ => s⁻¹) p
  have ha : WithLp.toLp 2 (U, ((s⁻¹ : ℝ) : ℂ) • T) ∈ G₀ :=
    (Penalty.constSpeed_mem_iff s⁻¹ (inv_ne_zero hs.ne') U T).1 hT
  have hcomplex : ∀ V B, WithLp.toLp 2 (V, B) ∈ G₀ → WithLp.toLp 2 (B, 0) ∈ G₁ :=
    (ExtGraphComplex.proof ℂ ι n p ν (fun _ => s⁻¹)).1
  exact rescaled_exact_minPair_norm (E := FormSp ℂ ν p) (F := FormSp ℂ ν (p + 1))
    (H := FormSp ℂ ν (p + 1 + 1)) G₀ G₁ K rfl hcomplex hs ha

end Finite

section Reciprocal

variable {ι : Type*} [MeasurableSpace ι] {n : ℕ} {ν : Measure (Config ι n)}

private abbrev Trial (ν : Measure (Config ι n)) :=
  WithLp 2 (FunL2 ν × FormL2 ν)

private noncomputable def trialEnergy (u : FunL2 ν) (z : ℝ) (v : Trial ν) : ℝ :=
  ‖v.snd‖ ^ 2 + z * ‖u - v.fst‖ ^ 2

private theorem mobility_trial_energy {u : FunL2 ν} {X : Config ι n → ℂ}
    (hX : u =ᵐ[ν] X) (z : ℝ) (v : Trial ν) :
    ‖v.snd‖ ^ 2 + z * (∫ q, ‖v.fst q - X q‖ ^ 2 ∂ν) = trialEnergy u z v := by
  have hi : (∫ q, ‖v.fst q - X q‖ ^ 2 ∂ν) = ∫ q, ‖X q - v.fst q‖ ^ 2 ∂ν :=
    integral_congr_ae (.of_forall fun q => congrArg (fun t : ℝ => t ^ 2) (norm_sub_rev _ _))
  rw [hi, integral_norm_sub v.fst hX]
  rfl

private theorem response_le_trial {u : FunL2 ν} {X : Config ι n → ℂ}
    (hX : u =ᵐ[ν] X) {z : ℝ} (hz : 0 ≤ z) (v : Trial ν) (hv : v ∈ gradGraph ν) :
    responseMin ν X z ≤ trialEnergy u z v := by
  unfold responseMin
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨w, _, rfl⟩
    positivity
  · exact ⟨v, hv, by rw [trialEnergy, integral_norm_sub v.fst hX]⟩

private theorem mobility_le_trial {u : FunL2 ν} {X : Config ι n → ℂ}
    (hX : u =ᵐ[ν] X) {z : ℝ} (hz : 0 ≤ z) (v : Trial ν) (hv : v ∈ gradGraph ν)
    (ho : ⟪u, v.fst - u⟫_ℂ = 0) : mobilityMin ν X z ≤ trialEnergy u z v := by
  unfold mobilityMin
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨w, _, _, rfl⟩
    positivity
  · exact ⟨v, hv, (integral_orthogonality v.fst hX).trans ho,
      (mobility_trial_energy hX z v).symm⟩

private theorem scaled_trial_energy (u : FunL2 ν) (z : ℝ) (v : Trial ν)
    (ho : ⟪u, v.fst - u⟫_ℂ = 0) (c : ℂ) :
    trialEnergy u z (c • v) = ‖c‖ ^ 2 * trialEnergy u z v + z * ‖u‖ ^ 2 * ‖1 - c‖ ^ 2 := by
  have hsplit : u - c • v.fst = (1 - c) • u + c • (u - v.fst) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  have horth : ⟪(1 - c) • u, c • (u - v.fst)⟫_ℂ = 0 := by
    have hzero : ⟪u, u - v.fst⟫_ℂ = 0 := by
      rw [← neg_sub, inner_neg_right, ho, neg_zero]
    rw [inner_smul_left, inner_smul_right, hzero, mul_zero, mul_zero]
  rw [trialEnergy, trialEnergy, WithLp.smul_fst, WithLp.smul_snd, hsplit,
    norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero]
  simp only [norm_smul, mul_pow]
  ring

private theorem scalar_energy_square (a b : ℝ) (c : ℂ) :
    (‖c‖ ^ 2 * b + a * ‖1 - c‖ ^ 2) * (a + b) - a * b =
      ((a + b) * c.re - a) ^ 2 + ((a + b) * c.im) ^ 2 := by
  rw [RCLike.norm_sq_eq_def (z := c), RCLike.norm_sq_eq_def (z := 1 - c)]
  change ( (c.re * c.re + c.im * c.im) * b +
      a * ((1 - c.re) * (1 - c.re) + (0 - c.im) * (0 - c.im))) * (a + b) - a * b = _
  ring

private theorem scalar_minimum (a b : ℝ) (hab : 0 < a + b) :
    (∀ c : ℂ, a * b / (a + b) ≤ ‖c‖ ^ 2 * b + a * ‖1 - c‖ ^ 2) ∧
    let c : ℂ := (a / (a + b) : ℝ)
    ‖c‖ ^ 2 * b + a * ‖1 - c‖ ^ 2 = a * b / (a + b) := by
  refine ⟨fun c => (div_le_iff₀ hab).2 ?_, ?_⟩
  · exact sub_nonneg.mp ((scalar_energy_square a b c).symm ▸
      add_nonneg (sq_nonneg _) (sq_nonneg _))
  · intro c
    apply (eq_div_iff hab.ne').2
    apply sub_eq_zero.mp
    rw [scalar_energy_square]
    change ((a + b) * (a / (a + b)) - a) ^ 2 + ((a + b) * 0) ^ 2 = 0
    rw [mul_comm (a + b) (a / (a + b)), div_mul_cancel₀ _ hab.ne']
    ring

private theorem trial_lower_bound (u : FunL2 ν) {X : Config ι n → ℂ}
    (hX : u =ᵐ[ν] X) (hu : u ≠ 0) {z : ℝ} (hz : 0 < z)
    (v : Trial ν) (hv : v ∈ gradGraph ν) {b : ℝ} (hb : b = mobilityMin ν X z)
    (hab : 0 < z * ‖u‖ ^ 2 + b) :
    (z * ‖u‖ ^ 2) * b / (z * ‖u‖ ^ 2 + b) ≤ trialEnergy u z v := by
  let a := z * ‖u‖ ^ 2
  let c := ⟪u, v.fst⟫_ℂ / ⟪u, u⟫_ℂ
  have hden : ⟪u, u⟫_ℂ ≠ 0 := fun h => hu (inner_self_eq_zero.mp h)
  have hc : c * ⟪u, u⟫_ℂ = ⟪u, v.fst⟫_ℂ := div_mul_cancel₀ _ hden
  have hmin := (scalar_minimum a b hab).1 c
  change a * b / (a + b) ≤ trialEnergy u z v
  by_cases hc₀ : c = 0
  · rw [hc₀, zero_mul, eq_comm] at hc
    have he : ‖u - v.fst‖ ^ 2 = ‖u‖ ^ 2 + ‖v.fst‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), hc, map_zero]
      ring
    have ha : a ≤ trialEnergy u z v := by
      rw [trialEnergy, he, mul_add]
      dsimp only [a]
      linarith [sq_nonneg ‖v.snd‖, mul_nonneg hz.le (sq_nonneg ‖v.fst‖)]
    exact (hmin.trans (by simp [hc₀])).trans ha
  · let w : Trial ν := c⁻¹ • v
    have hw : w ∈ gradGraph ν := (gradGraph ν).smul_mem _ hv
    have ho : ⟪u, w.fst - u⟫_ℂ = 0 := by
      rw [inner_sub_right]
      change ⟪u, c⁻¹ • v.fst⟫_ℂ - ⟪u, u⟫_ℂ = 0
      rw [inner_smul_right, ← hc, ← mul_assoc, inv_mul_cancel₀ hc₀, one_mul, sub_self]
    have hmul : c • w = v := by
      change c • (c⁻¹ • v) = v
      rw [smul_smul, mul_inv_cancel₀ hc₀, one_smul]
    have he : b ≤ trialEnergy u z w := hb.trans_le (mobility_le_trial hX hz.le w hw ho)
    apply hmin.trans
    rw [← hmul, scaled_trial_energy u z w ho c]
    exact add_le_add (mul_le_mul_of_nonneg_left he (sq_nonneg ‖c‖)) le_rfl

private theorem mobility_positive (p v : Trial ν) {z : ℝ} (hz : 0 < z)
    (hp : p ∈ gradGraph ν) (hv : v ∈ gradGraph ν) (hd : p.snd ≠ 0)
    (hclosed : ∀ d, WithLp.toLp 2 ((0 : FunL2 ν), d) ∈ gradGraph ν → d = 0) :
    0 < trialEnergy p.fst z v := by
  unfold trialEnergy
  by_contra! hnonpos
  have hA : ‖v.snd‖ = 0 := by
    by_contra h
    exact (not_lt_of_ge hnonpos) (add_pos_of_pos_of_nonneg
      (sq_pos_of_ne_zero h) (mul_nonneg hz.le (sq_nonneg _)))
  have hB : ‖p.fst - v.fst‖ = 0 := by
    by_contra h
    exact (not_lt_of_ge hnonpos) (add_pos_of_nonneg_of_pos
      (sq_nonneg _) (mul_pos hz (sq_pos_of_ne_zero h)))
  have he : p.fst = v.fst := sub_eq_zero.mp (norm_eq_zero.mp hB)
  have hmem := (gradGraph ν).sub_mem hp hv
  change WithLp.toLp 2 (p.fst - v.fst, p.snd - v.snd) ∈ gradGraph ν at hmem
  rw [he, sub_self, norm_eq_zero.mp hA, sub_zero] at hmem
  exact hd (hclosed p.snd hmem)

private theorem responseReciprocal.{u} : FormCalc.ResponseReciprocal.Stmt.{u} := by
  intro ι _ n ν p hclosed hp hu hd X hX z hz
  obtain ⟨⟨v, hv, hresponse⟩, w, hw, ho, hmobility⟩ :=
    ResponseMinima.proof ν p hp X hX z hz
  rw [integral_norm_sub v.fst hX] at hresponse
  rw [integral_orthogonality w.fst hX] at ho
  let a := z * ‖p.fst‖ ^ 2
  let b := mobilityMin ν X z
  have he : b = trialEnergy p.fst z w := hmobility.trans (mobility_trial_energy hX z w)
  have ha : 0 < a := mul_pos hz (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu))
  have hb : 0 < b := he.symm ▸ mobility_positive p w hz hp hw hd hclosed
  have hab := add_pos ha hb
  have hmin : responseMin ν X z = a * b / (a + b) := by
    apply le_antisymm
    · let c : ℂ := (a / (a + b) : ℝ)
      calc
        _ ≤ trialEnergy p.fst z (c • w) :=
          response_le_trial hX hz.le _ ((gradGraph ν).smul_mem c hw)
        _ = ‖c‖ ^ 2 * b + a * ‖1 - c‖ ^ 2 := by
          rw [scaled_trial_energy p.fst z w ho c, ← he]
        _ = _ := (scalar_minimum a b hab).2
    · rw [hresponse]
      exact trial_lower_bound p.fst hX hu hz v hv rfl hab
  refine ⟨hmin.symm ▸ div_pos (mul_pos ha hb) hab, hb, ?_⟩
  change (responseMin ν X z)⁻¹ = a⁻¹ + b⁻¹
  rw [hmin]
  field_simp [ha.ne', hb.ne', hab.ne']
  ring

end Reciprocal

end FormCalc.Response

open FormCalc.Response

/-- The graph resolvent attains the response minimum and gives both of its values. -/
theorem FormCalc.ResponseForms.proof : FormCalc.ResponseForms.Stmt := by
  intro ι _ _ _ n ν _ X hX T hT z hz m F DF
  let u := hX.toLp X
  obtain ⟨J₀, J₁, hJ₀, _, hgraph, _, _⟩ := LinkGradient.proof ι n ν
  have hclass := function_class_eq J₀ u hX.coeFn_toLp (hJ₀ u)
  have hs := Real.sqrt_pos.2 hz
  have hsz := Real.sq_sqrt hz.le
  obtain ⟨hmem, hval⟩ := response_at_projection X u hX.coeFn_toLp J₀ J₁ hgraph hs hsz
  rw [hclass] at hmem hval
  refine ⟨hmem, hval, hval.trans (response_pairing (funCls ν X) hs hsz), ?_⟩
  exact hval.trans (response_hodge_value (funCls ν X) T hT hs hsz)

/-- The response and constrained mobility satisfy the reciprocal identity. -/
theorem FormCalc.ResponseReciprocal.proof : FormCalc.ResponseReciprocal.Stmt :=
  responseReciprocal

end SigmaModel
