module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import YMFlow.M2.Proofs.HSForm.PartD
public import YMFlow.Lib.Haar.PB1
public import YMFlow.M2.Proofs.HSForm.Closed
import YMFlow.Lib.Haar.Haar02
import YMFlow.Lib.Haar.XU1
import YMFlow.Lib.Haar.Haar05
import YMFlow.Lib.Haar.PB2
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.Resolvent.Resolvent03
import YMFlow.Lib.Taylor.Taylor26

/-!
# Part (e) of x.hsform: the inverse of the Helffer–Sjöstrand operator

The triples `(𝖷, ∂*𝖷, d𝖷)` form a closed subspace `S` of `L²(μ; ℝ^J)` (part (a)); the form
`B(u, v) = E[g g' + ⟨G, G'⟩]` is coercive on `S` (part (c)). Lax–Milgram gives `H⁻¹𝖸`; coercivity
gives its uniqueness.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory

namespace YMFlow.M2.Proofs.HSForm

open YMFlow

variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## Reconstruction of a triple from its coordinates -/

/-! ## The subspace of the triples -/

/-! ## The bilinear form -/

omit [DecidableEq ι] in
theorem twoInner_sub_left (G G' G'' : HS.TwoForm ι N) :
    HS.twoInner (G - G') G'' = HS.twoInner G G'' - HS.twoInner G' G'' := by
  simp only [HS.twoInner, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

omit [DecidableEq ι] in
theorem integrable_twoInner {μ : Measure (ι → SU N)} {G G' : (ι → SU N) → HS.TwoForm ι N}
    (hG : MemLp G 2 μ) (hG' : MemLp G' 2 μ) :
    Integrable (fun U => HS.twoInner (G U) (G' U)) μ := by
  unfold HS.twoInner
  exact (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    Lib.Haar.integrable_mul_L2 (Lib.Haar.memLp_twoForm hG a b) (Lib.Haar.memLp_twoForm hG' a b)).const_mul _

/-! ## Coercivity -/

/-! ## Existence and uniqueness -/

theorem exists_inverse {μ : Measure (ι → SU N)} (hμ : HS.IsLaw μ) {Y : (ι → SU N) → (ι → Lie N)}
    (hY : MemLp Y 2 μ) : ∃ X, HS.IsInverse μ Y X := by
  haveI := hμ.1
  obtain ⟨d⟩ := Lib.Haar.IsLaw.data hμ
  haveI : CompleteSpace (Lib.Haar.Ssub μ) := (Lib.Haar.isClosed_Sset hμ).completeSpace_coe
  have hcoer := Lib.Haar.coercive_S hμ
  set y0 : Lp (Lib.Haar.Fx ι N) 2 μ := (Lib.Haar.memLp_emb hY MemLp.zero MemLp.zero).toLp (Lib.Haar.emb Y 0 0)
  set ℓ : StrongDual ℝ (Lib.Haar.Ssub μ) := (innerSL ℝ y0).comp (Lib.Haar.Ssub μ).subtypeL
  set y : Lib.Haar.Ssub μ := (InnerProductSpace.toDual ℝ (Lib.Haar.Ssub μ)).symm ℓ
  set x : Lib.Haar.Ssub μ := hcoer.continuousLinearEquivOfBilin.symm y
  have hx : ∀ w : Lib.Haar.Ssub μ, Lib.Haar.BS μ x w = ⟪y0, (w : Lp (Lib.Haar.Fx ι N) 2 μ)⟫ := fun w => by
    rw [← hcoer.continuousLinearEquivOfBilin_apply, ContinuousLinearEquiv.apply_symm_apply,
      InnerProductSpace.toDual_symm_apply]
    rfl
  obtain ⟨X, g, G, hm, hd, he, hG, hxu⟩ := x.2
  refine ⟨X, hμ, hY, ⟨hm, hd.1, ⟨g, hd⟩, ⟨G, he, hG⟩⟩,
    fun Z hZ gX GX gZ GZ hdX heX hGX hdZ heZ hGZ => ?_⟩
  set w : Lp (Lib.Haar.Fx ι N) 2 μ := (Lib.Haar.memLp_emb hZ.2.1 hdZ.2.1 hGZ).toLp (Lib.Haar.emb Z gZ GZ)
  have hw : w ∈ Lib.Haar.Ssub μ := ⟨Z, gZ, GZ, hZ.1, hdZ, heZ, hGZ, MemLp.coeFn_toLp _⟩
  have h1 := hx ⟨w, hw⟩
  rw [Lib.Haar.BS_apply, Lib.Haar.Bfull_emb hxu (MemLp.coeFn_toLp _),
    Lib.Haar.inner_Lp_emb (MemLp.coeFn_toLp _) (MemLp.coeFn_toLp _)] at h1
  have hgX : g =ᵐ[μ] gX := Lib.Haar.div_unique hd hdX
  have hGX' : G =ᵐ[μ] GX := d.ae_iff.2 (Lib.Haar.ext_unique he heX (d.memLp_haar hG) (d.memLp_haar hGX))
  calc ∫ U, (gX U * gZ U + HS.twoInner (GX U) (GZ U)) ∂μ
      = ∫ U, (g U * gZ U + HS.twoInner (G U) (GZ U)) ∂μ :=
        integral_congr_ae (by filter_upwards [hgX, hGX'] with U h1 h2; rw [h1, h2])
    _ = ∫ U, ⟪Lib.Haar.emb Y 0 0 U, Lib.Haar.emb Z gZ GZ U⟫ ∂μ := h1
    _ = ∫ U, ∑ e, inner ℝ (Y U e) (Z U e) ∂μ :=
        integral_congr_ae (Eventually.of_forall fun U => by
          dsimp only
          rw [Lib.Haar.inner_emb, Lib.Haar.inner_recon]
          simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero])

theorem inverse_unique {μ : Measure (ι → SU N)} (hμ : HS.IsLaw μ)
    {Y X X' : (ι → SU N) → (ι → Lie N)} (h : HS.IsInverse μ Y X) (h' : HS.IsInverse μ Y X') :
    X =ᵐ[μ] X' := by
  haveI := hμ.1
  obtain ⟨c, hc, hb⟩ := Lib.Haar.coer_bound hμ
  obtain ⟨-, -, ⟨hm, hX2, ⟨g, hd⟩, ⟨G, he, hG⟩⟩, hI⟩ := h
  obtain ⟨-, -, ⟨hm', hX2', ⟨g', hd'⟩, ⟨G', he', hG'⟩⟩, hI'⟩ := h'
  have hdZ := Lib.Taylor.isDiv_sub hd hd'
  have heZ := Lib.Taylor.isExt_sub he he'
  have hGZ := hG.sub hG'
  have hZ : HS.InFd μ (X - X') := ⟨hm.sub hm', hX2.sub hX2', ⟨g - g', hdZ⟩, ⟨G - G', heZ, hGZ⟩⟩
  have e1 := hI (X - X') hZ g G (g - g') (G - G') hd he hG hdZ heZ hGZ
  have e2 := hI' (X - X') hZ g' G' (g - g') (G - G') hd' he' hG' hdZ heZ hGZ
  have I1 : Integrable (fun U => g U * (g - g') U + HS.twoInner (G U) ((G - G') U)) μ :=
    (Lib.Haar.integrable_mul_L2 hd.2.1 hdZ.2.1).add (integrable_twoInner hG hGZ)
  have I2 : Integrable (fun U => g' U * (g - g') U + HS.twoInner (G' U) ((G - G') U)) μ :=
    (Lib.Haar.integrable_mul_L2 hd'.2.1 hdZ.2.1).add (integrable_twoInner hG' hGZ)
  have hzero : ∫ U, ((g - g') U ^ 2 + HS.twoNormSq ((G - G') U)) ∂μ = 0 := by
    have hp : ∀ U, (g - g') U ^ 2 + HS.twoNormSq ((G - G') U) =
        (g U * (g - g') U + HS.twoInner (G U) ((G - G') U)) -
          (g' U * (g - g') U + HS.twoInner (G' U) ((G - G') U)) := fun U => by
      rw [← Lib.Haar.twoInner_self, show (G - G') U = G U - G' U from rfl, twoInner_sub_left]
      simp only [Pi.sub_apply]
      ring
    simp_rw [hp]
    rw [integral_sub I1 I2, e1, e2, sub_self]
  have h1 := hb (X - X') (g - g') (G - G') (hm.sub hm') hdZ heZ hGZ
  rw [hzero] at h1
  have hP : ∫ U, HS.vNormSq ((X - X') U) ∂μ = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hc)
      (integral_nonneg fun U => Lib.Misc.vNormSq_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun U => Lib.Misc.vNormSq_nonneg ((X - X') U))
    (Lib.Haar.integrable_vNormSq (hX2.sub hX2'))).1 hP
  filter_upwards [hae] with U hU
  exact sub_eq_zero.1 (Lib.Resolvent.vNormSq_eq_zero hU)

/-- **Part (e)**. -/
theorem inverse_part (N : ℕ) : _root_.YMFlow.M2.HSForm.Inverse N :=
  fun _ _ _ _ hμ _ hY => ⟨exists_inverse hμ hY, fun _ _ h h' => inverse_unique hμ h h'⟩

end YMFlow.M2.Proofs.HSForm
