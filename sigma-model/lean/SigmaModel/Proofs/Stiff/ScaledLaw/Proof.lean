module

public import SigmaModel.Statements.Stiff.ScaledParts
public import SigmaModel.Proofs.Stiff.ScaledLaw.Moments
public import SigmaModel.Proofs.Stiff.ScaledLaw.Reparam
import SigmaModel.Proofs.Stiff.RegularFamily.Main
import SigmaModel.Proofs.Stiff.RegularFamily.Coordinates
import SigmaModel.Proofs.Stiff.RegularJetEstimate.Charts
import SigmaModel.Proofs.Stiff.Convexity.Primitives
import SigmaModel.Proofs.Compact.Profiles.PassProfile
import SigmaModel.Proofs.Compact.PassExtension.Rotation

/-!
# `ScaledLaw` (P2:L2714–2716)
The scaled potentials form a family near the pole, obtained from `RegularFamily` at the constant
field by the pole chart of the coarse field and the scaling `z = y / √b`. The potential at the
constant field is even, by the reflection through the pole, so the moments of its coordinates
follow from the convexity constant `cstar / L^2` alone. The bound is fixed before the centre
constants and the radii.
-/

public section

open MeasureTheory Set SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred
open SigmaModel.RegularJetEstimate
open scoped ENNReal NNReal

namespace SigmaModel.ScaledLaw

variable {g : Grid} {d : ℕ}

/-- At the constant field the potential is even: the reflection through the pole changes the
sign of the coordinates and fixes the coarse field. -/
theorem poleW_even (D : ConditionalData g d) {c B a : ℝ} (hP : D.Precision c B a)
    (hτ : 0 < D.tests.τ) (hτ1 : D.tests.τ < 1)
    (hrot : ∀ r : Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1), ∀ q ∈ chart D.tests.τ,
      D.incoming.U (rotConfig r q) = D.incoming.U q)
    (z : EuclidCoords g.X d) :
    D.W (fun _ => poleSpin d) (poleFrame d g.X) (-z) =
      D.W (fun _ => poleSpin d) (poleFrame d g.X) z := by
  set u : g.X → Amb d := fun x => cutCoord D.trunc D.tests.τ (euclidSite z x) with hu
  have hsite (x : g.X) : euclidSite (-z) x = -euclidSite z x := rfl
  have hcut (x : g.X) : cutCoord D.trunc D.tests.τ (euclidSite (-z) x) = -u x := by
    rw [hsite, hu]
    simp only [cutCoord, norm_neg, smul_neg]
  have hquad (f : g.X → Amb d) :
      D.quad (poleFrame d g.X) (fun x => -f x) = D.quad (poleFrame d g.X) f := by
    have hE (x : g.X) (w : Amb d) : poleFrame d g.X x (-w) = -poleFrame d g.X x w :=
      (poleEmbed d).map_neg w
    simp only [ConditionalData.quad, hE, inner_neg_neg]
  have hq (w : EuclidCoords g.X d) (x : g.X) :
      D.q (fun _ => poleSpin d) (poleFrame d g.X) w x =
        driftChart (cutCoord D.trunc D.tests.τ (euclidSite w x)) := by
    rw [driftChart_eq_pole]
    unfold ConditionalData.q spinAt
    rw [pred_pole D hP]
    rfl
  have hsmall (x : g.X) : ‖u x‖ ≤ D.tests.τ / 16 :=
    ConditionalConvexity.norm_cut_le D.trunc hτ (euclidSite z x)
  have hu1 (x : g.X) : ‖u x‖ ≤ 1 := by linarith [hsmall x]
  have hn (x : g.X) : ‖driftChart (u x)‖ = 1 := norm_driftChart (hu1 x)
  have h0 (x : g.X) : driftChart (u x) ≠ 0 := by
    intro h
    have h1 := hn x
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  have h0' (x : g.X) : flip d (driftChart (u x)) ≠ 0 := by
    intro h
    exact h0 x ((flip d).injective (h.trans (map_zero _).symm))
  set q₀ : Config g.X (d+1) := fun x => unitSpin (driftChart (u x)) (h0 x) with hq₀
  have hval (x : g.X) : (q₀ x : Amb (d+1)) = driftChart (u x) := by
    change hat (driftChart (u x)) = _
    rw [hat, hn, inv_one, one_smul]
  have hmem : q₀ ∈ chart D.tests.τ := by
    intro e
    have h1 (x : g.X) : ‖driftChart (u x) - pole d‖ ≤ D.tests.τ / 8 := by
      linarith [norm_driftChart_sub_le (hu1 x), hsmall x]
    unfold chord
    rw [hval, hval]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (pole d) _).trans_lt ?_
    rw [norm_sub_rev (pole d)]
    exact (add_le_add (h1 _) (h1 _)).trans_lt (by linarith)
  have hflip : (fun x => unitSpin (flip d (driftChart (u x))) (h0' x)) = rotConfig (flip d) q₀ := by
    funext x
    apply Subtype.ext
    change hat (flip d (driftChart (u x))) = flip d (hat (driftChart (u x)))
    exact hat_flip _
  have hpole : rotConfig (flip d) (fun _ : g.Y => poleSpin d) = fun _ => poleSpin d := by
    funext y
    apply Subtype.ext
    exact flip_pole (d := d)
  have hW : g.Wzero D.φ (rotConfig (flip d) q₀) (fun _ => poleSpin d) =
      g.Wzero D.φ q₀ (fun _ => poleSpin d) := by
    conv_lhs => rw [← hpole]
    simp only [Grid.Wzero, CompactPass.noise_rotate]
  have hqz : D.q (fun _ => poleSpin d) (poleFrame d g.X) z = fun x => driftChart (u x) :=
    funext fun x => hq z x
  have hqn : D.q (fun _ => poleSpin d) (poleFrame d g.X) (-z) =
      fun x => flip d (driftChart (u x)) := by
    funext x
    rw [hq, hcut, flip_driftChart]
  have hfirst : normalizedExtension
        (fun q => D.incoming.U q + g.Wzero D.φ q (fun _ => poleSpin d))
        (D.q (fun _ => poleSpin d) (poleFrame d g.X) (-z)) =
      normalizedExtension (fun q => D.incoming.U q + g.Wzero D.φ q (fun _ => poleSpin d))
        (D.q (fun _ => poleSpin d) (poleFrame d g.X) z) := by
    rw [hqz, hqn]
    unfold normalizedExtension
    rw [dite_eq_left h0', dite_eq_left h0, hflip]
    exact congrArg₂ (· + ·) (hrot _ _ hmem) hW
  have he : euclidSite (-z) = fun x => -euclidSite z x := funext hsite
  have hc : (fun x => cutCoord D.trunc D.tests.τ (euclidSite (-z) x)) = fun x => -u x :=
    funext hcut
  have h2 : D.quad (poleFrame d g.X) (euclidSite (-z)) =
      D.quad (poleFrame d g.X) (euclidSite z) := by rw [he, hquad]
  have h3 : D.quad (poleFrame d g.X)
        (fun x => cutCoord D.trunc D.tests.τ (euclidSite (-z) x)) =
      D.quad (poleFrame d g.X) u := by rw [hc, hquad]
  have h4 : (∑ x, Real.log (1 - ‖cutCoord D.trunc D.tests.τ (euclidSite (-z) x)‖^2)) =
      ∑ x, Real.log (1 - ‖u x‖^2) :=
    Finset.sum_congr rfl fun x _ => by rw [hcut, norm_neg]
  unfold ConditionalData.W
  dsimp only
  rw [hfirst, h2, h3, h4]

/-- A Euclidean family of the potential near the constant field gives a Euclidean family of the
scaled potential near zero, with the same convexity constant. -/
theorem scaled_family (D : ConditionalData g d) (hb : 0 < D.b)
    {U : Set (g.Y × Fin (d+1) → ℝ)} {γ : ℝ}
    (hU : fieldCoord (fun _ : g.Y => poleSpin d) ∈ U)
    (hF : EuclidFamily U (D.ambientFamily (fun _ => poleSpin d) (poleFrame d g.X) none) γ) :
    ∃ V : Set (g.Y × Fin d → ℝ), EuclidFamily V D.scaledW γ ∧ 0 ∈ V := by
  set s := (Real.sqrt D.b)⁻¹ with hs
  have hs0 : s ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr hb)
  have hbs : D.b * s^2 = 1 := by
    rw [hs, inv_pow, Real.sq_sqrt hb.le, mul_inv_cancel₀ hb.ne']
  set φ : (g.Y × Fin d → ℝ) → (g.Y × Fin (d+1) → ℝ) := fun θ =>
    RegularFamily.flatMap g.Y (d+1) (fun y => driftChart (s • coordField θ y)) with hφ
  let L (y : g.Y) : (g.Y × Fin d → ℝ) →L[ℝ] Amb d :=
    s • (ContinuousLinearMap.proj y).comp (RegularFamily.coarseMap g.Y d)
  have hL (y : g.Y) (θ : g.Y × Fin d → ℝ) : L y θ = s • coordField θ y := rfl
  set V₀ : Set (g.Y × Fin d → ℝ) := ⋂ y, {θ | ‖L y θ‖ < 1} with hV₀
  have hV₀o : IsOpen V₀ :=
    isOpen_iInter_of_finite fun y => isOpen_lt (L y).continuous.norm continuous_const
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) φ V₀ := by
    intro θ hθ
    refine ContDiffAt.contDiffWithinAt ?_
    have h : ContDiffAt ℝ (⊤ : ℕ∞) (fun θ => fun y => driftChart (L y θ)) θ := by
      refine contDiffAt_pi.mpr fun y => ?_
      have hy : ‖L y θ‖ < 1 := mem_iInter.mp hθ y
      exact (contDiffAt_driftChart hy).comp θ (L y).contDiff.contDiffAt
    exact (RegularFamily.flatMap g.Y (d+1)).contDiff.contDiffAt.comp θ h
  set V := V₀ ∩ φ ⁻¹' U with hV
  have hVo : IsOpen V := hsm.continuousOn.isOpen_inter_preimage hV₀o hF.1.1
  have hL0 (y : g.Y) : s • coordField (0 : g.Y × Fin d → ℝ) y = 0 := by
    rw [← hL, map_zero]
  have hφ0 : φ 0 = fieldCoord (fun _ : g.Y => poleSpin d) := by
    funext k
    change driftChart (s • coordField (0 : g.Y × Fin d → ℝ) k.1) k.2 = _
    rw [hL0, driftChart_zero]
    rfl
  have h0 : (0 : g.Y × Fin d → ℝ) ∈ V := by
    refine ⟨mem_iInter.mpr fun y => ?_, ?_⟩
    · change ‖L y 0‖ < 1
      rw [map_zero, norm_zero]
      exact one_pos
    · change φ 0 ∈ U
      rw [hφ0]
      exact hU
  have h := family_reparam hF hVo (hsm.mono inter_subset_left) (fun θ hθ => hθ.2) hb hs0
    (D.poleW 0 0)
  rw [hbs, one_mul] at h
  exact ⟨V, h, h0⟩

/-- The scaled potential at the constant field is even. -/
theorem scaledW_even (D : ConditionalData g d) {c B a : ℝ} (hP : D.Precision c B a)
    (hτ : 0 < D.tests.τ) (hτ1 : D.tests.τ < 1)
    (hrot : ∀ r : Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1), ∀ q ∈ chart D.tests.τ,
      D.incoming.U (rotConfig r q) = D.incoming.U q)
    (y : EuclidCoords g.X d) : D.scaledW 0 (-y) = D.scaledW 0 y := by
  have hpole (z : EuclidCoords g.X d) :
      D.poleW ((Real.sqrt D.b)⁻¹ • coordField (0 : g.Y × Fin d → ℝ)) z =
        D.W (fun _ => poleSpin d) (poleFrame d g.X) z := by
    rw [← congrFun (ambientFamily_pole D hP) z]
    have h : (fun Y : g.Y => driftChart
          (((Real.sqrt D.b)⁻¹ • coordField (0 : g.Y × Fin d → ℝ)) Y)) =
        coordField (fieldCoord (fun _ : g.Y => poleSpin d)) := by
      funext Y
      have h0 : ((Real.sqrt D.b)⁻¹ • coordField (0 : g.Y × Fin d → ℝ)) Y = 0 := by
        change (Real.sqrt D.b)⁻¹ • RegularFamily.coarseMap g.Y d 0 Y = 0
        rw [map_zero, Pi.zero_apply, smul_zero]
      rw [h0, driftChart_zero]
      rfl
    unfold ConditionalData.poleW ConditionalData.ambientFamily
    rw [h]
  unfold ConditionalData.scaledW
  dsimp only
  rw [hpole, hpole, smul_neg, poleW_even D hP hτ hτ1 hrot]

end SigmaModel.ScaledLaw

namespace SigmaModel

open SigmaModel.ScaledLaw

/-- P2:L2714–2716. The scaled potentials form a family near the pole, and the coordinates of the
scaled law have moments bounded before the centre constants and the radii. -/
theorem ScaledLaw.proof : ScaledLaw.Stmt := by
  intro d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨cstar, hcstar, H⟩ :=
    RegularFamily.proof d hd φ hφ c B a vh hc hB ha hvh trunc radial
  intro csp hcsp
  obtain ⟨L₀, hL₀, H⟩ := H csp hcsp
  refine ⟨L₀, hL₀, fun L hL h8 p₁ _ => ?_⟩
  have hLpos : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hγ : 0 < cstar / (L:ℝ)^2 := div_pos hcstar (pow_pos hLpos 2)
  obtain ⟨Λ, hΛ, hmom⟩ := coordinate_lp_bound _ hγ p₁
  refine ⟨Λ, hΛ, fun M hM M' p hM' hp Cc ac hCc hac => ?_⟩
  obtain ⟨τ₀, σ₀, hτ₀, hτ₁, hσ₀, hσ₁, H⟩ := H L hL h8 M hM M' p Cc ac hM' hp hCc hac
  refine ⟨τ₀, σ₀, hτ₀, hτ₁, hσ₀, hσ₁, fun tests htests hrad j Ader Ch ch hCh hch => ?_⟩
  have hσ : 0 < tests.σ := hrad.2.2.1
  obtain ⟨penCut⟩ := CompactPassProfileExists.proof (2*tests.σ^2) (4*tests.σ^2)
    (by nlinarith [sq_pos_of_pos hσ])
  obtain ⟨wallCut⟩ := CompactPassProfileExists.proof 1 2 (by norm_num)
  obtain ⟨b₀, hb₀, N₀, _, H⟩ := H tests htests hrad penCut wallCut j Ader Ch ch hCh hch
  refine ⟨b₀, hb₀, fun g hg D hφD htD htr hrd hb hin => ?_⟩
  subst htD
  let D' : ConditionalData g d := { D with penCut := penCut, wallCut := wallCut }
  have hfam := H g hg D' hφD rfl htr hrd HEq.rfl rfl hb hin
  obtain ⟨_, _, _, hP, _, hstep, _⟩ := hin
  have hτ : 0 < D.tests.τ := hrad.1
  have hτ1 : D.tests.τ < 1 := lt_of_le_of_lt hrad.2.1 hτ₁
  have hbpos : 0 < D.b := lt_of_lt_of_le one_pos (hb₀.trans hb)
  obtain ⟨⟨U, hU, hF⟩, _⟩ := hfam (fun _ => poleSpin d) (pole_mem_chart (by linarith))
    (poleFrame d g.X) (isFrame_pole D' hP) none (fun _ h => by simp at h)
  obtain ⟨V, hV, h0⟩ := scaled_family D hbpos hU hF
  refine ⟨⟨V, _, hV, h0⟩, fun i => ?_⟩
  exact hmom d (D.scaledW 0) (hV.2.1 0 h0)
    (scaledW_even D hP hτ hτ1 hstep.2.1) i

end SigmaModel
