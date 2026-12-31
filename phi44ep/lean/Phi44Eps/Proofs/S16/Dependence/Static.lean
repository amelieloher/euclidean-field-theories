module

public import Phi44Eps.Statements.S16.Size
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.Mobility.Kernel
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S16.MobilityBounds.Covariance
import Phi44Eps.Proofs.S16.MobilityBounds.Moments
import Phi44Eps.Proofs.S16.MobilityBounds.Positive
import Phi44Eps.Proofs.S16.MobilityBounds.Setting
import Phi44Eps.Proofs.S16.Size.Laws
import Phi44Eps.Proofs.S16.Size.Linear
import Phi44Eps.Proofs.S16.Dependence.Weights

/-!
# The static bounds for Lemma 16.12

Paper `paper/phi44eps.tex`, lines 6676 and 6685–6689. The bounds that the proof uses, with one constant (`staticBounds`):
* the smoothed mobility `K_ρ^{1/2} Ξ_ρ K_ρ^{1/2}` is at most `C ρ^{α-3} e_ρ`;
* `K_ρ^{1/2} (θ⁻¹ + Σ_ρ G_ρ) f ≤ C ρ^{α-3} e_ρ * f` for `f ≥ 0`. By Lemma 16.1(ii) the left side is at most `C K_ρ^{1/2} Σ_ρ (θ⁻¹ + Σ_ρ G_ρ) f = C K_ρ^{1/2} Ξ_ρ f`, and Lemma 16.1(iv) applies;
* the fourth moment of the centred `X̃_x`, from the remark after Lemma 16.2.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Matrix Topology

namespace Phi44Eps.Proofs.Dependence

open MobilityBounds (IsConv)

/-- The statement for one exponent `m` of a statement about all moments. -/
theorem forObsSettings_of_moments {P : (c₁ C : ℝ) → ObsModel → (gbar Rmax : ℝ) → Prop} {Q : (c₁ : ℝ) → (C : ℝ → ℝ) → ObsModel → (gbar Rmax : ℝ) → Prop} (m : ℝ)
    (h : ForObsSettingsMoments Q) (hQ : ∀ c₁ C M gbar Rmax, Q c₁ C M gbar Rmax → P c₁ (C m) M gbar Rmax) : ForObsSettings P := fun K => by
  filter_upwards [h K] with c₁ ⟨C, hC, g₀, hg₀, H⟩
  refine ⟨C m, hC m, g₀, hg₀, ?_⟩
  filter_upwards [H] with Rs ⟨ε₀, hε₀, H⟩
  exact ⟨ε₀, hε₀, fun M gb Rm h1 h2 => hQ _ _ _ _ _ (H M gb Rm h1 h2)⟩

/-- The static bounds at the length `ρ`. -/
@[expose] def StaticBounds (c₁ C : ℝ) (M : ObsModel) (Rmax : ℝ) : Prop :=
  ∀ ρ : ℝ, 4 * M.s₀ ≤ ρ → ρ ≤ Rmax →
    (∀ x y, (M.smooth ρ * M.xi (.ofReal ρ) * M.smooth ρ) x y ≤ C * ρ ^ (M.α - 3) * decayWeight c₁ ρ (x - y)) ∧
    (∀ (f : M.Fld), 0 ≤ f → ∀ x, (M.smooth ρ *ᵥ ((M.θ⁻¹ • (1 : M.Mat) + M.mobility (.ofReal ρ) * M.cov (.ofReal ρ)) *ᵥ f)) x ≤
      C * ρ ^ (M.α - 3) * ∑ z, decayWeight c₁ ρ (x - z) * f z) ∧
    ∀ (h : M.Fld) (x : TorusSite M.N), eLpNorm (M.centred (.ofReal ρ) h (M.smooth ρ *ᵥ Pi.single x 1)) 4 (M.etaLaw (.ofReal ρ) h) ≤ .ofReal (C * ρ ^ (-((3 - M.α) / 2)))

private theorem kernelBounds : ForObsSettings fun c₁ C M _ Rmax => ∀ ρ : ℝ, 4 * M.s₀ ≤ ρ → ρ ≤ Rmax →
    (∀ x y, (M.smooth ρ * M.xi (.ofReal ρ) * M.smooth ρ) x y ≤ C * ρ ^ (M.α - 3) * decayWeight c₁ ρ (x - y)) ∧
    ∀ (f : M.Fld), 0 ≤ f → ∀ x, (M.smooth ρ *ᵥ ((M.θ⁻¹ • (1 : M.Mat) + M.mobility (.ofReal ρ) * M.cov (.ofReal ρ)) *ᵥ f)) x ≤
      C * ρ ^ (M.α - 3) * ∑ z, decayWeight c₁ ρ (x - z) * f z := by
  refine MobilityBounds.forObsSettings_of obsMobilityPositive obsMobilityCovariance fun c₁ A X hc _ hA hX => ?_
  refine ⟨X + A * X, by positivity, fun M _ Rmax hM hs2 _ hpos hcov ρ hρ hR => ?_⟩
  have h0 := hM.s₀_pos
  have hρ0 : 0 < ρ := by linarith
  have hlt : ENNReal.ofReal M.s₀ < ENNReal.ofReal ρ := (ENNReal.ofReal_lt_ofReal_iff hρ0).2 (by linarith)
  have hRp : 0 < ENNReal.ofReal ρ := ENNReal.ofReal_pos.2 hρ0
  obtain ⟨x0, -, x2⟩ := hcov ρ (by linarith) hR
  have cG := MobilityBounds.isConv_cov M (.ofReal ρ)
  have cB := MobilityBounds.isConv_mobility M (.ofReal ρ)
  have cX : IsConv (M.xi (.ofReal ρ)) := (cB.smul _).add ((cB.mul cG).mul cB)
  have cK : IsConv (M.smooth ρ) := MobilityBounds.isConv_heat _
  have hK0 (x y : TorusSite M.N) : 0 ≤ M.smooth ρ x y := MobilityBounds.heat_nonneg (by positivity) x y
  have hX0 (x y : TorusSite M.N) : 0 ≤ M.xi (.ofReal ρ) x y := by rw [cX]; exact x0 _
  have hKX (x y : TorusSite M.N) : 0 ≤ (M.smooth ρ * M.xi (.ofReal ρ)) x y := Finset.sum_nonneg fun z _ => mul_nonneg (hK0 x z) (hX0 z y)
  have hKXK (x y : TorusSite M.N) : 0 ≤ (M.smooth ρ * M.xi (.ofReal ρ) * M.smooth ρ) x y := Finset.sum_nonneg fun z _ => mul_nonneg (hKX x z) (hK0 z y)
  have hq : 0 < ρ ^ (M.α - 3) := Real.rpow_pos_of_pos hρ0 _
  have hw (x : TorusSite M.N) : decayWeight (4 * c₁) ρ x ≤ decayWeight c₁ ρ x := decayWeight_anti (by linarith) hρ0.le x
  have hb (x : TorusSite M.N) : (M.smooth ρ * M.xi (.ofReal ρ)) x 0 + (M.smooth ρ * M.xi (.ofReal ρ) * M.smooth ρ) x 0 ≤ X * ρ ^ (M.α - 3) * decayWeight c₁ ρ x :=
    (x2 x).trans (mul_le_mul_of_nonneg_left (hw x) (by positivity))
  refine ⟨fun x y => ?_, fun f hf x => ?_⟩
  · rw [(cK.mul cX).mul cK x y]
    have h1 := hb (x - y)
    have h2 := hKX (x - y) 0
    have h3 : X * ρ ^ (M.α - 3) * decayWeight c₁ ρ (x - y) ≤ (X + A * X) * ρ ^ (M.α - 3) * decayWeight c₁ ρ (x - y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hq.le) (decayWeight_pos _ _ _).le
    linarith
  · set T : M.Mat := M.θ⁻¹ • (1 : M.Mat) + M.mobility (.ofReal ρ) * M.cov (.ofReal ρ) with hT
    have hθ := ObsLaws.θ_pos hM
    have hT0 (x y : TorusSite M.N) : 0 ≤ T x y := by
      refine add_nonneg (mul_nonneg (inv_nonneg.2 hθ.le) ?_)
        (Finset.sum_nonneg fun z _ => mul_nonneg (MobilityBounds.mobility_nonneg hM hlt x z) (NaturalSize.cov_nonneg hM hRp z y))
      rw [Matrix.one_apply]
      split_ifs <;> norm_num
    have hTf : 0 ≤ T *ᵥ f := fun x => Finset.sum_nonneg fun y _ => mul_nonneg (hT0 x y) (hf y)
    have h1 := hpos (.ofReal ρ) ρ (T *ᵥ f) (ENNReal.ofReal_le_ofReal (by linarith)) (by linarith) hTf x
    have e : M.mobility (.ofReal ρ) * T = M.xi (.ofReal ρ) := by
      rw [hT, mul_add, Matrix.mul_smul, mul_one, ObsModel.xi, mul_assoc, (cB.commute cG).eq]
    have h2 : (M.smooth ρ *ᵥ (M.mobility (.ofReal ρ) *ᵥ (T *ᵥ f))) x = ∑ z, (M.smooth ρ * M.xi (.ofReal ρ)) x z * f z := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, e]
      rfl
    have h3 : ∑ z, (M.smooth ρ * M.xi (.ofReal ρ)) x z * f z ≤ X * ρ ^ (M.α - 3) * ∑ z, decayWeight c₁ ρ (x - z) * f z := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [← mul_assoc, cK.mul cX x z]
      refine mul_le_mul_of_nonneg_right ?_ (hf z)
      linarith [hb (x - z), hKXK (x - z) 0]
    have h4 : 0 ≤ ∑ z, decayWeight c₁ ρ (x - z) * f z := Finset.sum_nonneg fun z _ => mul_nonneg (decayWeight_pos _ _ _).le (hf z)
    rw [Pi.smul_apply, smul_eq_mul, h2] at h1
    calc _ ≤ A * (X * ρ ^ (M.α - 3) * ∑ z, decayWeight c₁ ρ (x - z) * f z) := h1.trans (mul_le_mul_of_nonneg_left h3 hA.le)
      _ ≤ X * ρ ^ (M.α - 3) * (∑ z, decayWeight c₁ ρ (x - z) * f z) + A * (X * ρ ^ (M.α - 3) * ∑ z, decayWeight c₁ ρ (x - z) * f z) :=
          le_add_of_nonneg_left (by positivity)
      _ = _ := by ring

/-- **The static bounds** with one constant. -/
theorem staticBounds : ForObsSettings fun c₁ C M _ Rmax => StaticBounds c₁ C M Rmax := by
  have h4 : ForObsSettings fun _ C M _ Rmax => ∀ ρ : ℝ, 4 * M.s₀ ≤ ρ → ρ ≤ Rmax → ∀ (h : M.Fld) (x : TorusSite M.N),
      eLpNorm (M.centred (.ofReal ρ) h (M.smooth ρ *ᵥ Pi.single x 1)) 4 (M.etaLaw (.ofReal ρ) h) ≤ .ofReal (C * ρ ^ (-((3 - M.α) / 2))) :=
    forObsSettings_of_moments 4 obsNaturalSizeLinearBounds fun c₁ C M gbar Rmax H ρ hρ hR h x => by
      have h1 := ((H ρ h hρ hR 4 (by norm_num)).2 x).2
      rwa [ENNReal.ofReal_ofNat] at h1
  refine MobilityBounds.forObsSettings_of kernelBounds h4 fun c₁ A B _ _ hA hB => ⟨A + B, by positivity, fun M _ Rmax hM hs2 _ h1 h2 ρ hρ hR => ?_⟩
  have hρ0 : 0 < ρ := by linarith [hM.s₀_pos]
  have hq : 0 < ρ ^ (M.α - 3) := Real.rpow_pos_of_pos hρ0 _
  have hAB : A * ρ ^ (M.α - 3) ≤ (A + B) * ρ ^ (M.α - 3) := mul_le_mul_of_nonneg_right (by linarith) hq.le
  obtain ⟨a1, a2⟩ := h1 ρ hρ hR
  refine ⟨fun x y => (a1 x y).trans (mul_le_mul_of_nonneg_right hAB (decayWeight_pos _ _ _).le), fun f hf x => (a2 f hf x).trans (mul_le_mul_of_nonneg_right hAB ?_), fun h x => ?_⟩
  · exact Finset.sum_nonneg fun z _ => mul_nonneg (decayWeight_pos _ _ _).le (hf z)
  · exact (h2 ρ hρ hR h x).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hρ0.le _)))

end Phi44Eps.Proofs.Dependence
