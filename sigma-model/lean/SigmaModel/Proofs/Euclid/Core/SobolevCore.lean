module

public import SigmaModel.Statements.Euclid.Inverse
public import SigmaModel.Proofs.Euclid.Core.WeightedJet

/-!
# EuclidSobolevCore (P2:L2491–2493, L2507–2509)

The weighted Sobolev graph admits compact smooth approximants, by cutting off,
undoing the strictly positive smooth density on the compact support, and
mollifying the resulting distributional derivatives.
-/

public section

open MeasureTheory Filter Set Finset
open scoped ENNReal NNReal

namespace SigmaModel

noncomputable section

open EuclidCore

private theorem euclid_core_aux {ι : Type} [Fintype ι] [DecidableEq ι] (d j : ℕ)
    (γ b : ℝ) (W : EuclidCoords ι d → ℝ) (_hb : 0 < b) (hW : EuclidPotential W γ)
    (u : EuclidCoords ι d → EuclidTensor ι d j)
    (du : EuclidCoords ι d → EuclidIndex ι d j → EuclidCoord ι d → ℝ)
    (hu : EuclidWeakJet b W u du) (ε : ℝ) (hε : 0 < ε) :
    ∃ v : EuclidCoords ι d → EuclidTensor ι d j,
      ContDiff ℝ (↑(⊤ : ℕ∞)) v ∧ HasCompactSupport v ∧
      (∑ A, euclidLp (euclidLaw b W) 2 (fun z => u z A - v z A)) +
        (∑ A, ∑ c, euclidLp (euclidLaw b W) 2
          (fun z => du z A c - Bg.coordDeriv c (fun t => v t A) z)) < ε := by
  classical
  let E := EuclidCoords ι d
  let I := EuclidIndex ι d j
  let J := EuclidCoord ι d
  let H : E → ℝ := fun z => b * W z
  have hWs := hW.2.1.1
  have hH : ContDiff ℝ (↑(⊤ : ℕ∞)) H := contDiff_const.mul hWs
  let C := (euclidPartition b W)⁻¹
  by_cases hC : 0 < C
  swap
  · have hz : euclidLaw b W = 0 := by
      unfold euclidLaw
      change ENNReal.ofReal C • _ = 0
      rw [ENNReal.ofReal_of_nonpos (le_of_not_gt hC), zero_smul]
    refine ⟨0, contDiff_const, by simp [HasCompactSupport], ?_⟩
    simp [euclidLp, hz, hε]
  have hμ : euclidLaw b W = (volume : Measure E).withDensity
      (fun z => ENNReal.ofReal (C * Real.exp (-H z))) := by
    unfold euclidLaw
    change ENNReal.ofReal C • _ = _
    simp_rw [ENNReal.ofReal_mul hC.le]
    have hm : Measurable (fun z : E => ENNReal.ofReal (Real.exp (-H z))) :=
      hH.continuous.neg.rexp.measurable.ennreal_ofReal
    have he := withDensity_smul (μ := (volume : Measure E)) (ENNReal.ofReal C) hm
    simp_rw [neg_mul]
    change ENNReal.ofReal C • (volume : Measure E).withDensity
      (fun z => ENNReal.ofReal (Real.exp (-H z))) =
      (volume : Measure E).withDensity
        (ENNReal.ofReal C • (fun z => ENNReal.ofReal (Real.exp (-H z))))
    exact he.symm
  have hder (c : J) (z : E) :
      fderiv ℝ H z (Pi.single c 1) = b * euclidGrad W z c := by
    unfold H euclidGrad Bg.coordDeriv
    rw [fderiv_const_mul (hWs.differentiable (by simp) z), smul_apply, smul_eq_mul]
  obtain ⟨huf, hud, htest⟩ := hu
  let N : ℝ := (Fintype.card I : ℝ) * (1 + Fintype.card J)
  let δ := ε / (N + 1)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hδ : 0 < δ := div_pos hε (by linarith only [hN])
  have hs (A : I) : ∃ F : E → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) F ∧ HasCompactSupport F ∧
      (eLpNorm ((fun z => u z A) - F) 2 (euclidLaw b W)).toReal < δ ∧
      ∀ c : J, (eLpNorm (fun z => du z A c - Bg.coordDeriv c F z) 2
        (euclidLaw b W)).toReal < δ := by
    let f : E → ℝ := fun z => u z A
    let g : J → E → ℝ := fun c z => du z A c
    let v : J → E := fun c => Pi.single c 1
    have hwf (c : J) (φ : E → ℝ) (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
        (hφc : HasCompactSupport φ) :
        (∫ z, g c z * φ z ∂euclidLaw b W) =
          ∫ z, f z * (fderiv ℝ H z (v c) * φ z - fderiv ℝ φ z (v c)) ∂euclidLaw b W := by
      simp only [v, hder, f, g]
      exact htest A c φ ⟨hφ, hφc⟩
    rw [hμ] at hwf ⊢
    exact weighted_scalar_core hH hC f g v (hμ ▸ huf A) (fun c => hμ ▸ hud A c) hwf hδ
  choose F hFs hFc hF hFd using hs
  let v : E → EuclidTensor ι d j := fun z A => F A z
  have hvc : HasCompactSupport v := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := ⋃ A : I, tsupport (F A)) (isCompact_iUnion fun A => (hFc A).isCompact)
    intro z hz
    by_contra hn
    apply hz
    funext A
    change F A z = 0
    exact image_eq_zero_of_notMem_tsupport (f := F A) (fun ha => hn (mem_iUnion.mpr ⟨A, ha⟩))
  refine ⟨v, contDiff_pi.mpr hFs, hvc, ?_⟩
  have h1 : (∑ A, euclidLp (euclidLaw b W) 2 (fun z => u z A - v z A)) ≤
      (Fintype.card I : ℝ) * δ := by
    calc
      _ ≤ ∑ _ : I, δ := Finset.sum_le_sum fun A _ => (hF A).le
      _ = _ := by simp
  have h2 : (∑ A, ∑ c, euclidLp (euclidLaw b W) 2
      (fun z => du z A c - Bg.coordDeriv c (fun t => v t A) z)) ≤
      (Fintype.card I : ℝ) * ((Fintype.card J : ℝ) * δ) := by
    calc
      _ ≤ ∑ _ : I, ∑ _ : J, δ :=
        Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun c _ => (hFd A c).le
      _ = _ := by simp
  calc
    _ ≤ (Fintype.card I : ℝ) * δ + (Fintype.card I : ℝ) * ((Fintype.card J : ℝ) * δ) :=
      add_le_add h1 h2
    _ = N * δ := by dsimp [N]; ring
    _ < (N + 1) * δ := by linarith only [hδ]
    _ = ε := by dsimp [δ]; field_simp

theorem EuclidSobolevCore.proof : EuclidSobolevCore.Stmt := by
  intro ι _ _ d j γ b W hb hW u du hu μ ε hε
  exact euclid_core_aux d j γ b W hb hW u du hu ε hε

end

end SigmaModel

