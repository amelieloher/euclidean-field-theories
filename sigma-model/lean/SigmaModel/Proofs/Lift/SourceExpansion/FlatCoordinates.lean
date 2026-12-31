module

public import SigmaModel.Proofs.Lift.SourceExpansion.ChartVelocity
public import SigmaModel.Proofs.Lift.SourceExpansion.HeightJets
import SigmaModel.Proofs.Spin.Auxiliary.ChartJets

/-!
# Coordinates in the common fixed graph (L3890, L4032–L4035)

The physical tangent array has a linear approximation with a quadratic noise
error, uniformly in the site count.
-/

public section

open scoped RealInnerProductSpace

namespace SigmaModel.LiftSource

open Bg LiftFlatScore

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

abbrev CoeffLabel (X Y : Type) (n : ℕ) := (X × Fin n) ⊕ (Y × Fin n)

@[expose] def flatRead (e : Sph n) (g : ℝ) (parent : X → Y) (p : Coords X Y n) :
    CoeffLabel X Y n → ℝ :=
  Sum.elim (fun i => LiftFlat.tangentRead (g ^ 2)
    (projection e (siteVector (parent i.1) p.1)) (projection e (siteVector i.1 p.2)) i.2) p.1

@[expose] def leadingRead (e : Sph n) (parent : X → Y) (p : Coords X Y n) :
    CoeffLabel X Y n → ℝ :=
  Sum.elim (fun i => (projection e (siteVector (parent i.1) p.1) +
    projection e (siteVector i.1 p.2)) i.2) p.1

theorem proj_coord_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {f : E → Amb n} {p : E} {B : ℝ} (hf : JetAt r f p B) (i : Fin n) :
    JetAt r (fun t => f t i) p B := by
  have hnorm : ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    rw [one_mul]
    exact PiLp.norm_apply_le u i
  exact (hf.map (EuclideanSpace.proj i)).mono (mul_le_of_le_one_left hf.nonneg hnorm)

/-- On the small chart both the projected input and output arrays have the
linear-scale jet bound, and their difference from the leading coordinates
keeps two powers of the noise. -/
theorem flatRead_jets (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {X Y : Type} [Fintype X] [Fintype Y] (e : Sph n) (g : ℝ) (parent : X → Y)
        (p : Coords X Y n) (R : ℝ), 1 ≤ R → (n + 1 : ℝ) * max 1 ‖p‖ ≤ R →
        |g| * R ≤ 1 / 2 →
        JetAt 2 (flatRead e g parent) p (C * R) ∧
        JetAt 2 (leadingRead e parent) p (C * R) ∧
        JetAt 2 (fun t => flatRead e g parent t - leadingRead e parent t) p
          (C * g ^ 2 * R ^ 3) := by
  obtain ⟨C, hC, hjet⟩ := tangentRead_jets n 2
  refine ⟨2 + C, by linarith, ?_⟩
  intro X Y _ _ e g parent p R hR hp hg
  have hR₀ := zero_le_one.trans hR
  have hC₀ := zero_le_one.trans hC
  have hsmall : g ^ 2 * R ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ (mul_nonneg (abs_nonneg g) hR₀) hg 2
    rw [mul_pow, sq_abs] at h
    linarith
  have hin {I : Type} [Fintype I] (i : I) (L : Coords X Y n →L[ℝ] (I × Fin n → ℝ))
      (hL : ‖L‖ ≤ 1) : JetAt 2 (fun t => projection e (siteVector i (L t))) p R := by
    let K := (projection e).comp ((siteVector i).comp L)
    have hnorm : ‖K‖ ≤ (n : ℝ) := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      exact (mul_le_mul (projection_norm e)
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (siteVector_norm i) hL (norm_nonneg _) (Nat.cast_nonneg n)))
        (norm_nonneg _) zero_le_one).trans_eq (by ring)
    exact (JetAt.linear K p).mono ((mul_le_mul_of_nonneg_right
      (hnorm.trans (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by positivity)).trans hp)
  have hfst : ‖ContinuousLinearMap.fst ℝ (Y × Fin n → ℝ) (X × Fin n → ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => by simpa using norm_fst_le t
  have hsnd : ‖ContinuousLinearMap.snd ℝ (Y × Fin n → ℝ) (X × Fin n → ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => by simpa using norm_snd_le t
  have hQ (x : X) := hin (parent x) (ContinuousLinearMap.fst ℝ _ _) hfst
  have hZ (x : X) := hin x (ContinuousLinearMap.snd ℝ _ _) hsnd
  have hErr (x : X) := hjet
    (fun t => projection e (siteVector (parent x) t.1))
    (fun t => projection e (siteVector x t.2)) p R g hR hg (hQ x) (hZ x)
  have hLin (x : X) := (hQ x).add (hZ x)
  have hOut (i : Y × Fin n) : JetAt 2 (fun t : Coords X Y n => t.1 i) p R := by
    let L : Coords X Y n →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.fst ℝ _ _)
    have hL : ‖L‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro t
      rw [one_mul]
      exact (norm_le_pi_norm t.1 i).trans (norm_fst_le t)
    refine (JetAt.linear L p).mono ((mul_le_of_le_one_left (by positivity) hL).trans ?_)
    exact (le_mul_of_one_le_left (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans hp
  have h₀ : ∀ i, JetAt 2 (fun t => leadingRead e parent t i) p ((2 + C) * R) := by
    intro i
    cases i with
    | inl i =>
      exact (proj_coord_jet (hLin i.1) i.2).mono (by nlinarith)
    | inr i => exact (hOut i).mono (by nlinarith)
  have he : ∀ i, JetAt 2 (fun t => flatRead e g parent t i - leadingRead e parent t i) p
      ((2 + C) * g ^ 2 * R ^ 3) := by
    intro i
    cases i with
    | inl i => exact (proj_coord_jet (hErr i.1) i.2).mono (by gcongr; linarith)
    | inr i =>
      have h := JetAt.const 2 (0 : ℝ) p
      simpa [flatRead, leadingRead] using h.mono (show ‖(0 : ℝ)‖ ≤
        (2 + C) * g ^ 2 * R ^ 3 by rw [norm_zero]; positivity)
  have hf : ∀ i, JetAt 2 (fun t => flatRead e g parent t i) p ((2 + C) * R) := by
    intro i
    cases i with
    | inr i => exact (hOut i).mono (by nlinarith)
    | inl i =>
      have h := (hErr i.1).add (hLin i.1)
      have h' := proj_coord_jet h i.2
      have h'' : JetAt 2 (fun t => flatRead e g parent t (Sum.inl i)) p
          (C * g ^ 2 * R ^ 3 + (R + R)) :=
        h'.congr (Filter.Eventually.of_forall fun t => by
          change _ = ((LiftFlat.tangentRead (g ^ 2) (projection e (siteVector (parent i.1) t.1))
            (projection e (siteVector i.1 t.2)) -
            (projection e (siteVector (parent i.1) t.1) + projection e (siteVector i.1 t.2)) +
            (projection e (siteVector (parent i.1) t.1) + projection e (siteVector i.1 t.2))) :
              Amb n) i.2
          rw [sub_add_cancel]
          rfl)
      refine h''.mono ?_
      calc
        _ = C * (g ^ 2 * R ^ 2) * R + 2 * R := by ring
        _ ≤ _ := by
          have hh := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsmall hC₀) hR₀
          linarith
  exact ⟨SpinAuxPotential.jet_pi (by positivity) hf,
    SpinAuxPotential.jet_pi (by positivity) h₀,
    SpinAuxPotential.jet_pi (by positivity) he⟩

end
end SigmaModel.LiftSource


