module

public import Phi44.Proofs.S8b.Shoot.EntryCoords
public import Phi44.Statements.S8a.Coordinates
public import Phi44.Statements.Foundations.S7.FirstObservationPosterior
import Phi44.Proofs.S8b.Shoot.EntryBounds
import Phi44.Proofs.S8b.Shoot.EntryRemainder
import Phi44.Proofs.S8b.Shoot.EntryDifferentiated
import Phi44.Proofs.S8b.Shoot.EntryScalars
import Phi44.Proofs.S8b.Shoot.Admissible
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Mathlib.Tactic.Linarith

/-! Initial admissibility, uniqueness and bounds for the shooting
coordinates on a buffered band. -/

namespace Phi44.Proofs

open MeasureTheory Set Finset
open scoped Matrix ContDiff

/-- At the first observation the fixed-stiffness candidates give the
unique coordinates on the buffered bare-mass band. All three size
estimates hold uniformly before cutting by the initial walls. -/
public theorem shooting_entry_start
    (hs : FirstObservationPosterior.site.Stmt) (hc : JointCumulant.hasDerivWithinAt_family.Stmt)
    (havg : FlowGaussianAverages.Stmt) (hbare : FlowBareDerivative.Stmt) :
    ∃ D ≥ 1, ∀ (b Q M : ℕ) [NeZero b] [NeZero Q] (cst : AdmConstants),
      3 ≤ b → Odd b → Even Q →
      0 < cst.ϱ' → 0 ≤ cst.Λ' → 0 ≤ cst.ς → cst.θ ≤ 1 / 4 →
      ∀ (t g K Cbar ε₀ : ℝ), t ∈ Ioc 0 cst.θ →
      1 ≤ t * (levelSide Q b M 0 : ℝ) ^ 2 → 0 < g → g ≤ 1 → 0 < K →
      0 < Cbar → 2 * Cbar * g ≤ 1 / 4 → D * g ≤ 1 / 100 →
      (D + 4 * Cbar) * g ≤ ε₀ → K * √(2 * g) ≤ 1 →
      let N := levelSide Q b M 0
      let S := Ioo (bandCentre t - 2 * Cbar * g) (bandCentre t + 2 * Cbar * g)
      let H (l : ℝ) := flowEnergy b Q M l g 0
      let r (l : ℝ) := shootEntryAvg b N t g 2 l - t
      let G (l : ℝ) := shootEntryAvg b N t g 4 l / 6
      (∀ l ∈ S, IsAdmissible cst b 0 N (K / 2 * √g) (H l)) →
      (∀ l ∈ S, CoordsSetting b 0 N cst.θ t (H l) →
        (∀ ν ∈ Icc (1 / 2 : ℝ) 2, coordPsi b 0 N t (H l) ν = 0 →
          ∀ xs : Fin 6 → TorusSite N,
            Integrable (fun φ => derivEntry 6 (H l) φ xs) (refLaw b 0 N ν t)) →
        (∀ x y, |coordB b 0 N t (H l) 1 x y| ≤ ε₀ * env cst.ϱ' 1 ![x, y]) →
        DerivBound cst.ϱ' 4 (H l) ε₀ →
        ∃! c : ℝ × ℝ × ℝ, IsCoords b 0 N cst.θ t (H l) c.1 c.2.1 c.2.2) →
      ContDiffOn ℝ 1 r S ∧ ContDiffOn ℝ 1 G S ∧
      ∀ l ∈ S,
        (∃! c : ℝ × ℝ × ℝ, IsCoords b 0 N cst.θ t (H l) c.1 c.2.1 c.2.2) ∧
        IsAdmissible cst b 0 N (K * √(G l)) (H l) ∧
        IsCoords b 0 N cst.θ t (H l) 1 (r l) (G l) ∧
        RemainderLE b 0 N cst.ϱ' cst.θ t (H l) 1 (r l) (G l) (D * g ^ 2) ∧
        (∀ φ, DifferentiableAt ℝ (fun s => H s φ) l) ∧
        DerivRemainderLE b 0 N cst.ϱ' 1 t (bareDeriv b 0 H l) (D * g) ∧
        |r l - ((1 + l / 64)⁻¹ * l - t)| ≤ D * g ∧
        |G l / g - 1| ≤ 1 / 10 ∧ 1 / 2 ≤ deriv r l ∧ deriv r l ≤ 2 ∧
        |deriv r l - ((1 + l / 64)⁻¹) ^ 2| ≤ D * g ∧
        |6 * G l - 6 * g * ((1 + l / 64)⁻¹) ^ 4| ≤ D * g ^ 2 := by
  obtain ⟨Cavg, hCavg, hA⟩ := shooting_entry_averaged_expansions hs hc
  obtain ⟨Crem, hCrem, hR⟩ := shooting_entry_remainder hs hc
  obtain ⟨Cdot, hCdot, hD⟩ := shooting_entry_derivRemainder hs hc hbare
  let D := 1 + Cavg + Crem + Cdot
  have hd : 1 ≤ D := by dsimp [D]; linarith only [hCavg, hCrem, hCdot]
  have hd₀ := zero_le_one.trans hd
  have hDa : Cavg ≤ D := by dsimp [D]; linarith only [hCrem, hCdot]
  have hDr : Crem ≤ D := by dsimp [D]; linarith only [hCavg, hCdot]
  have hDd : Cdot ≤ D := by dsimp [D]; linarith only [hCavg, hCrem]
  refine ⟨D, hd, ?_⟩
  intro b Q M _ _ cst hb hodd hQ hϱ hΛ hς hθ t g K Cbar ε₀ ht hsize hg hg₁ hK hCb hbuf
    hsmall hsmall' hε N S H r G hAdm hFit
  have hN : Even N := hQ.mul_right _
  have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (hθ.trans (by norm_num))⟩
  have hpos := ((referenceMatricesPosDef N).2 b 0 1 t zero_lt_one ht.1).2
  have hinside : S ⊆ Ioo (-1 : ℝ) 1 :=
    Ioo_subset_Icc_self.trans (shooting_entry_band_inside ht.1.le (ht.2.trans hθ) hbuf)
  obtain ⟨hA₂, hA₄, hAder⟩ := shooting_entry_averages_differentiable (M := M)
    hc havg hb hodd hQ hg hg₁ ht'
  refine ⟨(hA₂.sub contDiffOn_const).mono hinside, (hA₄.div_const 6).mono hinside, fun l hl => ?_⟩
  have hm := hinside hl
  have hMl : -1 ≤ l := hm.1.le
  let θ₀ := (1 + l / 64)⁻¹
  let qdot :=
    ∫ φ, iteratedDeriv 2 (fun u => deriv (fun l' => singleSitePotential l' g u) l) (φ 0)
      ∂refLaw b 0 N 1 t
  obtain ⟨ha₂, ha₄, _, haz⟩ := hA b N l g t hm hg hg₁ ht' hsize hpos
  have ha₂' : |r l - (θ₀ * l - t)| ≤ D * g := by
    have hh : r l - (θ₀ * l - t) = shootEntryAvg b N t g 2 l - θ₀ * l := by dsimp [r]; ring
    rw [hh]
    exact ha₂.trans (mul_le_mul_of_nonneg_right hDa hg.le)
  have ha₄' : |6 * G l - 6 * g * θ₀ ^ 4| ≤ D * g ^ 2 := by
    rw [show 6 * G l = shootEntryAvg b N t g 4 l by dsimp [G]; ring]
    exact ha₄.trans (mul_le_mul_of_nonneg_right hDa (sq_nonneg _))
  have hz : deriv r l = qdot := ((hAder l hm).sub_const t).deriv
  have haz' : |deriv r l - θ₀ ^ 2| ≤ D * g := by
    rw [hz]
    exact haz.trans (mul_le_mul_of_nonneg_right hDa hg.le)
  obtain ⟨hG, hzlo, hzhi⟩ := shooting_entry_positive ⟨hm.1.le, hm.2.le⟩ hg hsmall ha₄' haz'
  obtain ⟨hbound4, hrem⟩ := hR b N cst.ϱ' cst.θ l g t hb hodd hN
    (hθ.trans (by norm_num)) hm hg hg₁ ht' hsize
  have had := hAdm l hl
  have hco := shooting_entry_isCoords (M := M) havg hb hodd hQ hMl hg hg₁ ht ht'.2 hsize had.2.1
  have hGlo : (9 / 10 : ℝ) * g ≤ G l := (le_div_iff₀ hg).mp (by linarith only [(abs_le.mp hG).1])
  have hGhi : G l ≤ (11 / 10 : ℝ) * g := (div_le_iff₀ hg).mp (by linarith only [(abs_le.mp hG).2])
  have hG₀ : 0 < G l := (mul_pos (by norm_num : (0 : ℝ) < 9 / 10) hg).trans_le hGlo
  have hG₂ : G l ≤ 2 * g := hGhi.trans (by linarith only [hg])
  have hε₀ : 0 ≤ ε₀ := le_trans (by positivity) hsmall'
  have hband (l : ℝ) (hl : l ∈ S) : |l - bandCentre t| ≤ 2 * Cbar * g :=
    abs_le.mpr ⟨by linarith only [hl.1], by linarith only [hl.2]⟩
  have hsmallr : |r l| ≤ ε₀ := by
    calc
      _ ≤ |r l - (θ₀ * l - t)| + |θ₀ * l - t| := by
        simpa only [sub_add_cancel] using abs_add_le (r l - (θ₀ * l - t)) (θ₀ * l - t)
      _ ≤ D * g + 2 * |l - bandCentre t| :=
        add_le_add ha₂' (shooting_entry_gaussian_mass hMl ht.1.le (ht.2.trans hθ))
      _ ≤ (D + 4 * Cbar) * g := by linarith only [hband l hl]
      _ ≤ ε₀ := hsmall'
  have hunique := hFit l hl hco.1
    (fun ν hν _ xs => (havg b Q M hb hodd hQ l g hg 0 (Nat.zero_le _) ν hν t ht' 6
      (by simp) xs).2.1)
    (shooting_entry_fit_hessian b N hMl hg hg₁ ht.1 hε₀ hsmallr)
    (fun φ xs => (hbound4 φ xs).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hDr hg.le).trans (by linarith only [hsmall', mul_nonneg hCb.le hg.le]))
      (by unfold envGrowth; simp only [Pi.one_apply, one_mul]; exact sum_nonneg fun _ _ => by positivity)))
  have hsqrt : √g / 2 ≤ √(G l) := by
    nlinarith only [Real.sq_sqrt hg.le, Real.sq_sqrt hG₀.le, hGlo, hg,
      Real.sqrt_nonneg g, Real.sqrt_nonneg (G l),
      sq_nonneg (√g - 2 * √(G l))]
  have had' : IsAdmissible cst b 0 N (K * √(G l)) (H l) :=
    shooting_admissible_size_mono had (by
      have hh := mul_le_mul_of_nonneg_left hsqrt hK.le
      linarith only [hh]) ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG₂) hK.le).trans hε) hΛ hς
  have hrem' : RemainderLE b 0 N cst.ϱ' cst.θ t (H l) 1 (r l) (G l) (D * g ^ 2) := by
    obtain ⟨hgeom, h₂, h₄, h₆, h₈⟩ := hrem hco
    exact (show RemainderLE b 0 N cst.ϱ' cst.θ t (H l) 1 (r l) (G l) (Crem * g ^ 2) from
      ⟨hgeom, h₂, h₄, h₆, h₈⟩).mono b 0 N (mul_le_mul_of_nonneg_right hDr (sq_nonneg _))
  have hder := hD (b := b) (Q := Q) (M := M) hϱ hm hg hg₁ ht'
  refine ⟨hunique, had', hco, hrem',
    (hbare b Q M l g hg 0 (Nat.zero_le _)).1,
    hder.mono b 0 N (mul_le_mul_of_nonneg_right hDd hg.le),
    ha₂', hG, hzlo, hzhi, haz', ha₄'⟩

end Phi44.Proofs
